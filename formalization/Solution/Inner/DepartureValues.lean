module

public import Solution.Inner.Departure

@[expose] public section

/-! # Actual time and slow displacement in the outgoing coordinate -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}
variable {a b s Y : ℝ} {V : X} {A : OperatorWindow ip} {H : SpatialWindow ip}
open FoldExit.AiryPole FoldExit.AiryAsymp
variable {R σ L U P : ℝ} {ψ : X}
variable {T : ℝ}


theorem Departure.time_match (h : Departure S J q₀ n e x z r H A a M w K C L R)
    (hc : (ScalarData.ofContact ip.rp.fc n z w).poleLimit T) :
    let q := ScalarData.ofContact ip.rp.fc n z w
    let t := cutTime q z e a
    let g := buildChart ip.rp.fc n
    let b := offset g z r t
    |t-(z.T/e+q.pole/η e)+1/(q.k*b)+q.c/q.k^2*Real.log b -
      ell e*FoldExit.J p n g z - T| ≤ timeMatchCost K C L*a^6 := by
  intro q t g b
  have ht := h.matches.1.time h.control h.jets h.inside hc
  dsimp only at ht
  have he : t-(z.T/e+q.pole/η e) = (poleCut q a-q.pole)/η e := by
    unfold t cutTime
    rw [fastTime_eq _ h.he.1]
    ring
  rw [offset_at h.he.1] at ht
  rw [he]
  exact ht

def fieldMatchCost (K C L P : ℝ) :=
  fieldEnvelope K (envelope K C)+slowMatchCost K C L*P

lemma log_displacement {v w ψ : X} {c l : ℝ}
    (he : 0 < e) (hψ : ‖ψ‖ ≤ P)
    (hf : ‖v-e • (w+l • ψ)‖/e ≤ fieldEnvelope K (envelope K C)*a^6)
    (hl : |l-c| ≤ slowMatchCost K C L*a^6) :
    ‖v-e • (w+c • ψ)‖ ≤ fieldMatchCost K C L P*e*a^6 := by
  have h₁ := (div_le_iff₀ he).mp hf
  have h₂ : ‖e • ((l-c) • ψ)‖ ≤ e*(slowMatchCost K C L*a^6*P) := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos he]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hl hψ (norm_nonneg _) ((abs_nonneg _).trans hl)) he.le
  rw [show v-e • (w+c • ψ) = v-e • (w+l • ψ)+e • ((l-c) • ψ) by module]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by unfold fieldMatchCost; ring))

def ScalarData.slowLog (q : ScalarData) (e b : ℝ) :=
  Real.log b/q.k+ell e/(2*q.k)-Real.log (q.normalization/q.k)/q.k

theorem Departure.field_match (h : Departure S J q₀ n e x z r H A a M w K C L R) :
    let q := ScalarData.ofContact ip.rp.fc n z w
    let t := cutTime q z e a
    let g := buildChart ip.rp.fc n
    let b := offset g z r t
    ‖r.v t-z.v-(e*t-z.T) • z.V - e • (w+q.slowLog e b • psi p n g z)‖ ≤
      fieldMatchCost K C L (A.Gbound*(5/4))*e*a^6 := by
  intro q t g b
  have hh := h.matches.2
  rw [fieldError_eq (ip := ip) h.he.1,← sub_sub] at hh
  have ht : e*t-z.T = η e^2*poleCut q a := by
    unfold t cutTime fastTime slowTime
    rw [mul_div_cancel₀ _ h.he.1.ne',add_sub_cancel_left]
  rw [ht]
  refine log_displacement h.he.1 h.psi_bound hh ?_
  have hl := h.matches.1.slow
  dsimp only at hl
  rw [offset_at h.he.1] at hl
  unfold ScalarData.slowLog
  rw [show ∀ x y z t : ℝ, x-(y+z-t)=x-y-z+t by intros; ring]
  exact hl

end FoldExit.Inner
