module

public import Solution.Inner.PrincipalSize

@[expose] public section

/-! # Uniform control of the singular terms at the outgoing section -/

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
variable {N : ℝ} {q : ScalarData} {g : Chart}
open MeasureTheory FoldExit.Outgoing
variable {k c l : ℝ} {f : ℝ → ℝ} {G₀ : ℝ → X}
variable {o : ℝ → ℝ} {Q : ℝ}
variable {Z : ℝ → ℝ → X} {fc : FoldChartParams p}

lemma last_log (hρ : 0 < B.ρ) (hd : d ∈ Icc (B.ρ/2) 1) :
    |Real.log d| ≤ |Real.log (B.ρ/2)| := by
  rw [abs_of_nonpos (Real.log_nonpos ((half_pos hρ).le.trans hd.1) hd.2)]
  exact (neg_le_neg (Real.log_le_log (half_pos hρ) hd.1)).trans (neg_le_abs _)

lemma last_inverse (hρ : 0 < B.ρ) (hd : d ∈ Icc (B.ρ/2) 1) (hk : 1/4 ≤ k) :
    |-1/(k*d)| ≤ 1/(1/4*(B.ρ/2)) := by
  have hv := mul_le_mul hk hd.1 (half_pos hρ).le (by linarith only [hk])
  have hp : 0 < 1/4*(B.ρ/2) := by positivity
  rw [abs_div,abs_neg,abs_one,abs_of_pos (hp.trans_le hv)]
  exact one_div_le_one_div_of_le hp hv

lemma density_size {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ → F} (h : BoundedDensity φ d C) (hd : d ∈ Ioc (0:ℝ) 1) :
    ‖accumulated φ d‖ ≤ C :=
  (h.size (right_mem_Icc.mpr hd.1.le)).trans (mul_le_of_le_one_right
    ((norm_nonneg _).trans (h.bound d ⟨hd.1,le_rfl⟩)) hd.2)

def clockSize (ρ K C L R N : ℝ) :=
  poleConstantBound K C L R+(1/(1/4*(ρ/2))+16*K*|Real.log (ρ/2)|+timeDensityCost N)

lemma clock_size {x : ℝ} (hρ : 0 < B.ρ) (hd : d ∈ Icc (B.ρ/2) 1)
    (hk : 1/4 ≤ k) (ht : |T| ≤ poleConstantBound K C L R) (hc : |c/k^2| ≤ 16*K)
    (hi : ‖x‖ ≤ timeDensityCost N) :
    |T+(-1/(k*d)-c/k^2*Real.log d+x)| ≤ clockSize B.ρ K C L R N := by
  rw [Real.norm_eq_abs] at hi
  unfold clockSize
  refine (abs_add_le _ _).trans (add_le_add ht ((abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add (last_inverse hρ hd hk) ?_)) hi)))
  rw [abs_mul]
  exact mul_le_mul hc (last_log hρ hd) (abs_nonneg _) ((abs_nonneg _).trans hc)

lemma Flight.pole_size (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hc : (ScalarData.ofContact ip.rp.fc n z w).poleLimit T) :
    |T| ≤ poleConstantBound K C L R :=
  h.jets.constant ((pow_pos h.powers.pos 16).trans_le h.toDeparture.inside)
    h.estimates.coeff h.control hc

lemma Flight.time_size (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hP : GraphRemainder ip P) (hc : (ScalarData.ofContact ip.rp.fc n z w).poleLimit T) :
    let g := buildChart ip.rp.fc n
    |timeValue p n g z T (lastGap g z B)| ≤ clockSize B.ρ K C L R N := by
  intro g
  unfold timeValue timeMap
  refine clock_size h.hρ h.gap (h.frozen hP).fold.1 (h.pole_size hc) ?_ ?_
  · have hk : 1/4 ≤ κ p n g z := h.estimates.coeff.fold.1
    have hz : |cubic p n g z| ≤ K := h.estimates.coeff.cubic
    rw [show cubic p n g z/κ p n g z^2=cubic p n g z/κ p n g z/κ p n g z by
      ring]
    exact (abs_ratio (abs_ratio hz hk) hk).trans_eq (by ring)
  exact density_size (h.frozen hP).time ⟨(half_pos h.hρ).trans_le h.gap.1,h.gap.2⟩

end FoldExit.Inner
