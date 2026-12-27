module

public import Solution.Inner.FieldDerivative

@[expose] public section

/-! # Difference of the true and frozen slow reaction increments -/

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

def fieldRateCost (ip : IncomingParams p) (K d l : ℝ) :=
  |l| + flightRatio K d*(2*Incoming.slowSize ip)

lemma Flight.forcing_error (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (ht : t ∈ Icc (flightStart ip n z w e a) r.t) :
    let g := buildChart ip.rp.fc n
    ‖G p n e (r.u t) (r.v t)-slow p n g z.v-fieldRate p n g z r t‖ ≤
      fieldRateCost ip K (flightCost S J B.ρ M A U) (freezeCost S J B.ρ M U A)*a^28 := by
  intro g
  let m := avg (r.u t)
  let v := source p n g m z.v
  let V := slow p n g z.v
  let y := G p n e (r.u t) (r.v t)
  let l := rateRatio p n g z r t
  have ho := (h.segment ht).1
  have hf := (h.physical_data ho).2.2.2.1
  have hv : ‖v‖ ≤ Incoming.slowSize ip := slowSize_bound ip n ⟨le_rfl,ip.he_safe_pos.le⟩ hf.fast hf.slow
  have hc := Frame.contact h.red
  have hV : ‖V‖ ≤ Incoming.slowSize ip := by
    have he : V = source p n g (critical g z) z.v := by
      unfold g V
      rw [← h.red.contact_low]
      rfl
    rw [he]
    exact slowSize_bound ip n ⟨le_rfl,ip.he_safe_pos.le⟩ hc.fast hc.slow
  have hu : ‖v-V‖ ≤ 2*Incoming.slowSize ip :=
    (norm_sub_le _ _).trans ((add_le_add hv hV).trans_eq (by ring))
  have hg : ‖y-v‖ ≤ freezeCost S J B.ρ M U A*a^45 := by
    unfold y v m g
    obtain ⟨s,hs,he⟩ := ho
    rw [← he]
    exact h.toWindow.frozen hs h.surface
  have he : fieldRate p n g z r t = l • (v-V) := by
    rw [fieldRate,frozenDiff,show critical g z+offset g z r t=m by unfold offset m; ring]
  rw [he]
  change ‖y-V-l • (v-V)‖ ≤ _
  rw [show y-V-l • (v-V) = (y-v)-(l-1) • (v-V) by rw [sub_smul,one_smul]; abel]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  have hl := (h.active ht).2.2
  have ha := h.powers.pos
  have h₁ := hg.trans (mul_le_mul (le_abs_self _) (h.powers.order (by decide : 28 ≤ 45))
    (pow_nonneg ha.le _) (abs_nonneg _))
  have h₂ := mul_le_mul hl hu (norm_nonneg _) (by unfold flightRatio; positivity)
  exact (add_le_add h₁ h₂).trans_eq (by unfold fieldRateCost; ring)

end FoldExit.Inner
