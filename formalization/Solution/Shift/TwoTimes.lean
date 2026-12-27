module

public import Solution.Shift.LastVelocity

public section

/-! # Two-sided increments from left derivatives -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Shift
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.Tails FoldExit.LocalFlow FoldExit.Dual FoldExit.Recovery
open FoldExit.Transport MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input}
  {i j k n : ℕ} {a t s c C K E b θ ε L A M T D γ σ δ Y R : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {r q : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
variable {H : OperatorWindow ip}
open FoldExit.Span
variable {B₀ : Bounds h a}
variable {α β : ℝ → ℝ}
variable {F₀ W₀ D₀ Z : ℝ} {z₀ : Contact}
variable {d : FactorsX B₀}
open FoldExit.Crossing FoldExit.AiryPole FoldExit.AiryAsymp
variable {τ ρ : ℝ} {e g ξ χ : ℕ → ℝ} {qs : ℕ → Run}
variable {ι : Type} {l : Filter ι} {S : ℝ} {hs : τ < S}
variable {N : ι → ℕ} {uT : ι → ℝ}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m} {y₀ : ℝ × X}
open FoldExit.Phase
variable {hS : S ∈ Ioo τ (contact p 0 m x).T}
open FoldExit.RegularArc

lemma two_times {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {t' : ℝ}
    (ht : t ∈ Icc s T) (ht' : t' ∈ Icc s T) (hL : 0 ≤ L) (hc : ContinuousOn f (Icc s T))
    (hd : ∀ r ∈ Icc s T, ∃ y, HasDerivWithinAt f y (Iic r) r ∧ ‖y‖ ≤ L) :
    ‖f t'-f t‖ ≤ L*|t'-t| := by
  rcases le_total t t' with h₁|h₁
  · rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    have hi := Icc_subset_Icc ht.1 ht'.2
    exact left_estimate h₁ hL (hc.mono hi) (fun _ hx => hd _ (hi (Ioo_subset_Icc_self hx)))
  rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h₁)]
  have hi := Icc_subset_Icc ht'.1 ht.2
  exact left_estimate h₁ hL (hc.mono hi) (fun _ hx => hd _ (hi (Ioo_subset_Icc_self hx)))

lemma slow_remainder {t' : ℝ} (he : 0 < ε) (hγ : 0 ≤ γ)
    (hc : ContinuousOn r.v (Icc s T)) (hd : ∀ y ∈ Icc s T, closeSlow r ε y w γ)
    (ht : t ∈ Icc s T) (ht' : t' ∈ Icc s T) :
    ‖r.v t'-r.v t-(ε*(t'-t)) • w‖ ≤ γ*|ε*(t'-t)| := by
  let f := fun x => r.v x-x • (ε • w)
  have hh : ContinuousOn f (Icc s T) := hc.sub (by fun_prop)
  have hi : ∀ z ∈ Icc s T, ∃ V, HasDerivWithinAt f V (Iic z) z ∧ ‖V‖ ≤ ε*γ := by
    intro z hz
    obtain ⟨V,hV,hb⟩ := hd _ hz
    have hd' : HasDerivAt (fun y : ℝ => y • (ε • w)) (ε • w) z := by
      simpa using (hasDerivAt_id' z).smul_const (ε • w)
    refine ⟨_,hV.sub hd'.hasDerivWithinAt,?_⟩
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos he]
    exact mul_le_mul_of_nonneg_left hb he.le
  have h₁ := two_times ht ht' (mul_nonneg he.le hγ) hh hi
  unfold f at h₁
  rw [sub_sub_sub_comm,← sub_smul,smul_smul,mul_comm _ ε] at h₁
  rw [abs_mul,abs_of_pos he,← mul_assoc,mul_comm γ]
  exact h₁

lemma linear_drift (he : 0 < ε) (hσ : 0 < σ) (hγ : 0 ≤ γ)
    (hc : ContinuousOn r.v (Icc s T)) (hd : ∀ y ∈ Icc s T, closeSlow r ε y w γ)
    (ht : t ∈ Icc s T) (ht' : t+c*σ/ε ∈ Icc s T) :
    ‖σ⁻¹ • (r.v (t+c*σ/ε)-r.v t)-c • w‖ ≤ γ*|c| := by
  have hh := slow_remainder he hγ hc hd ht ht'
  rw [add_sub_cancel_left,mul_div_cancel₀ _ he.ne',abs_mul,abs_of_pos hσ,← mul_assoc] at hh
  have h₁ := normalize hσ hh
  rwa [smul_sub,smul_smul,← div_eq_inv_mul,mul_div_cancel_right₀ _ hσ.ne'] at h₁

end FoldExit.Shift
