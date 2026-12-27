module

public import Solution.Quadrature.ClockDensity

public section

/-! # Integration of a weighted comparison across a regularized singularity -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Quadrature
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}
open FoldExit.Remaining
variable {err : Moment h a → ℝ}
variable {Y Y' : Moment h a → ℕ → X} {g₁ g₂ : Moment h a → ℕ → ℝ}
variable {i : Trial h}
open FoldExit.Resolvent
variable {Q : Selection h f} {F₀ : Upper.Context h}
open FoldExit.FiniteValue
variable {d₀ : RangeData h}
variable {z : Contact} {ι : Type} {D' : Type} [NormedAddCommGroup D']
  {U₁ U₂ : Test d₀ → X}
variable {s₀ : ι → ℝ} {V₁ V₂ Y₁ Y₂ : ι → X} {c₁ c₂ : ι → ℝ} {rank : ι → ℕ}
open FoldExit.ExitData FoldExit.AiryPole
open FoldExit.PoleData
variable {D₁ D₂ : ℝ → ℝ}
variable {J : Bounds d₀}
variable {W₀ : Type} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  {f₁ f₂ : ℝ → W₀}

lemma density_divide (hf : BoundedDensity f₁ d C) (hs : s ∈ Icc 0 d) (ht : t ∈ Icc 0 d) :
    accumulated f₁ s + (∫ x in s..t, f₁ x) = accumulated f₁ t :=
  intervalIntegral.integral_add_adjacent_intervals (hf.integral hs)
    ((hf.integral hs).symm.trans (hf.integral ht))

lemma endpoint_cost (hf : BoundedDensity f₁ d C) (hs : s ∈ Icc 0 d) :
    ‖accumulated f₁ d-accumulated f₁ s‖ ≤ C*(d-s) := by
  have hh : ∀ x ∈ uIoc s d, ‖f₁ x‖ ≤ C := by
    rw [uIoc_of_le hs.2]
    exact fun x hx => hf.bound x ⟨hs.1.trans_lt hx.1,hx.2⟩
  rw [← density_divide hf hs (right_mem_Icc.mpr (hs.1.trans hs.2)),add_sub_cancel_left]
  simpa only [abs_of_nonneg (sub_nonneg.mpr hs.2)] using
    intervalIntegral.norm_integral_le_of_norm_le_const hh

lemma interior_cost (hε : 0 < ε) (ht : t ∈ Icc ε 1) (hK : 0 ≤ K)
    (he : ∀ x ∈ Ioc ε t, ‖f₁ x-f₂ x‖ ≤ K*x⁻¹) :
    ‖∫ x in ε..t, f₁ x-f₂ x‖ ≤ K*logWeight ε := by
  have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Icc ε t) :=
    (continuousOn_id' _).inv₀ (fun _ hx => (hε.trans_le hx.1).ne')
  have hi : IntervalIntegrable (fun x : ℝ => x⁻¹) volume ε t := hc.intervalIntegrable_of_Icc ht.1
  have hlog : (∫ x in ε..t, x⁻¹) = Real.log t-Real.log ε := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
    rw [uIcc_of_le ht.1]
    exact fun x hx => Real.hasDerivAt_log (hε.trans_le hx.1).ne'
  refine (intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall he)
    (hi.const_mul K)).trans ?_
  rw [intervalIntegral.integral_const_mul,hlog]
  exact mul_le_mul_of_nonneg_left (by
    unfold logWeight
    linarith only [Real.log_nonpos (hε.trans_le ht.1).le ht.2,neg_le_abs (Real.log ε)]) hK

lemma integral_error (hf : BoundedDensity f₁ a C) (hg : BoundedDensity f₂ b C)
    (hε : 0 < ε) (ht : t ∈ Icc ε 1) (ha : t ≤ a) (hb : t ≤ b) (hK : 0 ≤ K)
    (he : ∀ x ∈ Ioc 0 t, ‖x • f₁ x-x • f₂ x‖ ≤ K) :
    ‖accumulated f₁ t-accumulated f₂ t‖ ≤ (C+C)*ε + K*logWeight ε := by
  have h₁ : ε ∈ Icc 0 a := ⟨hε.le,ht.1.trans ha⟩
  have h₂ : ε ∈ Icc 0 b := ⟨hε.le,ht.1.trans hb⟩
  have h₃ : t ∈ Icc 0 a := ⟨hε.le.trans ht.1,ha⟩
  have h₄ : t ∈ Icc 0 b := ⟨hε.le.trans ht.1,hb⟩
  rw [← density_divide hf h₁ h₃,← density_divide hg h₂ h₄,add_sub_add_comm,
    ← intervalIntegral.integral_sub ((hf.integral h₁).symm.trans (hf.integral h₃))
      ((hg.integral h₂).symm.trans (hg.integral h₄)),add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (hf.size h₁) (hg.size h₂))) (interior_cost hε ht hK ?_))
  intro x hx
  have hp := hε.trans hx.1
  have hh := he x ⟨hp,hx.2⟩
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hp.le] at hh
  rwa [← div_eq_mul_inv,le_div_iff₀' hp]

end FoldExit.Quadrature
