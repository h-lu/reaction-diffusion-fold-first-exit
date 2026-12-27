module

public import Solution.RegularArc.RegularMean

public section

/-! # A strict derivative estimate for secants with varying normalized directions -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.RegularArc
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

lemma moving_secants {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : Y → Z} {u : Y} {L : Y →L[ℝ] Z}
    {X₁ X₂ V : ℕ → Y} (hf : HasStrictFDerivAt f L u) (hs : Tendsto g atTop (𝓝 0))
    (hp : ∀ᶠ i in atTop, 0 < g i) (hu : Tendsto X₁ atTop (𝓝 u)) (hC : 0 < C)
    (hb : ∀ᶠ i in atTop, ‖X₂ i-X₁ i‖ ≤ C*g i)
    (hV : Tendsto (fun i => (g i)⁻¹ • (X₂ i-X₁ i)-V i) atTop (𝓝 0)) :
    Tendsto (fun i => (g i)⁻¹ • (f (X₂ i)-f (X₁ i))-L (V i)) atTop (𝓝 0) := by
  have hy : Tendsto X₂ atTop (𝓝 u) := by
    have h₀ := hs.const_mul C
    rw [mul_zero] at h₀
    have ha : Tendsto (fun i => X₂ i-X₁ i) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb h₀)
    simpa only [sub_add_cancel,zero_add] using ha.add hu
  have hx : Tendsto (fun i => (g i)⁻¹ • (f (X₂ i)-f (X₁ i)-L (X₂ i-X₁ i))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro δ hδ
    have hh := hf.isLittleO.bound (div_pos (half_pos hδ) hC)
    filter_upwards [(hy.prodMk_nhds hu).eventually hh,hb,hp] with i hi h₁ h₂
    have hg : ‖f (X₂ i)-f (X₁ i)-L (X₂ i-X₁ i)‖ ≤ δ/2/C*‖X₂ i-X₁ i‖ := hi
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h₂),
      ← div_eq_inv_mul,div_lt_iff₀ h₂]
    refine (hg.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))).trans_lt ?_
    rw [← mul_assoc,div_mul_cancel₀ _ hC.ne']
    exact mul_lt_mul_of_pos_right (half_lt_self hδ) h₂
  have hd := hx.add ((L.continuous.tendsto 0).comp hV)
  simpa only [Function.comp_def,smul_sub,map_sub,map_smul,sub_add_sub_cancel,map_zero,add_zero]
    using hd

lemma slow_strict (H : OperatorWindow ip) (hu : ‖u‖ < ip.R_inc) (hv : ‖v‖ < ip.R_inc) :
    HasStrictFDerivAt (jointSlow p 0) (fderiv ℝ (jointSlow p 0) (0,u,v)) (0,u,v) := by
  let x : JointDomain := (0,u,v)
  have hx : ‖x‖ < ip.R_inc := by
    rw [Prod.norm_def,Prod.norm_def]
    exact max_lt (by simpa [x] using ip.hR_inc_pos) (max_lt hu hv)
  have hb : ∀ᶠ y in 𝓝 x, ‖y‖ < ip.R_inc := continuous_norm.continuousAt.eventually
    (gt_mem_nhds hx)
  apply hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
  · exact hb.mono fun _ hy => ((H.slow 0).diff _ hy).hasFDerivAt
  have hh := (tendsto_iff_norm_sub_tendsto_zero.mp (show Tendsto id (𝓝 x) (𝓝 x) from tendsto_id)).const_mul H.Gbound
  rw [mul_zero] at hh
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _) (hb.mono fun _ hy =>
      (H.slow 0).lip _ _ hy hx) hh)

end FoldExit.RegularArc
