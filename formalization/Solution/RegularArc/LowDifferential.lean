module

public import Solution.RegularArc.RegularBounds

@[expose] public section

/-! # Differentiation of the equilibrium identity at positive height -/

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

abbrev lowD (ip : IncomingParams p) (v : X) := fderiv ℝ (chart ip).low v
abbrev lowSlope (ip : IncomingParams p) (v : X) := slope ip ((chart ip).low v) v
abbrev lowJet (ip : IncomingParams p) (v : X) := fderiv ℝ (flux ip) ((chart ip).low v,v)

lemma low_differential (hv : RootField ip 0 v) (hh : 0 < (chart ip).height v) :
    HasFDerivAt (chart ip).low (lowD ip v) v :=
  ((hv.lower.2.2.2.2.2.2 hh).2.1.differentiableAt (by norm_num)).hasFDerivAt

lemma low_negative (hv : RootField ip 0 v) (hh : 0 < (chart ip).height v) :
    lowSlope ip v < 0 := (hv.lower.2.2.2.2.2.2 hh).2.2

lemma low_flux (j : VelocityBounds ip.rp.fc C) (hv : RootField ip 0 v)
    (hh : 0 < (chart ip).height v) (u : X) :
    lowSlope ip v * lowD ip v u + lowJet ip v (0,u) = 0 := by
  let b := fun y : X => ((chart ip).low y,y)
  have hd : HasFDerivAt b ((lowD ip v).prod (ContinuousLinearMap.id ℝ X)) v :=
    (low_differential hv hh).prodMk (hasFDerivAt_id v)
  have hj := in_domain ip hv.mean hv.small
  have hf := (flux_diff j hj).hasFDerivAt.comp (g:=flux ip) (f:=b) v hd
  have he : (fun _ : X => (0:ℝ)) =ᶠ[𝓝 v] flux ip ∘ b :=
    (Relaxation.root_near hv hh).mono fun _ h => h.2.2.1.symm
  have h₀ := DFunLike.congr_fun ((hf.congr_of_eventuallyEq he).unique (hasFDerivAt_const 0 v)) u
  change lowJet ip v (lowD ip v u,u) = 0 at h₀
  rw [show (lowD ip v u,u) = lowD ip v u • ((1:ℝ),(0:X))+(0,u) by simp,
    map_add,map_smul,smul_eq_mul, mul_comm (lowD ip v u)] at h₀
  rw [lowSlope,slope_eq j hj]
  exact h₀

lemma eval_gap {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {L : E →L[ℝ] F} {f : ι → E →L[ℝ] F} {y z : ι → E}
    (hf : Tendsto f l (𝓝 L)) (hb : ∀ᶠ i in l, ‖y i‖ ≤ C)
    (hz : Tendsto (fun i => y i-z i) l (𝓝 0)) :
    Tendsto (fun i => f i (y i)-L (z i)) l (𝓝 0) := by
  have h₁ := (tendsto_iff_norm_sub_tendsto_zero.mp hf).mul_const C
  rw [zero_mul] at h₁
  have h₂ : Tendsto (fun i => (f i-L) (y i)) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) (hb.mono fun i hi =>
        ((f i-L).le_opNorm (y i)).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))) h₁)
  have h₃ := h₂.add ((L.continuous.tendsto 0).comp hz)
  simpa only [Function.comp_def,sub_apply,map_sub,sub_add_sub_cancel,
    map_zero,add_zero] using h₃

end FoldExit.RegularArc
