module

public import Solution.Impulse.SourceErrors

@[expose] public section

/-! # Continuity and integrated size of the exact remainders -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Impulse
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Packets
open FoldExit.Separation hiding mass
open FoldExit.Convolution FoldExit.LocalFlow FoldExit.Dual FoldExit.Leakage
open FoldExit.Tails MeasureTheory
variable {γ L A M T D : ℝ} {r₁ r₂ : Run} {u₀ v₀ : X} {U V f g₁ : ℝ → X}
  {P R Y Z : ℝ → ℝ} {J : Upper.Context h}
open FoldExit.Homogeneous
open FoldExit.Injection
variable {u' v' z z' ξ η : X} {u₁ v₁ : ℝ → X} {N₀ : ℕ} {τ : ℝ}

lemma directions (H : Motion h x y ε T) :
    ContinuousOn (Injection.du m x y ε) (Icc 0 T) ∧
    ContinuousOn (Injection.dv m x y ε) (Icc 0 T) ∧
    ContinuousOn (freeV p x y ε) (Icc 0 T) := by
  obtain ⟨hu,hv⟩ := (h.H.entry 0 x H.base ε H.param).stopped.mild H.live.1
  obtain ⟨hu',hv'⟩ := (h.H.entry 0 y H.perturbed ε H.param).stopped.mild H.live.2
  unfold Injection.du Injection.dv errU errV freeV
  simp only [proj_zero]
  exact ⟨hu'.2.1.sub hu.2.1,hv'.2.1.sub hv.2.1,
    continuousOn_heat_apply_pair p (by fun_prop) (fun _ ht => mul_nonneg H.param.1.le ht.1)
      continuousOn_const⟩

lemma error_cont (H : Motion h x y ε T) :
    ContinuousOn (fastError p m x y ε) (Icc 0 T) ∧ ContinuousOn (slowError p m x y ε) (Icc 0 T) := by
  obtain ⟨hu,hv⟩ := (h.H.entry 0 x H.base ε H.param).stopped.mild H.live.1
  obtain ⟨_,hv'⟩ := (h.H.entry 0 y H.perturbed ε H.param).stopped.mild H.live.2
  obtain ⟨hx,hy,hz⟩ := directions H
  have hu₁ := hu.2.1
  have hv₁ := hv.2.1
  have hv₂ := hv'.2.1
  have hl := ip.rp.fc.fb.hL
  unfold fastError slowError slowRest
  simp only [← QCLM_eq_Q,← mulXCLM_apply p hl]
  constructor <;> fun_prop

lemma point_majorant (H : Motion h x y ε T) : Majorant T (pointError p m x y ε) :=
  (majorant_norm (error_cont H).1 p 2).plus (majorant_norm (error_cont H).2 p 2)

def errorConstant (h : Setup ip B m E b θ I) (K : ℝ) :=
  2 * sourceFactor p ip.R_inc * residualCost K (dissipation p B.b) h.L *
    (integralCost (dissipation p B.b) h.L + 1)

theorem error_mass (P : Perturbation h x y ε T false H n j α) (hK : Gain K) :
    mass ε T (pointError p m x y ε) ≤
      errorConstant h K / Real.sqrt (q p n) * Separation.mass p H n α := by
  have ha := height_nn p H n P.amp
  have hf := sourceFactor_pos p ip.hR_inc_pos.le
  have hg := residualCost_pos hK h.W.slope h.W.bound.pos
  have hc := mul_nonneg hf.le (mul_nonneg hg.le (div_nonneg ha (Real.sqrt_nonneg (q p n))))
  have hm := P.toMotion.activity_majorant 1 (P.budget 0).1.1
  refine (mass_mono P.param.1.le P.time (point_majorant P.toMotion) (hm.left hc)
    (fun _ ht => point_estimate P hK ht)).trans ?_
  rw [mass_left]
  refine (mul_le_mul_of_nonneg_left P.energy_mass hc).trans_eq ?_
  simp only [duration,Bool.false_eq_true,ite_false,Separation.mass,errorConstant]
  ring

end FoldExit.Impulse
