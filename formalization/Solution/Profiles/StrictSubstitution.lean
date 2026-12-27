module

public import Solution.Profiles.LocalReaction

@[expose] public section

/-! # Strict differentiability of field substitution at zero -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Profiles

set_option autoImplicit false
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming
open FoldExit.Observation FoldExit.Estimate FoldExit.Regularity FoldExit.Smoothing
open FoldExit.ReducedError FoldExit.Tails FoldExit.LocalFlow FoldExit.Leakage FoldExit.Sensitivity FoldExit.Kernel
open FoldExit.Coupling FoldExit.Background FoldExit.Principal FoldExit.Detection

variable {p : Model} {B D : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {W : Sensitivity.Domain ip B m} {hl : 0 < p.L}
  {u v w z : X} {ys : ℕ → Input} {ts ss : ℕ → ℝ}
  {φ ψ : Reaction} {lam : Option ℝ} {fast : Bool} {Z Y : X →L[ℝ] X}


open FoldExit.Dual FoldExit.Stationary FoldExit.Homogeneous FoldExit.Curvature FoldExit.Density
variable {ι : Type} {l : Filter ι} {r : ι → ℝ} {vs : ι → X} {u' v' w' z' : X}

open FoldExit.Boundary FoldExit.ArcTest
variable {q₀ : Plane} {u₀ v₀ : ℝ} {ψ₀ : ℝ → ℝ}

def applyLaw (p : Model) (φ : Reaction) (x : Input) := react p φ 0 x.1 x.2

def lawD (φ : Reaction) : Input →L[ℝ] X :=
  dx φ 0 • ContinuousLinearMap.fst ℝ X X + dy φ 0 • ContinuousLinearMap.snd ℝ X X

lemma lawD_apply (φ : Reaction) (x : Input) : lawD φ x = dx φ 0 • x.1 + dy φ 0 • x.2 := rfl

lemma Local.zero (L₀ : Local p φ) (hl : 0 < p.L) (hz : φ 0 = 0) : applyLaw p φ 0 = 0 := by
  apply values_ext hl
  intro t ht
  change value p (react p φ 0 0 0) t = _
  rw [react_value hl L₀.reg L₀.origin ht,value_zero]
  exact hz

lemma remainder (hl : 0 < p.L) (u v : X) (a : ℝ) :
    specMul p u v - a • v = specMul p (u-flat a) v := by
  rw [← Dual.mul_eq hl,← Dual.mul_eq hl,← mulXCLM_apply _ hl (u-flat a),map_sub,
    sub_apply,mulXCLM_apply,mulXCLM_apply,mulX_flat _ hl]

lemma Local.strict (L₀ : Local p φ) (hl : 0 < p.L) :
    HasStrictFDerivAt (applyLaw p φ) (lawD φ) 0 := by
  rw [hasStrictFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hp := prodCost_nn p 0
  let a := ε/2 / (2*prodCost p 0+1)
  have ha : 0 < a := by unfold a; positivity
  have hh : 2*prodCost p 0*a ≤ ε/2 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ha.le).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  filter_upwards [(continuous_fst.tendsto ((0:Input),(0:Input))).eventually L₀.near,
    (continuous_snd.tendsto ((0:Input),(0:Input))).eventually L₀.near,
    L₀.averages hl (L₀.reg.partial (1,0,0)) ha,L₀.averages hl (L₀.reg.partial (0,1,0)) ha]
    with x hx hy hu hv
  have he : Sob p 0 (x.1.1-x.2.1) ‖x.1-x.2‖ :=
    sob_zero.mpr (by rw [Prod.norm_def]; exact le_max_left _ _)
  have hf : Sob p 0 (x.1.2-x.2.2) ‖x.1-x.2‖ :=
    sob_zero.mpr (by rw [Prod.norm_def]; exact le_max_right _ _)
  simp only [applyLaw,react_chord hl L₀.reg hy hx,sub_self,zero_smul,add_zero,lawD_apply,
    Prod.fst_sub,Prod.snd_sub,add_sub_add_comm,remainder hl]
  refine (sob_add (sob_product hl hu he) (sob_product hl hv hf)).norm.trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right ((add_le_add hh hh).trans_eq (add_halves _)) (norm_nonneg _)

end FoldExit.Profiles
