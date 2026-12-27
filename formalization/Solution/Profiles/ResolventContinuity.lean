module

public import Solution.Profiles.DensityContinuity

public section

/-! # Continuity of the inverse in the Neumann graph norm -/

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


open FoldExit.Correction FoldExit.Convolution

lemma product_limit {us : ι → X} (hl : 0 < p.L) (hu : Tendsto us l (𝓝 u))
    (hv : Tendsto vs l (𝓝 v)) :
    Tendsto (fun i => mulX p (us i) (vs i)) l (𝓝 (mulX p u v)) := by
  have hm : Continuous (fun y : Input => mulXCLM p hl y.1 y.2) := by fun_prop
  have ht := (hm.tendsto _).comp (hu.prodMk_nhds hv)
  simpa only [Function.comp_def,mulXCLM_apply] using ht

lemma subtract_equations (hl : 0 < p.L)
    (hd : lap p z (-(v + mulX p u z))) (hd' : lap p z' (-(v' + mulX p u' z'))) :
    Linear p 0 u' (z'-z) (v'-v+(mulX p u' z - mulX p u z)) := by
  refine ⟨proj_zero _,?_⟩
  have hh := lap_subtract hd' hd
  rw [proj_zero,← Dual.mul_eq hl,← mulXCLM_apply p hl u' (z'-z),map_sub,
    mulXCLM_apply,mulXCLM_apply]
  convert hh using 1
  abel

lemma resolvent_limit {us zs : ι → X} (hl : 0 < p.L) (hg : 0 < γ)
    (hu : Tendsto us l (𝓝 u)) (hv : Tendsto vs l (𝓝 v))
    (hd : lap p z (-(v + mulX p u z)))
    (he : ∀ᶠ i in l, controls p 0 (us i-flat (-γ)) (γ/4) ∧
      lap p (zs i) (-(vs i + mulX p (us i) (zs i)))) :
    Tendsto zs l (𝓝 z) ∧ Tendsto (fun i => -(vs i + mulX p (us i) (zs i))) l
      (𝓝 (-(v + mulX p u z))) := by
  have ht := (product_limit hl hu (tendsto_const_nhds (x:=z))).sub_const (mulX p u z)
  have hm := (((hv.sub_const v).add ht).norm.const_mul (2/γ))
  rw [sub_self,sub_self,add_zero,norm_zero,mul_zero] at hm
  have hz : Tendsto zs l (𝓝 z) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ hm
    filter_upwards [he] with i hi
    have ha := (subtract_equations hl hd hi.2).inverse hl hg hi.1 (j:=0) (by decide)
    simpa only [lower_zero] using ha
  exact ⟨hz,(hv.add (product_limit hl hu hz)).neg⟩

end FoldExit.Profiles
