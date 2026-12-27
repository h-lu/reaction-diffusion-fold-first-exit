module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Solution.Profiles.PrescribedBranch

@[expose] public section

/-! # Classical spatial derivatives of fields in the Neumann domain -/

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


def wave (p : Model) (j : ℕ) := (j : ℝ) * Real.pi / p.L

def flux (p : Model) (u : X) (t : ℝ) :=
  ∑' j, (-wave p j * coef p u j) * sinMode p j t

lemma flux_left (p : Model) (u : X) : flux p u (edge p) = 0 := by
  simp [flux,edge,sinMode_left_bdry]

lemma flux_majorant (hl : 0 < p.L) (hu : lap p u v) (j : ℕ) (t : ℝ) :
    ‖(-wave p j * coef p u j) * sinMode p j t‖ ≤
      (|coef p u j|+|coef p v j|)*Real.sqrt 2 := by
  have hw : 0 ≤ wave p j := by unfold wave; positivity
  have hv : coef p v j = -(wave p j)^2 * coef p u j := by
    rw [coef,coef,hu j]; unfold μ wave; ring
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_of_nonneg hw,hv,
    abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (wave p j))]
  refine mul_le_mul ?_ (sinMode_abs_le _ _ _) (abs_nonneg _) (by positivity)
  have hh : wave p j ≤ 1+(wave p j)^2 := by nlinarith [sq_nonneg (wave p j-1)]
  simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right hh (abs_nonneg (coef p u j))

lemma field_deriv (hl : 0 < p.L) (hu : lap p u v) (t : ℝ) :
    HasDerivAt (value p u) (flux p u t) t := by
  refine hasDerivAt_tsum (g:=fun j x => coef p u j * mode p j x)
    (g':=fun j x => (-wave p j * coef p u j) * sinMode p j x)
    (y₀:=(0:ℝ)) (((summable_abs_coef hl u).add (summable_abs_coef hl v)).mul_right (Real.sqrt 2))
    ?_ (flux_majorant hl hu) ?_ t
  · intro j x
    exact ((hasDerivAt_mode p j x).const_mul (coef p u j)).congr_deriv (by unfold wave; ring)
  · refine ((summable_abs_coef hl u).mul_right (Real.sqrt 2)).of_norm_bounded fun j => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (mode_abs_le _ _ _) (abs_nonneg _)

lemma flux_deriv (hl : 0 < p.L) (hu : lap p u v) (t : ℝ) :
    HasDerivAt (flux p u) (value p v t) t := by
  refine hasDerivAt_tsum (g:=fun j x => (-wave p j * coef p u j) * sinMode p j x)
    (g':=fun j x => coef p v j * mode p j x) (y₀:=(0:ℝ))
    ((summable_abs_coef hl v).mul_right (Real.sqrt 2)) ?_ ?_ ?_ t
  · intro j x
    apply ((hasDerivAt_sinMode p j x).const_mul (-wave p j * coef p u j)).congr_deriv
    rw [coef,coef,hu j]; unfold μ wave; ring
  · intro j x
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (mode_abs_le _ _ _) (abs_nonneg _)
  · exact (((summable_abs_coef hl u).add (summable_abs_coef hl v)).mul_right
      (Real.sqrt 2)).of_norm_bounded fun j => flux_majorant hl hu j 0

lemma flux_estimate (hl : 0 < p.L) (hu : lap p u v) (hw : lap p w z) (ht : t ∈ domK p) :
    |flux p u t - flux p w t| ≤ embedding p * ‖v - z‖ * p.L := by
  have hd (a : ℝ) := (flux_deriv hl hu a).sub (flux_deriv hl hw a)
  have he : edge p ∈ domK p := ⟨le_rfl,by unfold edge; linarith⟩
  have hb (a : ℝ) (_ : a ∈ domK p) : ‖value p v a - value p z a‖ ≤ embedding p * ‖v-z‖ := by
    rw [Real.norm_eq_abs,← value_subtract hl]
    exact value_abs_le hl _ _
  have hh := (convex_Icc (-(p.L/2)) (p.L/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a _ => (hd a).hasDerivWithinAt) hb he ht
  simp only [Pi.sub_apply,flux_left,sub_self,sub_zero,Real.norm_eq_abs] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (embedding_nn _) (norm_nonneg _)))
  unfold edge
  exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩

end FoldExit.Profiles
