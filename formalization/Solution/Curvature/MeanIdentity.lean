module

public import Solution.Curvature.OriginReaction

@[expose] public section

/-! # The fast mean differentiated along any constraint family -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Curvature
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation MeasureTheory
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family}
  {w w' v v' u u' y ξ η : X} {g : Chart} {z z' : Contact}
  {T S t s c b σ r δ d K L A C M E a ε : ℝ} {n j k : ℕ}
  {f f' U V Z : ℝ → X} {G : ℝ → X →L[ℝ] X} {D : LagBall ip}
  {ι : Type} {l : Filter ι}
open FoldExit.Sensitivity FoldExit.Correction
variable {W : Domain ip B m}
open FoldExit.Tails
open FoldExit.Homogeneous
variable {φ : Reaction} {h : State} {Y Z₁ Z₂ : ℝ → X}

def forceD (p : Model) (u v w y : X) :=
  mulX p (react p (dx p.f) 0 u v) w + mulX p (react p (dy p.f) 0 u v) y

lemma forceD_chain (hl : 0 < p.L) (hs : safe p 0 (U t) (V t))
    (hu : HasDerivAt U u t) (hv : HasDerivAt V v t) :
    HasDerivAt (fun s => F p 0 0 (U s) (V s)) (forceD p (U t) (V t) u v) t := by
  let H := fun x : X × X => F p 0 0 x.1 x.2
  have hd : DifferentiableAt ℝ H (U t,V t) :=
    ((contDiffAt_F hl 0 hs).comp (U t,V t)
      ((contDiffAt_const (c := (0:ℝ))).prodMk contDiffAt_id)).differentiableAt (by simp)
  have h₁ := (hd.hasFDerivAt.comp (f:=fun x => (x,V t)) (U t)
    ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))).fderiv
  have h₂ := (hd.hasFDerivAt.comp (f:=fun x => (U t,x)) (V t)
    ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).fderiv
  refine (hd.hasFDerivAt.comp_hasDerivAt t (hu.prodMk hv)).congr_deriv ?_
  have he : fderiv ℝ H (U t,V t) (u,v) =
      fderiv ℝ (fun x => F p 0 0 x (V t)) (U t) u+
      fderiv ℝ (fun x => F p 0 0 (U t) x) (V t) v := by
    rw [show (u,v) = (u,(0:X))+((0:X),v) by simp,map_add]
    exact congrArg₂ (·+·) (DFunLike.congr_fun h₁.symm u) (DFunLike.congr_fun h₂.symm v)
  rw [he,fderiv_F_u_eq_mulX hl _ hs,fderiv_F_v_eq_mulX hl _ hs,proj_zero,proj_zero]
  rfl

def bend (p : Model) (u v w y : X) :=
  mulX p (reactionSlope (dx p.f) u v) w + mulX p (reactionSlope (dy p.f) u v) y

lemma forceD_curve (ha : admissible p) (h₀ : U 0 = 0) (h₁ : V 0 = 0)
    (hu : HasDerivAt U u 0) (hv : HasDerivAt V v 0)
    (hw : HasDerivAt Y w 0) (hy : HasDerivAt Z₁ y 0) :
    HasDerivAt (fun t => forceD p (U t) (V t) (Y t) (Z₁ t))
      (bend p u v (Y 0) (Z₁ 0)-y) 0 := by
  have hx := react_curve ha.1 (partial_smooth (smooth_fast ha) (1,0,0)) h₀ h₁ hu hv
  have hz := react_curve ha.1 (partial_smooth (smooth_fast ha) (0,1,0)) h₀ h₁ hu hv
  have hh := (((mulXCLM p ha.1).hasFDerivAt.comp_hasDerivAt 0 hx).clm_apply hw).add (((mulXCLM p ha.1).hasFDerivAt.comp_hasDerivAt 0 hz).clm_apply hy)
  have hd : dx p.f 0 = 0 := d1_f_zero ha
  have hs : dy p.f 0 = -1 := d2_f_eq_neg_one ha
  simp only [Function.comp_apply,mulXCLM_apply,h₀,h₁,react_zero ha.1,mulX_flat p ha.1,
    show partialR p.f (1,0,0) 0 = 0 from hd,show partialR p.f (0,1,0) 0 = -1 from hs,
    zero_smul,neg_one_smul] at hh
  exact hh.congr_deriv (by unfold bend dx dy; abel)

end FoldExit.Curvature
