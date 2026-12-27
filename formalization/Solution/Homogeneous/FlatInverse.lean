module

public import Solution.Homogeneous.FlatDerivatives

@[expose] public section

/-! # Diagonal form of the lower equilibrium derivative -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Homogeneous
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

def lowerFactor (p : Model) (a b : ℝ) (j : ℕ) :=
  dy p.f (a,b,0)/(μ p j-dx p.f (a,b,0))

lemma flat_gap (hr : AtRoot ip 0 (flat b)) (hu : lowerU ip.rp.fc 0 (flat b) = flat a)
    (j : ℕ) : μ p j-dx p.f (a,b,0) ≠ 0 := by
  intro hh
  have he := sub_eq_zero.mp hh
  have hs := hr.safe
  rw [hu] at hs
  let h := (graph ip).height (flat b)
  have hp : 0 < h := hr.positive
  have hz : axis j = 0 := by
    refine hr.toRootField.trivial_kernel (lt_min hp one_pos) (min_le_right _ _)
      ((div_le_self (le_min hp.le zero_le_one) (by norm_num : (1:ℝ) ≤ 4)).trans (min_le_left _ _))
      (proj_zero _) ?_
    change lap p (axis j) (-fderiv ℝ (fun u => F p 0 0 u (flat b)) (lowerU ip.rp.fc 0 (flat b)) (axis j))
    rw [hu,fderiv_F_u_flat ip.rp.fc.fb.hL 0 hs (proj_zero _)]
    change lap p (axis j) (-(dx p.f (a,b,0) • axis j))
    intro k
    rw [← he,lp.coeFn_neg,Pi.neg_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,axis_apply]
    split
    · subst k; ring
    simp
  have hh' := axis_norm j
  simp [hz] at hh'

lemma lower_factor (hr : AtRoot ip 0 (flat b)) (hu : lowerU ip.rp.fc 0 (flat b) = flat a)
    (y : X) (j : ℕ) :
    lowerD ip.rp.fc 0 (flat b) y j = lowerFactor p a b j * y j := by
  have hs := hr.safe
  rw [hu] at hs
  have he := lowerD_eq hr.lower hr.positive hr.safe (proj_zero y)
  have hl := (solveLin_spec ip.rp.fc 0 hr.lower hr.positive
    (proj_zero (-fastV p 0 (lowerU ip.rp.fc 0 (flat b)) (flat b) y))).2
  rw [← he] at hl
  change lap p _ (-fastV p 0 (lowerU ip.rp.fc 0 (flat b)) (flat b) y -
    fderiv ℝ (fun u => F p 0 0 u (flat b)) (lowerU ip.rp.fc 0 (flat b)) _) at hl
  rw [hu,flat_fv ip.rp.fc.fb.hL hs,fderiv_F_u_flat ip.rp.fc.fb.hL 0 hs (proj_zero _)] at hl
  have h := hl j
  let d := lowerD ip.rp.fc 0 (flat b) y
  change -(dy p.f (a,b,0)*y j)-dx p.f (a,b,0)*d j = -μ p j*d j at h
  rw [lowerFactor,div_mul_eq_mul_div,eq_div_iff (flat_gap hr hu j)]
  change d j * _ = _
  linarith only [h]

end FoldExit.Homogeneous
