module

public import Solution.Homogeneous.DiagonalTerminal

public section

/-! # The two scalar derivatives of the fast reaction at the homogeneous fold -/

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

lemma smooth_fast (ha : admissible p) : ContDiffAt ℝ ∞ p.f 0 :=
  contDiffAt_f_reaction ha.2.2.choose_spec.2.self_of_nhds.1.1

lemma partial_smooth (hφ : ContDiffAt ℝ ∞ φ 0) (h : State) :
    ContDiffAt ℝ ∞ (partialR φ h) 0 :=
  (hφ.fderiv_right (by simp)).clm_apply contDiffAt_const

lemma partial_twice (hφ : ContDiffAt ℝ ∞ φ 0) (h k : State) :
    partialR (partialR φ h) k 0 = fderiv ℝ (fderiv ℝ φ) 0 k h := by
  let L : (State →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ h
  have hd := (hφ.fderiv_right (by simp : (1:WithTop ℕ∞)+1 ≤ ∞)).differentiableAt (by simp)
  have he := (L.hasFDerivAt.comp 0 hd.hasFDerivAt).fderiv
  exact DFunLike.congr_fun he k

lemma mixed (ha : admissible p) : dx (dy p.f) 0 = dy (dx p.f) 0 := by
  have hf := smooth_fast ha
  rw [dx,dy,dx,dy,partial_twice hf,partial_twice hf]
  exact (hf.isSymmSndFDerivAt (by simp)).eq _ _

lemma first_line {r : ℝ} (hf : DifferentiableAt ℝ φ (r,0,0)) :
    HasDerivAt (fun t => φ (t,0,0)) (dx φ (r,0,0)) r :=
  hf.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id' r).prodMk
    ((hasDerivAt_const r (0:ℝ)).prodMk (hasDerivAt_const r (0:ℝ))))

lemma pure_fast (ha : admissible p) : dx (dx p.f) 0 = 2 := by
  have hs := smooth_fast ha
  have ht : Tendsto (fun t : ℝ => (t,(0:ℝ),(0:ℝ))) (𝓝 0) (𝓝 (0:State)) :=
    (continuous_id.prodMk (continuous_const.prodMk continuous_const)).tendsto _
  have he : deriv (fun t => p.f (t,0,0)) =ᶠ[𝓝 0] (fun t => dx p.f (t,0,0)) := by
    filter_upwards [ht.eventually ((hs.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually
      (by simp))] with t h
    exact (first_line (h.differentiableAt (by simp))).deriv
  have h₂ := d11_f_eq_two ha
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at h₂
  exact ((first_line (r:=0) ((partial_smooth hs (1,0,0)).differentiableAt
    (by simp))).congr_of_eventuallyEq he).deriv.symm.trans h₂

end FoldExit.Curvature
