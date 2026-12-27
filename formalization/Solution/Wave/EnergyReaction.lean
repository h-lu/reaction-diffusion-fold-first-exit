module

public import Solution.Wave.Fluctuation

public section

/-! # Energy control of the nonconstant reaction terms -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Wave
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate MeasureTheory
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t s T C c K E : ℝ} {n k : ℕ} {x y : Input} {m : Family} {z z' : Contact}
    {r r' : Run} {v w : X} {u u' f g : ℝ → X} {d : ℝ → ℝ}
variable {R L M a b δ α l σ : ℝ} {u₀ v₀ : X}

lemma lip_scalar {f : Reaction} {x y : Point} (hx : ‖x‖ < R) (hy : ‖y‖ < R)
    (hd : ∀ z : Point, ‖z‖ < R → DifferentiableAt ℝ f z)
    (hb : ∀ z : Point, ‖z‖ < R → ‖fderiv ℝ f z‖ ≤ M) :
    |f y - f x| ≤ M * ‖y-x‖ :=
  (convex_ball (0 : Point) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => hd z (mem_ball_zero_iff.mp hz)) (fun z hz => hb z (mem_ball_zero_iff.mp hz))
    (mem_ball_zero_iff.mpr hx) (mem_ball_zero_iff.mpr hy)

lemma mean_lip (hc : ScalarWindow p R M) (hx : ‖(a,b,e)‖ < R) (hy : ‖(c,b,e)‖ < R) :
    |p.f (c,b,e) - p.f (a,b,e)| ≤ M * |c-a| := by
  have hl := lip_scalar hx hy
    (fun z hz => (contDiffAt_f_reaction (hc.diff z hz).1).differentiableAt (by simp)) hc.fast
  simpa [Prod.norm_def,Real.norm_eq_abs] using hl

lemma energy_reaction (hL : 0 < p.L) (hc : ScalarWindow p R M) (h : Range p v w e R)
    {f : Reaction} (hd : ∀ z : Point, ‖z‖ < R → DifferentiableAt ℝ f z)
    (hb : ∀ z : Point, ‖z‖ < R → ‖fderiv ℝ f z‖ ≤ M)
    (hm : Memℓp (pointwise p f e v w) 2) :
    spatial p 0 (Q (bundle (pointwise p f e v w))) ≤
      M * (spatial p 0 (Q v) + spatial p 0 (Q w)) := by
  let c := f (meanState v w e)
  let u := bundle (pointwise p f e v w)
  have he : Q u = Q (u - flat c) := by
    have h0 : Q (flat c) = 0 := by rw [Q,avg_flat,sub_self]
    rw [← QCLM_eq_Q,← QCLM_eq_Q,map_sub,QCLM_eq_Q (flat c),h0,sub_zero]
  rw [he]
  refine (energy_Q _ _).trans (energy_from_squares hL (zero_le_one.trans hc.one) _ _ _ ?_)
  intro x hx
  have hl := lip_scalar h.mean (h.point x hx) hd hb
  rw [value_sub' hL,Spectral.value_flat,value_fluct hL,value_fluct hL]
  unfold u c
  rw [reaction_value (f := f) hL (fun y hy => (hd _ (h.point y hy)).continuousAt) hm hx]
  simpa [meanState,pointState,Prod.norm_def,Real.norm_eq_abs] using hl

lemma energy_fast (hL : 0 < p.L) (hc : ScalarWindow p R M) (h : Range p v w e R) :
    spatial p 0 (Q (F p n e v w)) ≤ M * (spatial p 0 (Q v) + spatial p 0 (Q w)) := by
  rw [F,← proj_Q_comm]
  exact (energy_project _ _ _).trans (energy_reaction hL hc h
    (fun z hz => (contDiffAt_f_reaction (hc.diff z hz).1).differentiableAt (by simp))
    hc.fast (h.safe hL hc).2.1)

lemma energy_slow (hL : 0 < p.L) (hc : ScalarWindow p R M) (h : Range p v w e R) :
    spatial p 0 (Q (G p n e v w)) ≤ M * (spatial p 0 (Q v) + spatial p 0 (Q w)) := by
  have h0 : Q (flat (-1)) = 0 := by rw [Q,avg_flat,sub_self]
  rw [G,← QCLM_eq_Q,map_add,QCLM_eq_Q,QCLM_eq_Q,h0,zero_add,← proj_Q_comm,Q_idem]
  exact (energy_project _ _ _).trans (energy_reaction hL hc h
    (fun z hz => (hc.diff z hz).2.differentiableAt (by simp))
    hc.slow (h.safe hL hc).2.2)

end FoldExit.Wave
