module

public import Solution.Analytic.BoostLaplace

@[expose] public section

/-! # A compact graph interval whose speed points outward at both ends -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Analytic
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
variable {p : Model} {n k j l : ℕ} {r t s a b c R M A C L K : ℝ} {u v w y : X}
variable {g : Chart} {gp : GraphParams p} {fc : FoldChartParams p} {B : Box}
  {α β D Y : ℝ} {f d : ℝ → X} {o : ℝ → ℝ}
variable {hL : 0 < p.L}

abbrev U (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ) (v : X) (a : ℝ) :=
  graphU p hL gp n a v
abbrev force (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ) (v : X) (a : ℝ) :=
  F p n 0 (U hL gp n v a) v
abbrev velocity (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ) (v : X) (a : ℝ) :=
  avg (force hL gp n v a)

structure Arc (hL : 0 < p.L) (gp : GraphParams p) (v : X) (α β : ℝ) : Prop where
  slow : ‖v‖ < gp.V_g
  interval : α ≤ β
  mean : ∀ a ∈ Icc α β, |a| < gp.A_g
  left : velocity hL gp 0 v α ≤ 0
  right : 0 ≤ velocity hL gp 0 v β

variable {q : Arc hL gp v α β}

lemma Arc.inside (q : Arc hL gp v α β) : ‖v‖ < gp.R_g := q.slow.trans_le gp.hV_le_R

lemma Arc.derivative (q : Arc hL gp v α β) (n : ℕ) (a : ℝ) :
    HasDerivAt (U hL gp n v) (deriv (U hL gp n v) a) a := by
  have hd : DifferentiableAt ℝ (fun b => graphU p hL gp n b v) a :=
    ((contDiffAt_graphU_five hL gp n a q.inside).comp a
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  exact hd.hasDerivAt

lemma Arc.equation (q : Arc hL gp v α β) (n : ℕ) (ha : a ∈ Icc α β) :
    lap p (U hL gp n v a) (velocity hL gp n v a • deriv (U hL gp n v) a - force hL gp n v a) :=
  (invariantAt_graphChart hL gp n (q.mean a ha) q.slow).2.2.2.2.2

lemma Arc.weighted (q : Arc hL gp v α β) (r t : ℝ) (hc : 0 ≤ C)
    (hs : ∀ a ∈ Icc α β, ‖boost r t (force hL gp 0 v a)‖ ≤ C) :
    ∀ a ∈ Icc α β, ‖boost r t (Q (U hL gp 0 v a))‖ ≤ 2*C/μ p 1 := by
  let J := (boost r t).comp QCLM
  let u := U hL gp 0 v
  have hd (a : ℝ) (_ : a ∈ Icc α β) :
      HasDerivAt (fun a => J (u a)) (J (deriv u a)) a :=
    J.hasFDerivAt.comp_hasDerivAt a (q.derivative 0 a)
  have hj (w : X) : J w = boost r t (Q w) := congrArg (boost r t) (QCLM_eq_Q w)
  simp_rw [← hj]
  refine maximum_damping (d := fun a => J (deriv u a)) hL q.interval q.left q.right hd ?_ ?_ hc
  · intro a _
    rw [hj,boost_Q,avg_Q]
  intro a ha
  refine ⟨J (force hL gp 0 v a),?_,?_⟩
  · rw [← map_smul,← map_sub,hj,hj]
    exact boost_lap (q.equation 0 ha) r t
  rw [hj,boost_Q]
  exact ((norm_Q_le _).trans (hs a ha)).trans
    (le_add_of_nonneg_left (mul_nonneg (half_pos (mu_pos hL one_pos)).le (norm_nonneg _)))

end FoldExit.Analytic
