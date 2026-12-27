module

public import Solution.Analytic.ArcForcing

public section

/-! # Exponential comparison of graph values and mean velocities -/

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
variable {δ m : ℝ}

lemma Arc.compare (q : Arc hL gp v α β) (n : ℕ)
    (hb : ∀ a ∈ Icc α β, ‖high n (force hL gp 0 v a)‖ ≤ M) :
    ∀ a ∈ Icc α β, ‖U hL gp 0 v a-U hL gp n v a‖ ≤ 2*(3*M)/μ p 1 := by
  let u := U hL gp 0 v
  let w := U hL gp n v
  let G := force hL gp 0 v
  let H := force hL gp n v
  have hp := (norm_nonneg _).trans (hb α (left_mem_Icc.mpr q.interval))
  refine maximum_damping (f := fun a => u a-w a) (d := fun a => deriv u a-deriv w a)
    hL q.interval q.left q.right (fun a _ => (q.derivative 0 a).sub (q.derivative n a))
    ?_ ?_ (by positivity)
  · intro a _
    exact sub_eq_zero.mpr ((avg_graphU hL gp 0 a q.inside).trans (avg_graphU hL gp n a q.inside).symm)
  intro a ha
  have hf : ‖G a-H a‖ ≤ μ p 1/8*‖u a-w a‖+M :=
    (q.difference n ha).trans (add_le_add le_rfl (hb a ha))
  refine ⟨(G a-H a)-(avg (G a)-avg (H a)) • deriv w a,?_,
    adjust (norm_deriv_graphU_a_le hL gp n a q.inside) hf⟩
  have hi : velocity hL gp 0 v a • (deriv u a-deriv w a) -
      ((G a-H a)-(avg (G a)-avg (H a)) • deriv w a) =
      (avg (G a) • deriv u a-G a) - (avg (H a) • deriv w a-H a) := by
    change avg (G a) • _ - _ = _
    rw [smul_sub,sub_smul]
    abel
  rw [hi]
  exact lap_subtract (q.equation 0 ha) (q.equation n ha)

theorem exponential_graph (gp : GraphParams p) (hL : 0 < p.L) (h : Size gp δ A C) :
    ∃ M > (0:ℝ), ∀ {v α β r}, SmallArc hL gp v α β r δ → ∀ n, ∀ a ∈ Icc α β,
      ‖U hL gp 0 v a-U hL gp n v a‖ ≤ M*Real.exp (-r*n) ∧
      |velocity hL gp 0 v a-velocity hL gp n v a| ≤ M*Real.exp (-r*n) := by
  let D := C*(2*A)^2+δ
  have hμ := mu_pos hL one_pos
  have hd : 0 < D := add_pos_of_nonneg_of_pos (mul_nonneg h.cost.le (sq_nonneg _)) h.radius
  let K := 2*(3*D)/μ p 1
  have hk : 0 < K := by unfold K; positivity
  refine ⟨max K (μ p 1/8*K+D),hk.trans_le (le_max_left _ _),?_⟩
  intro v α β r q n a ha
  have hb (a : ℝ) (ha : a ∈ Icc α β) := (q.forcing h ha).tail q.nonneg n
  have hu := (q.compare n hb a ha).trans_eq
    (by change 2*(3*(Real.exp (-r*n)*D))/μ p 1 = K*Real.exp (-r*n); unfold K; ring)
  have he := (Real.exp_pos (-r*n)).le
  refine ⟨hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he),?_⟩
  refine ((avg_norm _ _).trans (q.difference n ha)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ μ p 1/8))
    (hb a ha)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) he)
  unfold D
  exact le_of_eq (by ring)

end FoldExit.Analytic
