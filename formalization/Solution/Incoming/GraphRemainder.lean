module

public import Solution.Incoming.FinitePartRate

@[expose] public section

/-! # First-order expansion on the fast equilibrium graph -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {n : ℕ} {B : Box} {u v w : X}
    {a e d K Y L W : ℝ}

lemma scalar_remainder {f : ℝ → X} (hd : Differentiable ℝ f) (hL : 0 ≤ L)
    (hl : ∀ a b : ℝ, ‖deriv f a-deriv f b‖ ≤ L * |a-b|) (a b : ℝ) :
    ‖f a-f b-(a-b) • deriv f b‖ ≤ L * |a-b|^2 := by
  let g := fun y => f y - (y-b) • deriv f b
  have hg : ∀ y, HasDerivAt g (deriv f y-deriv f b) y := by
    intro y
    have hx := (hd y).hasDerivAt.sub (((hasDerivAt_id' y).sub_const b).smul_const (deriv f b))
    rw [one_smul] at hx
    exact hx
  have hm : ∀ y ∈ uIcc b a, ‖deriv g y‖ ≤ L * |a-b| := by
    intro y hy
    rw [(hg y).deriv]
    exact (hl y b).trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hy) hL)
  have hb := (convex_uIcc b a).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => (hg y).differentiableAt) hm left_mem_uIcc right_mem_uIcc
  simp only [g,sub_self,zero_smul,sub_zero,Real.norm_eq_abs] at hb
  rw [sub_right_comm,sq,← mul_assoc]
  exact hb

structure GraphRemainder (ip : IncomingParams p) (L : ℝ) : Prop where
  pos : 0 < L
  bound : ∀ {n : ℕ} {v : X}, RootField ip n v → ∀ a : ℝ,
    let g := buildChart ip.rp.fc n
    let Y := deriv (fun y => g.U y v) (g.low v)
    ‖g.U a v - g.lower v - (a-g.low v) • Y‖ ≤ L * |a-g.low v|^2

lemma graph_remainder (ip : IncomingParams p) : ∃ L, GraphRemainder ip L := by
  let fc := ip.rp.fc
  obtain ⟨L,hL,h⟩ := graphU_deriv_a_lip fc.fb.hL fc.fb.gp
  refine ⟨L,hL,?_⟩
  intro n v hv a g Y
  have hd : Differentiable ℝ (fun y => g.U y v) := fun y =>
    ((contDiffAt_graphU_five fc.fb.hL fc.fb.gp n y hv.graph_radius).comp y
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  exact scalar_remainder hd hL.le (fun _ _ => h n hv.graph_radius) a (g.low v)

lemma GraphRemainder.fast (h : GraphRemainder ip L) (hv : RootField ip n v)
    (hy : ‖u - (buildChart ip.rp.fc n).U a v‖ ≤ Y*e) :
    let g := buildChart ip.rp.fc n
    let V := deriv (fun y => g.U y v) (g.low v)
    ‖u - g.lower v - (a-g.low v) • V‖ ≤ Y*e + L*|a-g.low v|^2 := by
  intro g V
  rw [show u - g.lower v - (a-g.low v) • V = u - g.U a v +
    (g.U a v - g.lower v - (a-g.low v) • V) by abel]
  exact (norm_add_le _ _).trans (add_le_add hy (h.bound hv a))

end FoldExit.Incoming
