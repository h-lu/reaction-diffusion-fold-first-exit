module

public import Solution.Analytic.ArcPatch

@[expose] public section

/-! # Exponential errors in the scalar and field data at a common fold -/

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
open FoldExit.Inner FoldExit.SmoothGraph
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {F₀ : ℕ → ℝ × X → H} {x y' : ℝ × X} {z : Contact} {ε ρ : ℝ}

structure JetGap (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (v w : X) (α β : ℝ) (A : ℝ) : Prop where
  zero : ‖extended hL gp n (α,v)-extended hL gp 0 (α,v)‖ ≤ A
  first : ‖vary (extended hL gp) n (α,v)-vary (extended hL gp) 0 (α,v)‖ ≤ A
  second : ‖vary (vary (extended hL gp)) n (α,v)-vary (vary (extended hL gp)) 0 (α,v)‖ ≤ A
  third : ‖vary (vary (vary (extended hL gp))) n (α,v)-
    vary (vary (vary (extended hL gp))) 0 (α,v)‖ ≤ A
  slow : ‖fderiv ℝ (extended hL gp n) (α,v) (0,w)-fderiv ℝ (extended hL gp 0) (α,v) (0,w)‖ ≤ A
  value : ‖jointGraph hL gp n (β,v)-jointGraph hL gp 0 (β,v)‖ ≤ A
  direction : ‖fderiv ℝ (jointGraph hL gp n) (β,v) (0,w)-
    fderiv ℝ (jointGraph hL gp 0) (β,v) (0,w)‖ ≤ A

theorem arc_jets (hL : 0 < p.L) (h : Size gp δ A C)
    (he : 0 < ε) (hr : 0 < r) (D : ℝ) :
    ∃ M > (0:ℝ), ∀ {v w α β}, Patch hL gp v w α β r δ ε D → ∀ n,
      JetGap hL gp n v w α β (M*decay (r/8) n) := by
  obtain ⟨K,hK,h₀,h₁⟩ := value_tests hL h r
  obtain ⟨L,hL',h₂⟩ := reach_three (extended_control hL gp) hK he hr
  obtain ⟨P,hP,h₃⟩ := derivative_test (extended_control hL gp) h₀ hK he hr D
  obtain ⟨Q,hQ,h₄⟩ := derivative_test (surface_control hL gp) h₁ hK he hr D
  let M := K+L+P+Q
  have hm : 0 < M := by unfold M; positivity
  refine ⟨M,hm,?_⟩
  intro v w α β q n
  have hh := q.initial he
  have ha := left_mem_Icc.mpr hh.interval
  have hb := right_mem_Icc.mpr hh.interval
  have less {A t : ℝ} (ha : A ≤ M) (ht : r/8 ≤ t) : A*decay t n ≤ M*decay (r/8) n :=
    mul_le_mul ha (decay_mono ht n) (decay_pos _ _).le hm.le
  have hK' := less (show K ≤ M by unfold M; linarith) (show r/8 ≤ r by linarith)
  have hL₁ := less (show L ≤ M by unfold M; linarith) le_rfl
  have hp' := less (show P ≤ M by unfold M; linarith) (show r/8 ≤ r/2 by linarith)
  have hq' := less (show Q ≤ M by unfold M; linarith) (show r/8 ≤ r/2 by linarith)
  obtain ⟨h₅,h₆,h₇⟩ := h₂ n _ (q.reach he h₀ n)
  exact ⟨(h₀ hh n α ha).trans hK',h₅.trans hL₁,h₆.trans hL₁,h₇.trans hL₁,
    (h₃ q n α ha).trans hp',(h₁ hh n β hb).trans hK',(h₄ q n β hb).trans hq'⟩

end FoldExit.Analytic
