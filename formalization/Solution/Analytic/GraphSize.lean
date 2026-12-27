module

public import Solution.Analytic.GraphArc

@[expose] public section

/-! # Uniform choices for the analytic graph estimate -/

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

structure Size (gp : GraphParams p) (δ A C : ℝ) : Prop where
  radius : 0 < δ
  cost : 0 < C
  small : δ ≤ A
  analytic : Quadratic p (2*A) C
  start : δ+gp.C_v*δ ≤ A
  improve : δ+2*(C*(2*A)^2+δ)/μ p 1 ≤ A

lemma Size.pos (h : Size gp δ A C) : 0 < A := h.radius.trans_le h.small

lemma choose_size (ha : admissible p) (hx : analyticZero p) (gp : GraphParams p) :
    ∃ δ A C, Size gp δ A C := by
  obtain ⟨a,ha',C,hC,h⟩ := analytic_reaction ha hx
  have hμ := mu_pos ha.1 one_pos
  let A := min (a/2) (μ p 1/(16*C))
  have hA : 0 < A := by unfold A; positivity
  have hi : 2*A ≤ a := (le_div_iff₀' (by norm_num)).mp (min_le_left _ _)
  have ht : 16*C*A ≤ μ p 1 := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  have hv := gp.hC_v_pos
  let δ := min (A/(1+gp.C_v)) (A/2/(1+2/μ p 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hf : δ+gp.C_v*δ ≤ A := by
    rw [← one_add_mul]
    exact (le_div_iff₀' (by positivity)).mp (min_le_left _ _)
  have hs : (1+2/μ p 1)*δ ≤ A/2 :=
    (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  refine ⟨δ,A,C,hδ,hC,(le_add_of_nonneg_right (mul_pos hv hδ).le).trans hf,
    fun r hr t ht A' hu => h r hr t ht A' (hu.trans hi),hf,?_⟩
  have hh : 2*(C*(2*A)^2)/μ p 1 ≤ A/2 := by
    rw [div_le_iff₀ hμ]
    linarith only [mul_le_mul_of_nonneg_right ht hA.le]
  linarith only [hh,hs,show 2*(C*(2*A)^2+δ)/μ p 1 =
    2*(C*(2*A)^2)/μ p 1 + (2/μ p 1)*δ by ring]

def strip (r δ : ℝ) (v : X) := ∀ t ≥ (0:ℝ), ‖boost r t v‖ ≤ δ

lemma strip.norm (h : strip r δ v) (hr : 0 ≤ r) : ‖v‖ ≤ δ :=
  (norm_le_boost hr le_rfl v).trans (h 0 le_rfl)

lemma strip.tail (h : strip r δ v) (hr : 0 ≤ r) (n : ℕ) :
    ‖high n v‖ ≤ Real.exp (-r*n)*δ :=
  (boost_weak hr n v).trans
    (mul_le_mul_of_nonneg_left (h _ (by positivity)) (Real.exp_pos _).le)

end FoldExit.Analytic
