module

public import Solution.Analytic.AnalyticArc
public import Solution.SmoothGraph.ChartVariations

@[expose] public section

/-! # One-sided differences with exponentially small steps -/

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

def decay (r : ℝ) (n : ℕ) := Real.exp (-r*n)

lemma decay_pos (r : ℝ) (n : ℕ) : 0 < decay r n := Real.exp_pos _

lemma decay_one (hr : 0 ≤ r) (n : ℕ) : decay r n ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (by positivity))

lemma decay_mono (hr : s ≤ r) (n : ℕ) : decay r n ≤ decay s n :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) (by positivity))

lemma decay_half (r : ℝ) (n : ℕ) : decay r n = decay (r/2) n ^ 2 := by
  rw [sq,decay,decay,← Real.exp_add]
  congr 1
  ring

lemma step_estimate (hf : controlled gp F₀ k) (hk : 2 ≤ k)
    (hc : 0 < C) (hd : 0 < δ) (hr : 0 ≤ r) (D : ℝ) :
    ∃ M > (0:ℝ), ∀ n x y, ‖y‖ ≤ D →
      (∀ t ∈ Icc (0:ℝ) δ, x+t • y ∈ histSet gp ∧
        ‖F₀ n (x+t • y)-F₀ 0 (x+t • y)‖ ≤ C*decay r n) →
      ‖fderiv ℝ (F₀ n) x y-fderiv ℝ (F₀ 0) x y‖ ≤ M*decay (r/2) n := by
  obtain ⟨K,hK,hb⟩ := hf
  have hp := zero_lt_one.trans_le hK
  refine ⟨2*(K*D^2+C/δ^2)*δ,by positivity,?_⟩
  intro n x y hy h
  let t := δ*decay (r/2) n
  have ht : t ∈ Ioc 0 δ := ⟨mul_pos hd (decay_pos _ _),
    mul_le_of_le_one_right hd.le (decay_one (div_nonneg hr (by norm_num)) n)⟩
  obtain ⟨hx,h₁⟩ : x ∈ histSet gp ∧ ‖F₀ n x-F₀ 0 x‖ ≤ C*decay r n :=
    by simpa using h 0 ⟨le_rfl,hd.le⟩
  obtain ⟨ht',h₂⟩ := h t ⟨ht.1.le,ht.2⟩
  have he : C*decay r n = C/δ^2*t^2 := by
    rw [decay_half]
    unfold t
    field_simp
  rw [mul_assoc]
  exact two_increments ht.1
    (directional_error (hb n) hk hp.le hx ht' hy)
    (directional_error (hb 0) hk hp.le hx ht' hy) (h₁.trans_eq he) (h₂.trans_eq he)

end FoldExit.Analytic
