module

public import Solution.SmoothGraph.GraphComparison

@[expose] public section

/-! # Differentiating a value comparison by short increments -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.SmoothGraph
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails MeasureTheory
variable {p : Model} {k i j n N l : ℕ} {d s t T C L A K M R e a η : ℝ}
    {w y v : X} {gp : GraphParams p}
open scoped BoundedContinuousFunction
open FoldExit.Inner
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℕ → ℝ × X → E} {x x' : ℝ × X} {hL : 0 < p.L} {B D : ℝ}

lemma two_increments {u v b c d g : E} (ht : 0 < t)
    (hu : ‖u - b - t • d‖ ≤ A*t^2) (hv : ‖v - c - t • g‖ ≤ A*t^2)
    (hb : ‖b-c‖ ≤ B*t^2) (hw : ‖u-v‖ ≤ B*t^2) :
    ‖d-g‖ ≤ 2*(A+B)*t := by
  have he : t • (d-g) = (u-v) - (b-c) - ((u-b-t • d) - (v-c-t • g)) := by
    rw [smul_sub]; abel
  have hh := (norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add hw hb))
      ((norm_sub_le _ _).trans (add_le_add hu hv)))
  rw [← he,norm_smul,Real.norm_of_nonneg ht.le] at hh
  exact (mul_le_mul_iff_right₀ ht).mp (hh.trans_eq (by ring))

lemma directional_error {F : ℝ × X → E} (h : ∀ x ∈ histSet gp, JetBound k F x C)
    (hk : 2 ≤ k) (hc : 0 ≤ C) (hx : x ∈ histSet gp) (ht : x + t • x' ∈ histSet gp)
    (hd : ‖x'‖ ≤ D) :
    ‖F (x + t • x') - F x - t • fderiv ℝ F x x'‖ ≤ C*D^2*t^2 := by
  have hv : Convex ℝ (histSet gp) := convex_univ.prod (convex_ball 0 _)
  have h₁ := JetBound.linear_error hv h hk hx ht
  rw [map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at h₁
  exact h₁.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hd 2) (sq_nonneg _)) hc).trans_eq (by ring))

def precise (gp : GraphParams p) (f : ℕ → ℝ × X → E) :=
  ∀ l : ℕ, ∃ j : ℕ, ∀ A : ℝ, 0 ≤ A → ∃ K ≥ (0:ℝ),
    ∀ n (x : ℝ × X), ‖x.2‖ ≤ gp.R_g/2 → Sob p j x.2 A →
      ‖f n x - f 0 x‖ ≤ K / q p n ^ l

def controlled (gp : GraphParams p) (f : ℕ → ℝ × X → E) (k : ℕ) :=
  ∃ C ≥ (1:ℝ), ∀ n x, x ∈ histSet gp → JetBound k (f n) x C

lemma quotient_step (p : Model) (n l : ℕ) (hd : 0 < d) :
    0 < d/q p n^l ∧ d/q p n^l ≤ d := by
  have hq := q_pos p n
  exact ⟨by positivity,div_le_self hd.le (one_le_pow₀ (q_ge_one _ _))⟩

lemma precise.direction (h : precise gp f) (hj : controlled gp f k) (hk : 2 ≤ k) (l : ℕ) :
    ∃ j : ℕ, ∀ A : ℝ, 1 ≤ A → ∃ K ≥ (0:ℝ), ∀ n x y,
      (∀ t ∈ Icc (0:ℝ) 1, ‖(x+t • y : ℝ × X).2‖ ≤ gp.R_g/2 ∧ Sob p j (x+t • y : ℝ × X).2 A) →
      ‖y‖ ≤ A → ‖fderiv ℝ (f n) x y - fderiv ℝ (f 0) x y‖ ≤ K/q p n^l := by
  obtain ⟨j,hv⟩ := h (2*l)
  obtain ⟨C,hc,hb⟩ := hj
  refine ⟨j,?_⟩
  intro A ha
  obtain ⟨B,hB,hv'⟩ := hv A (zero_le_one.trans ha)
  refine ⟨2*(C*A^2+B),by positivity,?_⟩
  intro n x y hxy hy
  let t := 1/q p n ^ l
  obtain ⟨ht,ht'⟩ := quotient_step p n l one_pos
  have h₀ : ‖x.2‖ ≤ gp.R_g/2 ∧ Sob p j x.2 A := by simpa using hxy 0 (left_mem_Icc.mpr zero_le_one)
  have h₁ := hxy t ⟨ht.le,ht'⟩
  have hx : x ∈ histSet gp := hist_mem.mpr (h₀.1.trans_lt (half_lt_self gp.hR_pos))
  have hx' : x+t • y ∈ histSet gp := hist_mem.mpr (h₁.1.trans_lt (half_lt_self gp.hR_pos))
  have he : B/q p n^(2*l) = B*t^2 := by
    rw [mul_comm 2,pow_mul]
    unfold t
    ring
  rw [← mul_one_div]
  exact two_increments ht
    (directional_error (hb n) hk (zero_le_one.trans hc) hx hx' hy)
    (directional_error (hb 0) hk (zero_le_one.trans hc) hx hx' hy)
    ((hv' n x h₀.1 h₀.2).trans_eq he) ((hv' n _ h₁.1 h₁.2).trans_eq he)

end FoldExit.SmoothGraph
