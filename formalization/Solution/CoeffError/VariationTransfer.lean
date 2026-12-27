module

public import Solution.CoeffError.SmoothInputs

@[expose] public section

/-! # Comparing outputs when both the rank and the point vary -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.CoeffError
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Regularity FoldExit.Smoothing FoldExit.SmoothGraph FoldExit.Inner
variable {ι H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {p : Model} {gp : GraphParams p} {s : ι → ℝ} {N : ι → ℕ} {l j k : ℕ}
  {a b : ι → ℝ} {u v w y : ι → X} {f : ℕ → ℝ × X → H} {L : ℝ}

def floor (p : Model) (N : ι → ℕ) (s : ι → ℝ) (l : ℕ) := ∀ i, 1 / q p (N i)^l ≤ s i

lemma floor.pos (h : floor p N s l) (i : ι) : 0 < s i :=
  (one_div_pos.mpr (pow_pos (q_pos p _) _)).trans_le (h i)

lemma floor.cost (h : floor p N s l) (hL : 0 ≤ L) (i : ι) :
    L / q p (N i)^l ≤ L*s i := by
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left (h i) hL

def based (gp : GraphParams p) (f : ℕ → ℝ × X → H) :=
  ∃ K > (0:ℝ), ∀ n, ∀ x ∈ histSet gp, ‖f n x‖ ≤ K*(1+‖x‖)

lemma variation_bound (h : controlled gp f (k+1)) : based gp (vary f) := by
  obtain ⟨C,hc,h⟩ := h
  have hc' := one_pos.trans_le hc
  refine ⟨C,hc',fun n x hx => (jet_apply (h n x hx) (Nat.succ_pos _)).trans
    (mul_le_mul_of_nonneg_left ?_ hc'.le)⟩
  simp [Prod.norm_def]

lemma fast_bound (hL : 0 < p.L) (gp : GraphParams p) : based gp (jointGraph hL gp) := by
  obtain ⟨C,hc,h⟩ := surface_control hL gp
  have hc' := one_pos.trans_le hc
  refine ⟨C,hc',?_⟩
  intro n x hx
  have hz : jointGraph hL gp n 0 = 0 := by
    change flat 0 + graphFluct p hL gp n 0 0 = 0
    have he : flat 0 = 0 := by ext; simp [flat_apply]
    have ht := graphFluct_flat hL gp n 0 0 (by rw [abs_zero]; exact gp.hR_pos)
    rw [he] at ht
    simp [he,ht]
  have hv : Convex ℝ (histSet gp) := convex_univ.prod (convex_ball 0 _)
  have hu : (0 : ℝ × X) ∈ histSet gp := hist_mem.mpr (by simpa using gp.hR_pos)
  have hh := JetBound.lipschitz hv (h n) (by decide) hu hx
  rw [hz,sub_zero,sub_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hc'.le)

lemma Inputs.value (h : Inputs gp s a b u v) (hs : floor p N s l) (hk : 0 < k)
    (hj : controlled gp f k) (h0 : based gp f) (hp : precise gp f) :
    paired s (fun i => f (N i) (a i,u i)) (fun i => f 0 (b i,v i)) := by
  obtain ⟨C,hc,hc'⟩ := h.close
  obtain ⟨B,hB,hf⟩ := hj
  obtain ⟨L,hL,hl⟩ := h0
  obtain ⟨j,hj⟩ := hp l
  obtain ⟨A,hA,ha⟩ := h.full j
  obtain ⟨K,hK,hp⟩ := hj A (zero_le_one.trans hA)
  refine pair_of (C := L*(1+C)) (by positivity) ?_ (D := B*C+K) (by positivity) ?_
  · intro i
    exact ⟨(hl _ _ (h.domain i).1).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hc' i).1) hL.le),(hl _ _ (h.domain i).2).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hc' i).2.1) hL.le)⟩
  intro i
  have hv : Convex ℝ (histSet gp) := convex_univ.prod (convex_ball 0 _)
  have ht := (JetBound.lipschitz hv (hf (N i)) hk (h.domain i).2 (h.domain i).1).trans
    (mul_le_mul_of_nonneg_left (hc' i).2.2 (zero_le_one.trans hB))
  have hq := (hp (N i) (b i,v i) ((h.right i).trans (by linarith only [gp.hR_pos])) (ha i)).trans
    (hs.cost hK i)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add ht hq).trans_eq (by ring))

end FoldExit.CoeffError
