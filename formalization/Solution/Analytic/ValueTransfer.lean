module

public import Solution.Analytic.HeatPairs

public section

/-! # Transferring a pointwise comparison to moving inputs -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Analytic
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Regularity FoldExit.Smoothing FoldExit.SmoothGraph FoldExit.Inner FoldExit.CoeffError
variable {ι H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {p : Model} {gp : GraphParams p} {s : ι → ℝ} {N : ι → ℕ} {k : ℕ}
  {a b : ι → ℝ} {u v w y : ι → X} {f : ℕ → ℝ × X → H} {K : ℝ}

lemma values (h : Inputs gp s a b u v) (hk : 0 < k)
    (hj : controlled gp f k) (h0 : based gp f) (hK : 0 < K)
    (hp : ∀ i, ‖f (N i) (b i,v i)-f 0 (b i,v i)‖ ≤ K*s i) :
    paired s (fun i => f (N i) (a i,u i)) (fun i => f 0 (b i,v i)) := by
  obtain ⟨C,hc,hc'⟩ := h.close
  obtain ⟨B,hB,hf⟩ := hj
  obtain ⟨L,hL,hl⟩ := h0
  refine pair_of (C := L*(1+C)) (by positivity) ?_ (D := B*C+K) (by positivity) ?_
  · intro i
    exact ⟨(hl _ _ (h.domain i).1).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hc' i).1) hL.le),(hl _ _ (h.domain i).2).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hc' i).2.1) hL.le)⟩
  intro i
  have hv : Convex ℝ (histSet gp) := convex_univ.prod (convex_ball 0 _)
  have ht := (JetBound.lipschitz hv (hf (N i)) hk (h.domain i).2 (h.domain i).1).trans
    (mul_le_mul_of_nonneg_left (hc' i).2.2 (zero_le_one.trans hB))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add ht (hp i)).trans_eq (by ring))

lemma directions (h : Inputs gp s a b u v)
    (hj : controlled gp f 4) (hd : paired s w y) (hK : 0 < K)
    (hp : ∀ i, ‖fderiv ℝ (f (N i)) (b i,v i) (0,y i)-
      fderiv ℝ (f 0) (b i,v i) (0,y i)‖ ≤ K*s i) :
    paired s (fun i => fderiv ℝ (f (N i)) (a i,u i) (0,w i))
      (fun i => fderiv ℝ (f 0) (b i,v i) (0,y i)) := by
  obtain ⟨C,hc,hc'⟩ := h.close
  obtain ⟨D,hD,hd⟩ := hd
  obtain ⟨B,hB,hf⟩ := hj
  refine pair_of (C := B*D) (by positivity) ?_ (D := B*D+B*C*D+K) (by positivity) ?_
  · exact fun i => ⟨direction_size (hf _ _ (h.domain i).1) (by decide) (hd i).1,
      direction_size (hf _ _ (h.domain i).2) (by decide) (hd i).2.1⟩
  intro i
  have ht := direction_moved (hf (N i)) (h.domain i).1 (h.domain i).2 (hc' i).2.2
    (hd i).2.1 (hd i).2.2
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ht (hp i))

end FoldExit.Analytic
