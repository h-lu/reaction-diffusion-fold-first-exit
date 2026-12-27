module

public import Solution.CoeffError.VariationTransfer

public section

/-! # Application of a changing derivative to a changing smooth direction -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.CoeffError
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Regularity FoldExit.Smoothing FoldExit.SmoothGraph FoldExit.Inner
variable {ι H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {p : Model} {gp : GraphParams p} {s : ι → ℝ} {N : ι → ℕ} {l j k : ℕ}
  {a b : ι → ℝ} {u v w y : ι → X} {f : ℕ → ℝ × X → H} {L : ℝ}

lemma direction_size {F : ℝ × X → H} {x : ℝ × X} {B C : ℝ} {w : X}
    (h : JetBound k F x B) (hk : 0 < k) (hw : ‖w‖ ≤ C) :
    ‖fderiv ℝ F x (0,w)‖ ≤ B*C := by
  refine (jet_apply h hk).trans (mul_le_mul_of_nonneg_left ?_ h.nonneg)
  simpa [Prod.norm_def] using hw

lemma direction_moved {F : ℝ × X → H} {x y : ℝ × X} {B C D t : ℝ} {w w' : X}
    (h : ∀ x ∈ histSet gp, JetBound 4 F x B)
    (hx : x ∈ histSet gp) (hy : y ∈ histSet gp) (hxy : ‖x-y‖ ≤ C*t)
    (hw : ‖w'‖ ≤ D) (hd : ‖w-w'‖ ≤ D*t) :
    ‖fderiv ℝ F x (0,w) - fderiv ℝ F y (0,w')‖ ≤ (B*D + B*C*D)*t := by
  have hb := (h _ hx).nonneg
  have hv : Convex ℝ (histSet gp) := convex_univ.prod (convex_ball 0 _)
  have ht := (JetBound.lipschitz hv (fun x h' => (h x h').derivative) (by decide) hy hx).trans
    (mul_le_mul_of_nonneg_left hxy hb)
  have h₁ : ‖fderiv ℝ F x (0,w) - fderiv ℝ F x (0,w')‖ ≤ B*(D*t) := by
    rw [← map_sub,Prod.mk_sub_mk,sub_self]
    exact direction_size (h _ hx) (by decide) hd
  have h₂ : ‖fderiv ℝ F x (0,w') - fderiv ℝ F y (0,w')‖ ≤ B*(C*t)*D := by
    rw [← sub_apply]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ht
      (by simpa [Prod.norm_def] using hw) (norm_nonneg _) ((norm_nonneg _).trans ht))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))

lemma Inputs.along (h : Inputs gp s a b u v) (hs : floor p N s l)
    (hj : controlled gp f 4) (hp : precise gp f) (hd : paired s w y) (hy : regularFamily p y) :
    paired s (fun i => fderiv ℝ (f (N i)) (a i,u i) (0,w i))
      (fun i => fderiv ℝ (f 0) (b i,v i) (0,y i)) := by
  obtain ⟨C,hc,hc'⟩ := h.close
  obtain ⟨D,hD,hd⟩ := hd
  obtain ⟨j,hj'⟩ := hp.slow hj (by decide) l
  obtain ⟨B,hB,hf⟩ := hj
  obtain ⟨A,hA,ha⟩ := h.full j
  obtain ⟨L,hL,hl⟩ := hy j
  obtain ⟨K,hK,hp⟩ := hj' (max A L) (hA.trans (le_max_left _ _))
  refine pair_of (C := B*D) (by positivity) ?_ (D := B*D+B*C*D+K) (by positivity) ?_
  · exact fun i => ⟨direction_size (hf _ _ (h.domain i).1) (by decide) (hd i).1,
      direction_size (hf _ _ (h.domain i).2) (by decide) (hd i).2.1⟩
  intro i
  have ht := direction_moved (hf (N i)) (h.domain i).1 (h.domain i).2 (hc' i).2.2
    (hd i).2.1 (hd i).2.2
  have hq := (hp (N i) (b i) (v i) (y i) (h.right i)
    ((ha i).mono (le_max_left _ _)) ((hl i).mono (le_max_right _ _))).trans (hs.cost hK i)
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ht hq)

end FoldExit.CoeffError
