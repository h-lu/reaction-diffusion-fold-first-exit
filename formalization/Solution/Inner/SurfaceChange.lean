module

public import Solution.Inner.SurfaceBounds

@[expose] public section

/-! # Changing the base point and the two velocities in a graph projection -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {fc : FoldChartParams p} {ip : IncomingParams p} {n : ℕ}
    {g : Chart} {s t e a b K Y M C d : ℝ} {u v w y V W : X} {z : Contact} {r : Run}

lemma alongSurface_change {f h : X} {L N T : ℝ}
    (hs : ‖fderiv ℝ (surface g) (a,v)‖ ≤ K)
    (hd : ‖fderiv ℝ (surface g) (a,v) - fderiv ℝ (surface g) (b,w)‖ ≤ K*d)
    (hf : ‖f-h‖ ≤ L) (hv : ‖V-W‖ ≤ N) (ht : max ‖h‖ ‖W‖ ≤ T) :
    ‖alongSurface g a v f V - alongSurface g b w h W‖ ≤
      L + (K * max L N + K*d*T) := by
  let D := fderiv ℝ (surface g) (a,v)
  let E := fderiv ℝ (surface g) (b,w)
  let x := (avg f,V)
  let y := (avg h,W)
  have h₁ : ‖x-y‖ ≤ max L N := by
    rw [Prod.norm_def]
    exact max_le_max (((lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0)
      (f-h) 0)).trans hf) hv
  have h₂ : ‖y‖ ≤ T := by
    rw [Prod.norm_def]
    exact (max_le_max (lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) h 0) le_rfl).trans ht
  have h₃ : ‖D x-E y‖ ≤ K * max L N + K*d*T := by
    rw [show D x-E y = D (x-y)+(D-E) y by rw [map_sub,sub_apply]; abel]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (D.le_opNorm _).trans (mul_le_mul hs h₁ (norm_nonneg _) ((norm_nonneg _).trans hs))
    exact ((D-E).le_opNorm _).trans (mul_le_mul hd h₂ (norm_nonneg _) ((norm_nonneg _).trans hd))
  change ‖f-D x-(h-E y)‖ ≤ _
  rw [show f-D x-(h-E y) = f-h-(D x-E y) by abel]
  exact (norm_sub_le _ _).trans (add_le_add hf h₃)

def firstResponse (p : Model) (n : ℕ) (u v y : X) :=
  fderiv ℝ (jointFast p n) (0,u,v) (1,y,0)

lemma firstResponse_eq (A : OperatorWindow ip) (hu : ‖u‖ < ip.R_inc) (hv : ‖v‖ < ip.R_inc)
    (n : ℕ) (y : X) :
    firstResponse p n u v y = F₁ p n u v + fderiv ℝ (fun x => F p n 0 x v) u y := by
  rw [firstResponse,show ((1:ℝ),y,(0:X)) = ((1:ℝ),(0:X),(0:X)) + ((0:ℝ),y,(0:X)) by simp,
    map_add,← partial_parameter (A.fast n) hu hv,← partial_fast (A.fast n) hu hv y]
  rfl

lemma firstResponse_bound (A : OperatorWindow ip) (hu : ‖u‖ < ip.R_inc)
    (hv : ‖v‖ < ip.R_inc) (n : ℕ) (hy : ‖y‖ ≤ Y) :
    ‖firstResponse p n u v y‖ ≤ A.Fbound * max 1 Y := by
  have ht : ‖((1:ℝ),y,(0:X))‖ ≤ max 1 Y := by
    simpa [Prod.norm_def] using max_le_max (le_refl (1:ℝ)) hy
  exact ((fderiv ℝ (jointFast p n) (0,u,v)).le_opNorm _).trans
    (mul_le_mul ((A.fast n).bound _ (joint_zero_mem hu hv)) ht (norm_nonneg _) A.hF.le)

end FoldExit.Inner
