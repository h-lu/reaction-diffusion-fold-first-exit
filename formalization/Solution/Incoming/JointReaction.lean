module

public import Solution.Incoming.DerivativeBall
public import Solution.Incoming.MemoryApplication

@[expose] public section

/-! # The same derivative constants for every spectral rank -/

noncomputable section
open Set
open scoped ContDiff
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {R M : ℝ} {u v : X} {f : JointDomain → X}

def jointFast (p : Model) (n : ℕ) (x : JointDomain) := F p n x.1 x.2.1 x.2.2

lemma jointFast_proj (p : Model) (n : ℕ) :
    (fun x => proj n (jointFast p 0 x)) = jointFast p n := by
  funext x
  simp only [jointFast,F,proj_zero]

lemma jointSlow_proj (p : Model) (n : ℕ) :
    (fun x => proj n (jointSlow p 0 x)) = jointSlow p n := by
  funext x
  unfold jointSlow G
  rw [proj_zero,← projCLM_eq_proj n (_ + _),map_add,projCLM_eq_proj,projCLM_eq_proj,proj_flat]

lemma joint_mem {e : ℝ} (he : |e| < R) (hu : ‖u‖ < R) (hv : ‖v‖ < R) :
    ‖(e,u,v)‖ < R := by
  simpa only [Prod.norm_def,Real.norm_eq_abs] using max_lt he (max_lt hu hv)

lemma joint_zero_mem (hu : ‖u‖ < R) (hv : ‖v‖ < R) :
    ‖((0:ℝ),u,v)‖ < R :=
  joint_mem (by rw [abs_zero]; exact (norm_nonneg _).trans_lt hu) hu hv

lemma partial_parameter (h : DerivativeBall f R M)
    (hu : ‖u‖ < R) (hv : ‖v‖ < R) :
    deriv (fun e => f (e,u,v)) 0 = fderiv ℝ f (0,u,v) (1,0,0) :=
  ((h.diff _ (joint_zero_mem hu hv)).hasFDerivAt.comp_hasDerivAt
    (l := f) 0 ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 (u,v)))).deriv

lemma partial_fast (h : DerivativeBall f R M)
    (hu : ‖u‖ < R) (hv : ‖v‖ < R) (y : X) :
    fderiv ℝ (fun x => f (0,x,v)) u y = fderiv ℝ f (0,u,v) (0,y,0) := by
  have he := ((h.diff _ (joint_zero_mem hu hv)).hasFDerivAt.comp
    (f := fun x : X => ((0:ℝ),x,v)) u
    ((hasFDerivAt_const (0:ℝ) u).prodMk ((hasFDerivAt_id u).prodMk
      (hasFDerivAt_const v u)))).fderiv
  exact congrArg (fun A : X →L[ℝ] X => A y) he

lemma norm_partial_parameter (h : DerivativeBall f R M)
    (hu : ‖u‖ < R) (hv : ‖v‖ < R) :
    ‖deriv (fun e => f (e,u,v)) 0‖ ≤ M := by
  rw [partial_parameter h hu hv]
  refine ((fderiv ℝ f (0,u,v)).le_opNorm _).trans ?_
  simpa [Prod.norm_def] using h.bound _ (joint_zero_mem hu hv)

lemma norm_partial_fast (h : DerivativeBall f R M)
    (hu : ‖u‖ < R) (hv : ‖v‖ < R) :
    ‖fderiv ℝ (fun x => f (0,x,v)) u‖ ≤ M := by
  have hb := h.bound _ (joint_zero_mem hu hv)
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hb) ?_
  intro y
  rw [partial_fast h hu hv]
  refine ((fderiv ℝ f (0,u,v)).le_opNorm _).trans ?_
  rw [show ‖((0:ℝ),y,(0:X))‖ = ‖y‖ by simp [Prod.norm_def]]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

lemma reaction_remainder (h : DerivativeBall f R M) (hM : 0 ≤ M)
    {w : X} {e : ℝ} (he : |e| < R) (hw : ‖w‖ < R) (hu : ‖u‖ < R) (hv : ‖v‖ < R) :
    ‖f (e,w,v) - f (0,u,v) - (fderiv ℝ (fun x => f (0,x,v)) u (w-u) +
      e • deriv (fun a => f (a,u,v)) 0)‖ ≤ M * (max |e| ‖w-u‖)^2 := by
  have ht := h.taylor hM (joint_zero_mem hu hv) (joint_mem he hw hv)
  have hn : ‖(e,w,v) - ((0:ℝ),u,v)‖ = max |e| ‖w-u‖ := by
    simp [Prod.norm_def]
  have heq : (e,w,v) - ((0:ℝ),u,v) = ((0:ℝ),w-u,(0:X)) + e • ((1:ℝ),(0:X),(0:X)) := by
    ext <;> simp
  rw [hn,heq,map_add,map_smul] at ht
  rw [partial_parameter h hu hv,partial_fast h hu hv]
  exact ht

end FoldExit.Incoming
