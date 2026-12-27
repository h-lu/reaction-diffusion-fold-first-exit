module

public import Solution.Incoming.LowerSegment

@[expose] public section

/-! # Quadratic remainder of the reduced slow field on the outer interval -/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {n : ℕ} {B : Box} {v w : X} {k : ℝ}

lemma RootRegion.chain (h : RootRegion ip n k w) (A : OperatorWindow ip)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) (y : X) :
    let g := buildChart ip.rp.fc n
    fderiv ℝ (slow p n g) w y =
      fderiv ℝ (jointSlow p n) (0,g.lower w,w) (0,fderiv ℝ g.lower w y,y) := by
  intro g
  have hd := (h.lower_diff hc h.positive).hasFDerivAt
  have hg := ((A.slow n).diff _ (joint_zero_mem h.graph h.small)).hasFDerivAt
  have he := (hg.comp (f := fun z : X => ((0:ℝ),g.lower z,z)) w
    ((hasFDerivAt_const (0:ℝ) w).prodMk (hd.prodMk (hasFDerivAt_id w)))).fderiv
  exact congrArg (fun d : X →L[ℝ] X => d y) he

def OperatorWindow.remainder (A : OperatorWindow ip) :=
  A.Gbound * (fieldLip ip ^ 2 + A.duLip)

lemma OperatorWindow.remainder_nonneg (A : OperatorWindow ip) : 0 ≤ A.remainder :=
  mul_nonneg A.hG.le (add_nonneg (sq_nonneg _) A.duLip_nonneg)

lemma slow_taylor (A : OperatorWindow ip)
    (hc : chartOK p n (buildChart ip.rp.fc n) B)
    (hseg : ∀ t ∈ Icc (0:ℝ) 1, RootRegion ip n k (along w v t)) :
    let g := buildChart ip.rp.fc n
    ‖slow p n g v - slow p n g w - fderiv ℝ (slow p n g) w (v-w)‖ ≤
      A.remainder * k^3 * ‖v-w‖^2 := by
  intro g
  have h₀ := hseg 0 (left_mem_Icc.mpr zero_le_one)
  have h₁ := hseg 1 (right_mem_Icc.mpr zero_le_one)
  rw [along_zero] at h₀
  rw [along_one] at h₁
  let x := ((0:ℝ),g.lower w,w)
  let y := ((0:ℝ),g.lower v,v)
  let d := ((0:ℝ),fderiv ℝ g.lower w (v-w),v-w)
  let D := fderiv ℝ (jointSlow p n) x
  have hx : ‖x‖ < ip.R_inc := joint_zero_mem h₀.graph h₀.small
  have hy : ‖y‖ < ip.R_inc := joint_zero_mem h₁.graph h₁.small
  have hxy : ‖y-x‖ ≤ fieldLip ip*k*‖v-w‖ := by
    unfold x y
    rw [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),Prod.norm_def]
    exact h₁.fields h₀
  have ht := ((A.slow n).taylor A.hG.le hx hy).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hxy 2) A.hG.le)
  have hl : ‖y-x-d‖ ≤ A.duLip*k^3*‖v-w‖^2 := by
    have he : y-x-d = ((0:ℝ),g.lower v-g.lower w-fderiv ℝ g.lower w (v-w),(0:X)) := by
      simp only [x,y,d,Prod.mk_sub_mk,sub_self]
    rw [he]
    simpa [Prod.norm_def] using lower_taylor A hc hseg
  have hd := (D.le_opNorm _).trans (mul_le_mul ((A.slow n).bound _ hx) hl (norm_nonneg _) A.hG.le)
  rw [map_sub] at hd
  rw [h₀.chain A hc]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (D (y-x)) _).trans
    ((add_le_add ht hd).trans ?_)
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h₀.unit (by decide : 2 ≤ 3))
    (mul_nonneg A.hG.le (sq_nonneg (fieldLip ip)))) (sq_nonneg ‖v-w‖)
  unfold OperatorWindow.remainder
  linarith only [hh]

end FoldExit.Incoming
