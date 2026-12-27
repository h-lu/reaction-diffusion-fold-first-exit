module

public import Solution.Geometry.CutoffNemytskii

@[expose] public section

/-! # Partial derivatives of the two zero-parameter germs -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Entry
open FoldExit.Spectral FoldExit.Geometry

variable {p : Model} {B : Box} {g f : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {i j n : ℕ}
    {a b c r δ t : ℝ}

def fast (p : Model) (x : ℝ × ℝ) := p.f (x.1,x.2,0)
def slow (p : Model) (x : ℝ × ℝ) := p.g (x.1,x.2,0)

lemma fast_smooth (h : regular p (x.1,x.2,0)) : ContDiffAt ℝ ∞ (fast p) x :=
  ((contDiffAt_fst.pow 2).sub contDiffAt_snd).add
    (h.1.comp x (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)))

lemma slow_smooth (h : regular p (x.1,x.2,0)) : ContDiffAt ℝ ∞ (slow p) x :=
  h.2.comp x (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))

lemma du_eq (h : DifferentiableAt ℝ f x) : du f x = fderiv ℝ f x (1,0) :=
  (h.hasFDerivAt.comp_hasDerivAt x.1
    ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))).deriv

lemma dv_eq (h : DifferentiableAt ℝ f x) : dv f x = fderiv ℝ f x (0,1) :=
  (h.hasFDerivAt.comp_hasDerivAt x.2
    ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))).deriv

lemma du_smooth (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (du f) x := by
  have hf : ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y (1,0)) x :=
    (h.fderiv_right (by simp)).clm_apply contDiffAt_const
  apply hf.congr_of_eventuallyEq
  filter_upwards [(h.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)] with y hy
  exact du_eq (hy.differentiableAt (by simp))

lemma dv_smooth (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (dv f) x := by
  have hf : ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y (0,1)) x :=
    (h.fderiv_right (by simp)).clm_apply contDiffAt_const
  apply hf.congr_of_eventuallyEq
  filter_upwards [(h.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)] with y hy
  exact dv_eq (hy.differentiableAt (by simp))

lemma fast_uu (ha : admissible p) : du (du (fast p)) 0 = 2 := by
  have he := d11_f_eq_two ha
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at he
  exact he

end FoldExit.Entry
