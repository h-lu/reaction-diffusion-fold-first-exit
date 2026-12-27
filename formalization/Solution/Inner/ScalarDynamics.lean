module

public import Solution.Inner.ScalarData

public section

/-! # Exact evolution of the two mean errors -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}

lemma w_deriv (h : q.bounded K) (hs : s < q.pole) :
    HasDerivAt q.W (q.k*q.W s^2+q.ν*s) s :=
  hasDerivAt_wFun h.kpos h.npos hs

lemma first_deriv (h : q.bounded K) (hs : s < q.pole) (e : ℝ) :
    HasDerivAt (q.first e) (2*q.k*q.W s*q.first e s+q.rhs e s) s :=
  correction_deriv h.kpos h.npos hs

lemma difference_deriv (h : q.bounded K) (hs : s < q.pole) (he : 0 < e)
    (hu : DifferentiableAt ℝ u s) :
    HasDerivAt (fun t => u t-q.W t)
      ((2*q.k*q.W s+q.k*(u s-q.W s))*(u s-q.W s) +
        η e*(q.rhs e s+q.discrepancy e u s)) s := by
  refine (hu.hasDerivAt.sub (w_deriv h hs)).congr_deriv ?_
  unfold ScalarData.discrepancy
  rw [add_sub_cancel,mul_div_cancel₀ _ (eta_positive he).ne']
  ring

lemma defect_deriv (h : q.bounded K) (hs : s < q.pole) (he : 0 < e)
    (hu : DifferentiableAt ℝ u s) :
    HasDerivAt (q.defect e u)
      (2*q.k*q.W s*q.defect e u s +
        (q.k*(u s-q.W s)^2/η e+q.discrepancy e u s)) s := by
  have hd := difference_deriv h hs he hu
  refine ((hd.div_const (η e)).sub (first_deriv h hs e)).congr_deriv ?_
  unfold ScalarData.defect
  have := eta_positive he
  field_simp
  ring

lemma weighted_deriv (h : q.bounded K) (hs : s < q.pole) (he : 0 < e)
    (hu : DifferentiableAt ℝ u s) :
    HasDerivAt (fun t => q.Y t ^ 2 * q.defect e u t)
      (q.Y s ^ 2 * (q.k*(u s-q.W s)^2/η e + q.discrepancy e u s)) s := by
  have hy : HasDerivAt (fun t => q.Y t ^ 2) (-2*q.k*q.W s*q.Y s^2) s :=
    band_y_deriv h.kpos h.npos hs
  exact (hy.mul (defect_deriv h hs he hu)).congr_deriv (by ring)

end FoldExit.Inner
