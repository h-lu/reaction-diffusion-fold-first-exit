module

public import Solution.ReducedError.HeightResidual

public section

/-! # Inverse square-root comparison at unequal retained dimensions -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.ReducedError
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner hiding amplitude
variable {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
  {J : LagRates} {q₀ E : ℝ} {x : Input} {r : Run} {z : Contact} {m : Family}
open FoldExit.Smoothing
variable {l : ℕ} {b β θ : ℝ}
variable {φ : Reaction} {w' y' : X} {e' : ℝ}
variable {U : Set Input} {δ : ℝ}
open FoldExit.Tails
variable {γ α c d₀ : ℝ} {r' : Run}
open FoldExit.LocalFlow
variable {v₀ u₀ z₀ w₀ : X}
open FoldExit.Dual
variable {F G H U₁ V₁ F₁ G₁ : ℝ → ℝ} {σ τ η₀ : ℝ}
open FoldExit.Convolution
variable {P : ℝ × ℝ → Prop} {B₁ B₂ A₁ A₂ : ℝ}
variable {i₁ i₂ : Kind}
variable {I : Branch}
open FoldExit.Leakage
open FoldExit.Recovery
variable {z' : Contact} {g₀ : Chart}
variable {gp : GraphParams p} {fc : FoldChartParams p} {n' : ℕ} {a' : ℝ}

lemma height_drop (ha : |a| < fc.A_c) (hb : |b| < fc.A_c) (hw : ‖w‖ < fc.Z_c)
    (hab : a ≤ b) (hf : b ≤ (buildChart fc n).fold w) :
    let g := buildChart fc n
    (5/6)*(g.fold w-b)*(b-a) ≤ g.hgt a w - g.hgt b w := by
  intro g
  let f := fun x => g.hgt x w
  let U := Ioo (-fc.A_c) fc.A_c
  have hfU : g.fold w ∈ U := abs_lt.mp
    (by have := chart_fold_abs_le fc n hw; change |g.fold w| ≤ _ at this
        linarith only [this,fc.hA_eq,fc.hA_pos])
  have hcd (x : ℝ) (hx : x ∈ U) : ContDiffAt ℝ 2 f x :=
    ((chart_hgt_contDiffAt fc n (coordinate_A (abs_lt.mpr hx)) hw).comp x
      (contDiffAt_id.prodMk contDiffAt_const)).of_le (by norm_num)
  have hd (x : ℝ) (hx : x ∈ U) : DifferentiableAt ℝ (deriv f) x :=
    (((hcd x hx).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
      contDiffAt_const).differentiableAt (by norm_num)
  have hh (x : ℝ) (hx : x ∈ U) : 5/6 ≤ deriv (deriv f) x := by
    have h := (chart_hgt_d2 fc n (abs_lt.mpr hx) hw).1
    rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_zero] at h
    exact h
  have hs : Icc a b ⊆ U := Icc_subset_Ioo (abs_lt.mp ha).1 (abs_lt.mp hb).2
  have hb' (x : ℝ) (hx : x ∈ Icc a b) : deriv f x ≤ -(5/6)*(g.fold w-b) := by
    have h := (convex_Ioo (-fc.A_c) fc.A_c).mul_sub_le_image_sub_of_le_deriv
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableWithinAt)
      (fun y hy => hh y (interior_subset hy)) x (hs hx) (g.fold w) hfU (hx.2.trans hf)
    rw [show deriv f (g.fold w) = 0 from chart_fold_d0 fc n hw] at h
    linarith only [h,hx.2]
  have h := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
    (fun x hx => (hcd x (hs hx)).continuousAt.continuousWithinAt)
    (fun x hx => ((hcd x (hs (interior_subset hx))).differentiableAt
      (by norm_num)).differentiableWithinAt)
    (fun x hx => hb' x (interior_subset hx))
    a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
  change _ ≤ f a - f b
  linarith only [h]

lemma lower_height (h : onLower p n (buildChart fc n) y) :
    let g := buildChart fc n
    avg y = g.hgt (g.low y) (Q y) := by
  have hc := chartOK_buildChart fc n (B:=⟨0,0,0,0⟩) (by simp [fc.hA_pos]) fc.hV_pos
  exact ((hc.2.2.2.2.2.2 _ h.1 _ h.2.1).2.1).mp h.2.2.1

lemma lower_drop (h : onLower p n (buildChart fc n) y)
    (hr : t/8 ≤ (buildChart fc n).height y)
    (ha : |a| < fc.A_c) (hle : a ≤ (buildChart fc n).low y) :
    let g := buildChart fc n
    Real.sqrt t * (g.low y-a) ≤ 6*(g.hgt a (Q y)-avg y) := by
  intro g
  have hh := height_drop ha h.2.1 h.1.2.2 hle h.2.2.2.1
  have hf := lower_height h
  have hq := (chart_hgt_quad fc n h.2.1.le h.1.2.2).2
  unfold Chart.height at hr
  have hp : 0 ≤ g.fold (Q y)-g.low y := sub_nonneg.mpr h.2.2.2.1
  have hs : Real.sqrt t ≤ 5*(g.fold (Q y)-g.low y) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    unfold g
    linarith only [hr,hq,hf,sq_nonneg ((buildChart fc n).fold (Q y)-(buildChart fc n).low y)]
  refine (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hle)).trans ?_
  unfold g
  linarith only [hh,hf]

end FoldExit.ReducedError
