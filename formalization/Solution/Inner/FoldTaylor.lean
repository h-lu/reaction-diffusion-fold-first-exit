module

public import Solution.Inner.MixedTaylor
public import Solution.Geometry.FoldChart

@[expose] public section

/-! # Mean velocity coefficients at contact in the prescribed graph -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {fc : FoldChartParams p} {n : ℕ} {z : Contact}
    {C r : ℝ} {v w : X} {B : Box} {c : ℝ}

def mixed (fc : FoldChartParams p) (n : ℕ) (z : Contact) :=
  mixedOp (fun x => speed p n (buildChart fc n) x.1 x.2) (critical (buildChart fc n) z) z.v

structure VelocityBounds (fc : FoldChartParams p) (C : ℝ) : Prop where
  one : 1 ≤ C
  joint : ∀ n, ∀ x ∈ domain fc.fb.gp,
    JetBound 4 (jointSpeed fc.fb.hL fc.fb.gp n) x C

theorem velocity_bounds (fc : FoldChartParams p) : ∃ C, VelocityBounds fc C := by
  obtain ⟨C,hC,h⟩ := speed_regular fc.fb.hL fc.fb.gp
  exact ⟨C,hC,h⟩

lemma VelocityBounds.chart (H : VelocityBounds fc C) (n : ℕ) :
    ∀ x ∈ domain fc.fb.gp,
      JetBound 4 (fun y => speed p n (buildChart fc n) y.1 y.2) x C := by
  have he : (fun y : ℝ × X => speed p n (buildChart fc n) y.1 y.2) =
      jointSpeed fc.fb.hL fc.fb.gp n := by
    funext y
    exact congrArg (fun u => avg (F p n 0 u y.2))
      (show (buildChart fc n).U y.1 y.2 = jointGraph fc.fb.hL fc.fb.gp n y from rfl)
  rw [he]
  exact H.joint n

structure FoldPoint (fc : FoldChartParams p) (n : ℕ) (z : Contact) : Prop where
  inside : (critical (buildChart fc n) z,z.v) ∈ domain fc.fb.gp
  zero : speed p n (buildChart fc n) (critical (buildChart fc n) z) z.v = 0
  tangent : deriv (fun t => speed p n (buildChart fc n) t z.v) (critical (buildChart fc n) z) = 0
  quadratic : 1 ≤ 4*κ p n (buildChart fc n) z

lemma FoldPoint.constants (h : FoldPoint fc n z) (H : VelocityBounds fc C) :
    let g := buildChart fc n
    κ p n g z ∈ Icc (1/4) C ∧ |cubic p n g z| ≤ C ∧
    ‖Av p n g z‖ ≤ C ∧ ‖mixed fc n z‖ ≤ C ∧
    deriv (fun a => fderiv ℝ (speed p n g a) z.v z.V) (critical g z) = mixed fc n z z.V := by
  intro g
  have hl := mean_bound (domain_open _) (H.chart n) h.inside (by decide : 0 < 2) (by decide)
  have hu := mean_bound (domain_open _) (H.chart n) h.inside (by decide : 0 < 3) (by decide)
  have hk : |κ p n g z| ≤ C := by
    rw [κ,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans hl
  have h₀ := H.chart n _ h.inside
  refine ⟨⟨by unfold g; linarith only [h.quadratic],(le_abs_self _).trans hk⟩,
    ?_,?_,mixed_norm h₀,mixed_identity h₀ z.V⟩
  · rw [cubic,abs_div,abs_of_pos (by norm_num : (0:ℝ)<6)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans hu
  change ‖fderiv ℝ (speed p n g (critical g z)) z.v‖ ≤ C
  have hd := second_partial (h₀.diff (by decide))
  change fderiv ℝ (speed p n g (critical g z)) z.v = _ at hd
  rw [hd]
  refine ContinuousLinearMap.opNorm_le_bound _ h₀.nonneg fun w => ?_
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,Prod.norm_def,
    norm_zero,max_eq_right (norm_nonneg _)] using
      jet_apply (v := ((0:ℝ),w)) h₀ (by decide)

theorem FoldPoint.taylor (h : FoldPoint fc n z) (H : VelocityBounds fc C)
    (hr : |critical (buildChart fc n) z + r| < fc.fb.gp.A_g)
    (hw : ‖z.v+w‖ < fc.fb.gp.V_g) :
    let g := buildChart fc n
    |speed p n g (critical g z+r) (z.v+w) - κ p n g z*r^2 - cubic p n g z*r^3 -
      Av p n g z w - r * mixed fc n z w| ≤ C*(r^4+r^2*‖w‖+‖w‖^2) := by
  intro g
  unfold κ cubic Av mixed
  have ht := mixed_taylor (S := domain fc.fb.gp) (a := critical g z) (v := z.v)
    (r := r) (w := w) (f := fun x => speed p n g x.1 x.2)
    (domain_open _) (domain_convex _) (H.chart n) h.inside
    (domain_iff.mpr ⟨hr,(domain_iff.mp h.inside).2⟩) (domain_iff.mpr ⟨hr,hw⟩) h.zero h.tangent
  dsimp only at ht
  exact ht

theorem FoldPoint.pure (h : FoldPoint fc n z) (H : VelocityBounds fc C)
    (hr : |critical (buildChart fc n) z + r| < fc.fb.gp.A_g) :
    let g := buildChart fc n
    |speed p n g (critical g z+r) z.v - κ p n g z*r^2 - cubic p n g z*r^3| ≤ C*r^4 := by
  intro g
  unfold κ cubic
  have ht := cubic_taylor (S := domain fc.fb.gp) (a := critical g z) (v := z.v)
    (r := r) (f := fun x => speed p n g x.1 x.2)
    (domain_open _) (domain_convex _) (H.chart n) h.inside
    (domain_iff.mpr ⟨hr,(domain_iff.mp h.inside).2⟩) h.zero h.tangent
  dsimp only at ht
  exact ht

end FoldExit.Inner
