module

public import Solution.RegularArc.ArcComparison

public section

/-! # An integrable bound for the normalized reaction residual -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.RegularArc
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.Tails FoldExit.LocalFlow FoldExit.Dual FoldExit.Recovery
open FoldExit.Transport MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input}
  {i j k n : ℕ} {a t s c C K E b θ ε L A M T D γ σ δ Y R : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {r q : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
variable {H : OperatorWindow ip}
open FoldExit.Span
variable {B₀ : Bounds h a}
variable {α β : ℝ → ℝ}
variable {F₀ W₀ D₀ Z : ℝ} {z₀ : Contact}
variable {d : FactorsX B₀}
open FoldExit.Crossing FoldExit.AiryPole FoldExit.AiryAsymp
variable {τ ρ : ℝ} {e g ξ χ : ℕ → ℝ} {qs : ℕ → Run}
variable {ι : Type} {l : Filter ι} {S : ℝ} {hs : τ < S}
variable {N : ι → ℕ} {uT : ι → ℝ}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m} {y₀ : ℝ × X}
open FoldExit.Phase
variable {hS : S ∈ Ioo τ (contact p 0 m x).T}

lemma subarc (P : Travel d x τ ρ A M K e g ξ qs)
    (hS : S ∈ Ioo τ (contact p 0 m x).T) :
    ∀ᶠ i in atTop, Slab h a (e i) (reference m x e i) (qs i) (ξ i) (τ/e i) (S/e i) := by
  filter_upwards [P.path,P.pre (Ioo_subset_Ico_self hS)] with i hi ht
  exact hi.slab.cut ⟨ht.1,ht.2.trans hi.cut.2⟩

lemma source_bound (P : Travel d x τ ρ A M K e g ξ qs)
    (hS : S ∈ Ioo τ (contact p 0 m x).T)
    (hc : ContinuousOn (coefficient ip (contact p 0 m x)) (Icc τ S)) (hL : 0 < L)
    (hD : ∀ t ∈ Icc τ S, ‖coefficient ip (contact p 0 m x) t‖ ≤ L) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop,
      ContinuousOn (sourceDefect ip m x e g ξ qs i) (Icc τ S) ∧
      ∀ t ∈ Icc τ S, ‖sourceDefect ip m x e g ξ qs i t‖ ≤ C := by
  obtain ⟨D,hD',hb⟩ := regular_history P hS
  obtain ⟨R,hR,hr⟩ := field_pair h P.level 0
  refine ⟨R*D+L*D,by positivity,?_⟩
  filter_upwards [subarc P hS,P.fine.pos,hb] with i hi hg hp
  obtain ⟨hu,hf⟩ := slab_scale hi (g i)⁻¹
  refine ⟨hf.sub (hc.clm_apply hu.2.1),fun t ht => ?_⟩
  have ht' := stretch hi.eps ht
  obtain ⟨h₁,h₂⟩ := hp.2 _ ht'
  have hb := hr (hi.first _ ht') (hi.second _ ht') ⟨sob_zero.mpr h₁,sob_zero.mpr h₂⟩
  have hj := sob_zero.mp hb.slow
  rw [← mul_assoc] at hj
  exact (norm_sub_le _ _).trans (add_le_add (normalize hg hj)
    (((coefficient ip (contact p 0 m x) t).le_opNorm _).trans
      (mul_le_mul (hD _ ht) (normalize hg h₂) (norm_nonneg _) hL.le)))

lemma arc_integral {Y : ℕ → ℝ → X} (ht : τ < S) (hL : 0 < L)
    (hb : ∀ᶠ i in atTop, ContinuousOn (Y i) (Icc τ S) ∧ ∀ t ∈ Icc τ S, ‖Y i t‖ ≤ C)
    (hl : ∀ t ∈ Ioc τ S, Tendsto (fun i => Y i t) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ t in τ..S, Real.exp (L*(S-t))*‖Y i t‖) atTop (𝓝 0) := by
  simp only [intervalIntegral.integral_of_le ht.le]
  rw [show (0:ℝ) = ∫ _ in Ioc τ S, (0:ℝ) by rw [integral_zero]]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (L*(S-τ))*C)
    ?_ ?_ (integrableOn_const measure_Ioc_lt_top.ne) ?_
  · filter_upwards [hb] with i hi
    have hc : ContinuousOn (fun t => Real.exp (L*(S-t))*‖Y i t‖) (Icc τ S) :=
      ContinuousOn.mul (by fun_prop) hi.1.norm
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [hb] with i hi
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t h₁ => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub_left h₁.1.le _) hL.le)) (hi.2 _ (Ioc_subset_Icc_self h₁))
      (norm_nonneg _) (Real.exp_pos _).le
  refine (ae_restrict_mem measurableSet_Ioc).mono fun t h₁ => ?_
  simpa using (hl t h₁).norm.const_mul (Real.exp (L*(S-t)))

end FoldExit.RegularArc
