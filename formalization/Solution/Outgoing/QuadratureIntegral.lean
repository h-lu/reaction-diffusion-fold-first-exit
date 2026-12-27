module

public import Solution.Outgoing.QuadratureBounds

public section

/-! # Local integrability through the double zero of the speed -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Outgoing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming

variable {a b c k d z m C H : ℝ} {f : ℝ → ℝ} {S : ℝ → X}

lemma bounded_integral {E : Type*} [NormedAddCommGroup E] {F : ℝ → E}
    (hd : 0 ≤ d) (hc : ContinuousOn F (Ioc 0 d)) (hb : ∀ z ∈ Ioc 0 d, ‖F z‖ ≤ C) :
    IntervalIntegrable F volume 0 d := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd]
  exact (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono'
    (hc.aestronglyMeasurable measurableSet_Ioc) (ae_restrict_of_forall_mem measurableSet_Ioc hb)

lemma integrals_at_fold (hab : a < b) (hk : 0 < k)
    (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ 4 f x)
    (hs : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 S x)
    (h₀ : f a = 0) (h₁ : deriv f a = 0) (h₂ : iteratedDeriv 2 f a / 2 = k)
    (h₃ : iteratedDeriv 3 f a / 6 = c) (hp : ∀ x ∈ Ioc a b, 0 < f x) :
    IntervalIntegrable (fun z => 1/f (a+z)-1/(k*z^2)+c/(k^2*z)) volume 0 (b-a) ∧
    IntervalIntegrable (fun z => (f (a+z))⁻¹ • (S (a+z)-S a) - (k*z)⁻¹ • deriv S a)
      volume 0 (b-a) := by
  have hd := sub_pos.mpr hab
  have hmem : MapsTo (fun z => a+z) (Icc 0 (b-a)) (Icc a b) :=
    fun z hz => ⟨le_add_of_nonneg_right hz.1,by linarith only [hz.2]⟩
  have hp' : ∀ z ∈ Ioc (0:ℝ) (b-a), 0 < f (a+z) :=
    fun z hz => hp _ ⟨lt_add_of_pos_right _ hz.1,(hmem (Ioc_subset_Icc_self hz)).2⟩
  have hf' : ContinuousOn (fun z => f (a+z)) (Icc 0 (b-a)) :=
    ContinuousOn.comp (f := fun z => a+z) (g := f)
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (continuousOn_const.add continuousOn_id) hmem
  have hs' : ContinuousOn (fun z => S (a+z)) (Icc 0 (b-a)) :=
    ContinuousOn.comp (f := fun z => a+z) (g := S)
      (fun x hx => (hs x hx).continuousAt.continuousWithinAt)
      (continuousOn_const.add continuousOn_id) hmem
  obtain ⟨C,hC,hf₄⟩ := scalar_taylor hab hf h₀ h₁ h₂ h₃
  obtain ⟨H,_,hs₂⟩ := field_taylor hab hs
  have hf₃ := fun z hz => quadratic_error hC hz (hf₄ z hz)
  obtain ⟨m,hm,hg⟩ := quadratic_lower hd hk (by positivity : 0 ≤ |c|+C*(b-a)) hf' hp' hf₃
  have hf'' := hf'.mono Ioc_subset_Icc_self
  have hn := fun z hz => (hp' z hz).ne'
  constructor
  · refine bounded_integral (C := (k*C+|c| *(|c|+C*(b-a)))/(m*k^2)) hd.le ?_ ?_
    · exact ((continuousOn_const.div hf'' hn).sub
        (continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
          (fun z hz => (mul_pos hk (sq_pos_of_pos hz.1)).ne'))).add
        (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          (fun z hz => (mul_pos (sq_pos_of_pos hk) hz.1).ne'))
    intro z hz
    rw [Real.norm_eq_abs]
    exact time_bound hz.1 hk hm (hg _ hz) (hf₃ _ (Ioc_subset_Icc_self hz))
      (hf₄ _ (Ioc_subset_Icc_self hz))
  refine bounded_integral (C := (k*H+(|c|+C*(b-a))*‖deriv S a‖)/(m*k)) hd.le ?_ ?_
  · exact ((hf''.inv₀ hn).smul ((hs'.mono Ioc_subset_Icc_self).sub continuousOn_const)).sub
      (((continuousOn_const.mul continuousOn_id).inv₀
        (fun z (hz : z ∈ Ioc (0:ℝ) (b-a)) => (mul_pos hk hz.1).ne')).smul continuousOn_const)
  intro z hz
  exact field_bound hz.1 hk hm (hg _ hz) (hf₃ _ (Ioc_subset_Icc_self hz))
    (hs₂ _ (Ioc_subset_Icc_self hz))

end FoldExit.Outgoing
