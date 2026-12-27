module

public import Solution.ArcTest.LocalZero

public section

/-! # Affine dependence of the slow coupling on the slow value -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.ArcTest

set_option autoImplicit false

variable {f g u v y z A V H D M P F G : ℝ → ℝ}
  {s t x a b c d k l r ε δ α β σ η : ℝ}

open FoldExit.Entry
variable {g₀ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}

lemma affine_form (hd : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ ∞ g₀ y)
    (hv : ∀ᶠ y in 𝓝 q, dv (dv g₀) y = 0) :
    ∃ U C : ℝ → ℝ, ContinuousAt C q.1 ∧
      ∀ᶠ y in 𝓝 q, du g₀ y = U y.1 + C y.1 * y.2 := by
  let L := fun t => dv g₀ (t,q.2)
  let R := fun y : ℝ × ℝ => g₀ y - L y.1 * y.2
  have ht : Tendsto (fun y : ℝ × ℝ => (y.1,q.2)) (𝓝 q) (𝓝 q) :=
    continuous_fst.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds
  have hl : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ ∞ L y.1 := by
    filter_upwards [ht.eventually hd] with y hy
    exact (dv_smooth hy).comp (f:=fun t => (t,q.2)) y.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hr : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ ∞ R y ∧ dv R y = 0 := by
    filter_upwards [hd,hl,fixed_dv hd hv] with y hy hh he
    refine ⟨hy.sub ((hh.comp y contDiffAt_fst).mul contDiffAt_snd),?_⟩
    have hg : DifferentiableAt ℝ (fun t => g₀ (y.1,t)) y.2 :=
      (hy.comp _ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    exact (hg.hasDerivAt.sub ((hasDerivAt_id' y.2).const_mul (L y.1))).deriv.trans
      (sub_eq_zero.mpr (he.trans (mul_one _).symm))
  have he : R =ᶠ[𝓝 q] (fun y => R (y.1,q.2)) := fixed_slow hr
  refine ⟨fun u => du R (u,q.2),deriv L,
    (hl.self_of_nhds.derivWithin (m:=1) (by simp)).continuousAt,?_⟩
  filter_upwards [hd,hl,du_congr he] with y hy hh eq
  have hu : DifferentiableAt ℝ (fun t => g₀ (t,y.2)) y.1 :=
    (hy.comp _ (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hd' : du R y = du g₀ y - deriv L y.1 * y.2 :=
    (hu.hasDerivAt.sub ((hh.differentiableAt (by simp)).hasDerivAt.mul_const y.2)).deriv
  exact sub_eq_iff_eq_add.mp (hd'.symm.trans eq)

lemma two_curves (hd : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ ∞ g₀ y)
    (hv : ∀ᶠ y in 𝓝 q, dv (dv g₀) y = 0)
    (hf : Tendsto f (𝓝 0) (𝓝 q.2)) (hg : Tendsto g (𝓝 0) (𝓝 q.2))
    (hn : ∀ᶠ s in 𝓝[≠] (0:ℝ), f s ≠ g s)
    (h₁ : ∀ᶠ s in 𝓝 (0:ℝ), du g₀ (q.1+s,f s) = 0)
    (h₂ : ∀ᶠ s in 𝓝 (0:ℝ), du g₀ (q.1+s,g s) = 0) :
    ∀ᶠ x in 𝓝 q, du g₀ x = 0 := by
  obtain ⟨U,C,hc,he⟩ := affine_form hd hv
  have ht : Tendsto (fun s : ℝ => q.1+s) (𝓝 0) (𝓝 q.1) := by
    simpa only [add_zero] using (show Continuous (fun s : ℝ => q.1+s) by fun_prop).tendsto 0
  have hp : ∀ᶠ s in 𝓝 (0:ℝ), U (q.1+s) + C (q.1+s) * f s = 0 ∧
      U (q.1+s) + C (q.1+s) * g s = 0 := by
    filter_upwards [h₁,h₂,(ht.prodMk_nhds hf).eventually he,
      (ht.prodMk_nhds hg).eventually he] with s hs hs' hu hv
    exact ⟨hu.symm.trans hs,hv.symm.trans hs'⟩
  have hz : ∀ᶠ s in 𝓝[≠] (0:ℝ), C (q.1+s) = 0 := by
    filter_upwards [hp.filter_mono nhdsWithin_le_nhds,hn] with s hs hn'
    exact (mul_eq_zero.mp (show C (q.1+s)*(f s-g s) = 0 by
      linear_combination hs.1-hs.2)).resolve_right (sub_ne_zero.mpr hn')
  have h₀ : C q.1 = 0 := tendsto_nhds_unique
    ((hc.tendsto.comp ht).mono_left nhdsWithin_le_nhds) (tendsto_nhds_of_eventually_eq hz)
  have hd' := (continuous_fst.tendsto q).sub_const q.1
  rw [sub_self] at hd'
  filter_upwards [he,hd'.eventually hp,hd'.eventually (eventually_nhdsWithin_iff.mp hz)]
    with x hx hx' hz'
  have hcx : C x.1 = 0 := by
    by_cases hh : x.1 = q.1
    · rw [hh,h₀]
    simpa only [add_sub_cancel] using hz' (sub_ne_zero.mpr hh)
  rw [hx,hcx,zero_mul,add_zero]
  simpa only [add_sub_cancel,hcx,zero_mul,add_zero] using hx'.1

end FoldExit.ArcTest
