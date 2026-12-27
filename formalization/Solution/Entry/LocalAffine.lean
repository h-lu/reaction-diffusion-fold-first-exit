module

public import Solution.Entry.Partial

public section

/-! # Deriving an affine germ from the failed derivative tests -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Entry
open FoldExit.Spectral FoldExit.Geometry

variable {p : Model} {B : Box} {g f : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {i j n : ℕ}
    {a b c r δ t : ℝ}

lemma vertical_constant {k : ℝ → ℝ}
    (hd : ∀ᶠ t in 𝓝 a, DifferentiableAt ℝ k t ∧ deriv k t = 0) :
    ∀ᶠ t in 𝓝 a, k t = k a := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hd
  filter_upwards [Metric.ball_mem_nhds a hr] with t ht
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a r).isPreconnected
    (fun _ hu => (h hu).1.differentiableWithinAt) (fun _ hu => (h hu).2)
    ht (Metric.mem_ball_self hr)

lemma vertical_affine {k : ℝ → ℝ}
    (hd : ∀ᶠ t in 𝓝 a, ContDiffAt ℝ ∞ k t ∧ deriv (deriv k) t = 0) :
    ∃ b c, ∀ᶠ t in 𝓝 a, k t = b+c*t := by
  have h : ∀ᶠ t in 𝓝 a, deriv k t = deriv k a := by
    apply vertical_constant
    filter_upwards [hd] with t ht
    have ht' : ContDiffAt ℝ 1 (deriv k) t := ht.1.derivWithin (by simp)
    exact ⟨ht'.differentiableAt (by simp),ht.2⟩
  have he : ∀ᶠ t in 𝓝 a, k t-deriv k a*t = k a-deriv k a*a := by
    apply vertical_constant (k:=fun t => k t-deriv k a*t)
    filter_upwards [hd,h] with t ht he
    have hf := ((ht.1.differentiableAt (by simp)).hasDerivAt.sub
      ((hasDerivAt_id' t).const_mul (deriv k a)))
    exact ⟨hf.differentiableAt, hf.deriv.trans (by rw [he,mul_one,sub_self])⟩
  exact ⟨_,_,he.mono fun _ hu => sub_eq_iff_eq_add.mp hu⟩

lemma horizontal_constant
    (hd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y ∧ du g y = 0) :
    ∀ᶠ y in 𝓝 x, g y = g (x.1,y.2) := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hd
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hy
  have hg : ∀ u ∈ Metric.ball x.1 r, ContDiffAt ℝ ∞ g (u,y.2) ∧ du g (u,y.2) = 0 := by
    intro u hu
    exact h (by rw [Metric.mem_ball,Prod.dist_eq]; exact max_lt hu hy.2)
  refine Metric.isOpen_ball.is_const_of_deriv_eq_zero (f:=fun u => g (u,y.2))
    (convex_ball x.1 r).isPreconnected ?_ (fun _ hu => (hg _ hu).2)
    hy.1 (Metric.mem_ball_self hr)
  intro u hu
  exact (((hg u hu).1.comp u (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
    (by simp)).differentiableWithinAt

theorem affine_germ (hd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y)
    (hu : ∀ᶠ y in 𝓝 x, du g y = 0) (hv : ∀ᶠ y in 𝓝 x, dv (dv g) y = 0) :
    ∃ a b, ∀ᶠ y in 𝓝 x, g y = a+b*y.2 := by
  have ht : Tendsto (fun t : ℝ => (x.1,t)) (𝓝 x.2) (𝓝 x) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hh : ∀ᶠ t in 𝓝 x.2, ContDiffAt ℝ ∞ (fun s => g (x.1,s)) t ∧
      deriv (deriv (fun s => g (x.1,s))) t = 0 := by
    filter_upwards [ht.eventually hd,ht.eventually hv] with t h₁ h₂
    exact ⟨h₁.comp t (contDiffAt_const.prodMk contDiffAt_id),h₂⟩
  obtain ⟨a,b,he⟩ := vertical_affine hh
  refine ⟨a,b,?_⟩
  filter_upwards [horizontal_constant (hd.and hu),continuous_snd.continuousAt.eventually he]
    with y hy hy'
  exact hy.trans hy'

end FoldExit.Entry
