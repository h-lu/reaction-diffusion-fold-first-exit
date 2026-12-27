module

public import Solution.Entry.Successful

public section

/-! # Dependence of the zero-parameter multipliers on the fast field alone -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Entry
open FoldExit.Spectral FoldExit.Geometry

variable {p : Model} {B : Box} {g f : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {i j n : ℕ}
    {a b c r δ t : ℝ}

lemma fixed_slow (hd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y ∧ dv g y = 0) :
    ∀ᶠ y in 𝓝 x, g y = g (y.1,x.2) := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hd
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hy
  have hg : ∀ v ∈ Metric.ball x.2 r, ContDiffAt ℝ ∞ g (y.1,v) ∧ dv g (y.1,v) = 0 := by
    intro v hv
    exact h (by rw [Metric.mem_ball,Prod.dist_eq]; exact max_lt hy.1 hv)
  refine Metric.isOpen_ball.is_const_of_deriv_eq_zero (f:=fun v => g (y.1,v))
    (convex_ball x.2 r).isPreconnected ?_ (fun _ hv => (hg _ hv).2)
    hy.2 (Metric.mem_ball_self hr)
  intro v hv
  exact (((hg v hv).1.comp v (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
    (by simp)).differentiableWithinAt

lemma fixed_dv (hd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) (h : ∀ᶠ y in 𝓝 x, dv (dv g) y = 0) :
    ∀ᶠ y in 𝓝 x, dv g y = dv g (y.1,x.2) :=
  fixed_slow ((hd.mono fun _ hy => dv_smooth hy).and h)

lemma constant_dv (hd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) (hv : ∀ᶠ y in 𝓝 x, dv (dv g) y = 0)
    (hu : ∀ᶠ y in 𝓝 x, du (dv g) y = 0) :
    ∀ᶠ y in 𝓝 x, dv g y = dv g x := by
  have he := horizontal_constant ((hd.mono fun _ hy => dv_smooth hy).and hu)
  have ht : Tendsto (fun y : ℝ × ℝ => (y.1,x.2)) (𝓝 x) (𝓝 x) :=
    continuous_fst.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds
  filter_upwards [fixed_dv hd hv,ht.eventually he] with y h₁ h₂
  exact h₁.trans h₂

lemma fixed_du (hd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y)
    (hv : ∀ᶠ y in 𝓝 x, dv g y = c) :
    ∀ᶠ y in 𝓝 x, du g y = du g (y.1,x.2) := by
  let k := fun y : ℝ × ℝ => g y-c*y.2
  have hk : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ k y ∧ dv k y = 0 := by
    filter_upwards [hd,hv] with y hy he
    refine ⟨hy.sub (contDiffAt_const.mul contDiffAt_snd),?_⟩
    have ht : DifferentiableAt ℝ (fun s => g (y.1,s)) y.2 :=
      (hy.comp y.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hm := ht.hasDerivAt.sub ((hasDerivAt_id' y.2).const_mul c)
    exact hm.deriv.trans (sub_eq_zero.mpr (he.trans (mul_one c).symm))
  have he : k =ᶠ[𝓝 x] (fun y => k (y.1,x.2)) := fixed_slow hk
  filter_upwards [du_congr he] with y hy
  simpa only [k,du,deriv_sub_const] using hy

end FoldExit.Entry
