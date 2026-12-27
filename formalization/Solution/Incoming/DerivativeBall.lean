module

public import Solution.Incoming.LinearLip
public import Solution.Incoming.PoleOperators

@[expose] public section

/-! # Uniform derivative bounds obtained before projection -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

abbrev JointDomain := ℝ × X × X

structure DerivativeBall (f : JointDomain → X) (R M : ℝ) : Prop where
  diff : ∀ x, ‖x‖ < R → DifferentiableAt ℝ f x
  bound : ∀ x, ‖x‖ < R → ‖fderiv ℝ f x‖ ≤ M
  lip : ∀ x y, ‖x‖ < R → ‖y‖ < R → ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ M*‖x-y‖

variable {f : JointDomain → X} {R M : ℝ}

lemma derivative_ball (hf : ContDiffAt ℝ ∞ f 0) :
    ∃ R > (0:ℝ), ∃ M > (0:ℝ), DerivativeBall f R M := by
  have hdf := hf.fderiv_right (by simp : (1:WithTop ℕ∞)+1 ≤ ∞)
  obtain ⟨K,U,hU,hK⟩ := hdf.exists_lipschitzOnWith
  have hu : ∀ᶠ x in 𝓝 (0:JointDomain), x ∈ U := hU
  have hd : ∀ᶠ x in 𝓝 (0:JointDomain), DifferentiableAt ℝ f x :=
    ((hf.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono fun _ h =>
      h.differentiableAt one_ne_zero
  let L := ‖fderiv ℝ f 0‖+1
  have hL : 0 < L := by dsimp only [L]; positivity
  have hbd := hdf.continuousAt.norm.eventually (gt_mem_nhds
    (show ‖fderiv ℝ f 0‖ < L from lt_add_one _))
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp (hu.and (hd.and hbd))
  have h : ∀ x, ‖x‖ < r → x ∈ U ∧ DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ < L :=
    fun x hx => hh (by rwa [dist_zero_right])
  refine ⟨r,hr,max L K,hL.trans_le (le_max_left _ _),
    fun x hx => (h _ hx).2.1,fun x hx => (h _ hx).2.2.le.trans (le_max_left _ _),?_⟩
  intro x y hx hy
  have hxy := hK.dist_le_mul _ (h x hx).1 _ (h y hy).1
  rw [dist_eq_norm,dist_eq_norm] at hxy
  exact hxy.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

lemma DerivativeBall.restrict (h : DerivativeBall f R M) {r : ℝ} (hr : r ≤ R) :
    DerivativeBall f r M :=
  ⟨fun x hx => h.diff x (hx.trans_le hr),fun x hx => h.bound x (hx.trans_le hr),
    fun x y hx hy => h.lip x y (hx.trans_le hr) (hy.trans_le hr)⟩

lemma DerivativeBall.project (h : DerivativeBall f R M) (n : ℕ) :
    DerivativeBall (fun x => proj n (f x)) R M := by
  have hd : ∀ x, ‖x‖ < R → HasFDerivAt (fun y => proj n (f y))
      ((projCLM n).comp (fderiv ℝ f x)) x := by
    intro x hx
    simp only [← projCLM_eq_proj]
    exact (projCLM n).hasFDerivAt.comp x (h.diff x hx).hasFDerivAt
  have hnorm : ∀ A : JointDomain →L[ℝ] X, ‖(projCLM n).comp A‖ ≤ ‖A‖ :=
    fun A => ((projCLM n).opNorm_comp_le A).trans (mul_le_of_le_one_left
      (norm_nonneg _) (norm_projCLM_le n))
  refine ⟨fun x hx => (hd x hx).differentiableAt,?_,?_⟩
  · intro x hx
    rw [(hd x hx).fderiv]
    exact (hnorm _).trans (h.bound x hx)
  intro x y hx hy
  rw [(hd x hx).fderiv,(hd y hy).fderiv,← ContinuousLinearMap.comp_sub]
  exact (hnorm _).trans (h.lip x y hx hy)

lemma DerivativeBall.taylor (h : DerivativeBall f R M) (hM : 0 ≤ M)
    {x y : JointDomain} (hx : ‖x‖ < R) (hy : ‖y‖ < R) :
    ‖f y - f x - fderiv ℝ f x (y-x)‖ ≤ M * ‖y-x‖^2 := by
  have hh : ∀ t ∈ Icc (0:ℝ) 1, ‖x + t • (y-x)‖ < R := by
    intro t ht
    rw [← mem_ball_zero_iff]
    have hs := (convex_ball (0:JointDomain) R) (mem_ball_zero_iff.mpr hx)
      (mem_ball_zero_iff.mpr hy) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    rw [show x + t • (y-x) = (1-t) • x + t • y by module]
    exact hs
  refine norm_taylor_rem_of_fderiv_lip (Df := fderiv ℝ f) hM
    (fun t ht => (h.diff _ (hh t ht)).hasFDerivAt) ?_
  intro t ht
  have h₁ := h.lip _ _ (hh t ht) hx
  rwa [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at h₁

end FoldExit.Incoming
