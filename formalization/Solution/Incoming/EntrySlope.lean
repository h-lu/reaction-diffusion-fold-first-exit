module

public import Solution.Incoming.Entrance

@[expose] public section

/-! # Damping near the homogeneous entrance

The derivative of the projected mean agrees with the scalar derivative
on constant profiles. Strict differentiability at that one point controls
all nearby pairs with a common slow field.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {a b : ℝ}

lemma center_slope (rp : ReducedParams p) (hb : b ∈ Ioo 0 rp.b_max) :
    regular p (center p b,b,0) ∧ fderiv ℝ p.f (center p b,b,0) (1,0,0) < 0 := by
  let g := buildChart rp.fc 0
  let a := center p b
  have hc := chartOK_buildChart rp.fc 0 (B := ⟨0,0,0,0⟩)
    (by simp [rp.fc.hA_pos]) rp.fc.hV_pos
  obtain ⟨hon,hlow,_⟩ := homogeneous_lower rp 0 hb
  have hq : Q (flat b) = 0 := by rw [Q,avg_flat,sub_self]
  have hh : 0 < g.height (flat b) := by
    rw [Chart.height,hq,avg_flat,show g.fold 0 = 0 from hc.2.2.2.1,
      show g.hgt 0 0 = 0 from hc.2.2.2.2.1,sub_zero]
    exact hb.1
  have ha : |a| < g.A := by rw [show a = g.low (flat b) from hlow.symm]; exact hon.2.1
  have flat_eq : ∀ x : ℝ, |x| < g.A → safe p 0 (flat x) (flat b) ∧
      speed p 0 g x (flat b) = p.f (x,b,0) := by
    intro x hx
    have hi := (hc.2.2.2.2.2.2 _ hon.1 x hx).1
    have he : g.U x (flat b) = flat x := hi.2.2.1 hq
    have hs : safe p 0 (flat x) (flat b) := he ▸ hi.2.2.2.1
    refine ⟨hs,?_⟩
    rw [speed,he,avg_F_flat_eq rp.fc.fb.hL _ _ _ hs]
  have hr := (flat_eq a ha).1.1 0 (by constructor <;> linarith only [rp.fc.fb.hL])
  rw [Spectral.value_flat,Spectral.value_flat] at hr
  refine ⟨hr,?_⟩
  have hd := ((contDiffAt_f_reaction hr.1).differentiableAt (by simp)).hasFDerivAt
  have hda : HasDerivAt (fun x => p.f (x,b,0)) (fderiv ℝ p.f (a,b,0) (1,0,0)) a :=
    hd.comp_hasDerivAt (l := p.f) a ((hasDerivAt_id a).prodMk (hasDerivAt_const a (b,0)))
  have heq : (fun x => speed p 0 g x (flat b)) =ᶠ[𝓝 a] (fun x => p.f (x,b,0)) := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ha)] with x hx
    exact (flat_eq x hx).2
  have hs : deriv (fun x => speed p 0 g x (flat b)) a < 0 := by
    rw [show a = g.low (flat b) from hlow.symm]
    exact (hon.2.2.2.2.2.2 hh).2.2
  rw [heq.deriv_eq,hda.deriv] at hs
  exact hs

structure ScalarDamping (p : Model) (a b δ γ L : ℝ) : Prop where
  radius : 0 < δ
  decay : 0 < γ
  bound : 0 ≤ L
  shift : ∀ x z y : ℝ, |x-a| < δ → |z-a| < δ → |y-b| < δ →
    |p.f (x,y,0) - p.f (z,y,0) - (-γ)*(x-z)| ≤ γ/2 * |x-z|
  fast : ∀ x y w : ℝ, |x-a| < δ → |y-b| < δ → |w-b| < δ →
    |p.f (x,y,0) - p.f (x,w,0)| ≤ L * |y-w|
  slow : ∀ x z y w : ℝ, |x-a| < δ → |z-a| < δ → |y-b| < δ → |w-b| < δ →
    |p.g (x,y,0) - p.g (z,w,0)| ≤ L * max |x-z| |y-w|

private lemma scalar_pair_dist (x z y w : ℝ) :
    dist (x,y,(0:ℝ)) (z,w,0) = max |x-z| |y-w| := by
  rw [Prod.dist_eq,Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Real.dist_eq,Real.dist_eq]

theorem scalar_damping (rp : ReducedParams p) (hb : b ∈ Ioo 0 rp.b_max) :
    ∃ δ γ L, ScalarDamping p (center p b) b δ γ L := by
  let a := center p b
  let y₀ := (a,b,(0:ℝ))
  let γ := -fderiv ℝ p.f y₀ (1,0,0)
  obtain ⟨hr,hγ'⟩ := center_slope rp hb
  have hγ : 0 < γ := neg_pos.mpr hγ'
  have hf : ContDiffAt ℝ 1 p.f y₀ := (contDiffAt_f_reaction hr.1).of_le (by simp)
  have hg : ContDiffAt ℝ 1 p.g y₀ := hr.2.of_le (by simp)
  obtain ⟨K,s,hs,hK⟩ := hf.exists_lipschitzOnWith
  obtain ⟨H,t,ht,hH⟩ := hg.exists_lipschitzOnWith
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hs ht)
  obtain ⟨r,hr',herr⟩ := Metric.eventually_nhds_iff.mp
    ((hf.hasStrictFDerivAt_fderiv one_ne_zero).isLittleO.bound (half_pos hγ))
  let δ := min d r
  have hpoint : ∀ x y : ℝ, |x-a| < δ → |y-b| < δ →
      (x,y,(0:ℝ)) ∈ s ∩ t ∧ dist (x,y,(0:ℝ)) y₀ < r := by
    intro x y hx hy
    have hlt : dist (x,y,(0:ℝ)) y₀ < δ := by rw [scalar_pair_dist]; exact max_lt hx hy
    exact ⟨hball (Metric.mem_ball.mpr (hlt.trans_le (min_le_left _ _))),hlt.trans_le (min_le_right _ _)⟩
  refine ⟨δ,γ,max (K:ℝ) (H:ℝ),lt_min hd hr',hγ,K.coe_nonneg.trans (le_max_left _ _),?_,?_,?_⟩
  · intro x z y hx hz hy
    have hdist : dist ((x,y,(0:ℝ)),(z,y,(0:ℝ))) (y₀,y₀) < r := by
      rw [Prod.dist_eq]
      exact max_lt (hpoint _ _ hx hy).2 (hpoint _ _ hz hy).2
    have h := herr hdist
    have he : (x,y,(0:ℝ)) - (z,y,0) = (x-z) • ((1:ℝ), (0:ℝ), (0:ℝ)) := by
      ext <;> simp
    have hn : ‖(x,y,(0:ℝ)) - (z,y,0)‖ = |x-z| := by
      rw [← dist_eq_norm,scalar_pair_dist,sub_self,abs_zero,max_eq_left (abs_nonneg _)]
    change ‖p.f (x,y,0) - p.f (z,y,0) - fderiv ℝ p.f y₀ ((x,y,0)-(z,y,0))‖ ≤
      γ/2 * ‖(x,y,(0:ℝ))-(z,y,0)‖ at h
    rw [hn,he,map_smul,smul_eq_mul,mul_comm (x-z),Real.norm_eq_abs] at h
    simpa only [γ,neg_neg] using h
  · intro x y w hx hy hw
    have h := hK.dist_le_mul _ (hpoint x y hx hy).1.1 _ (hpoint x w hx hw).1.1
    rw [Real.dist_eq,scalar_pair_dist,sub_self,abs_zero,max_eq_right (abs_nonneg _)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · intro x z y w hx hz hy hw
    have h := hH.dist_le_mul _ (hpoint x y hx hy).1.2 _ (hpoint z w hz hw).1.2
    rw [Real.dist_eq,scalar_pair_dist] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      ((abs_nonneg _).trans (le_max_left _ _)))

end FoldExit.Incoming
