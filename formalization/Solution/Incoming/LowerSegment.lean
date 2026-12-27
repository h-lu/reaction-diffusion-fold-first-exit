module

public import Solution.Incoming.CorrectorLipschitz

@[expose] public section

/-! # Interpolation at fixed projection rank along a slow-field segment -/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {n : ℕ}
    {B : Box} {v w : X} {k r δ : ℝ}

def along (w v : X) (t : ℝ) := w + t • (v-w)

lemma along_zero (w v : X) : along w v 0 = w := by simp [along]

lemma along_one (w v : X) : along w v 1 = v := by simp [along]

lemma along_sub (w v : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖along w v t-w‖ ≤ ‖v-w‖ := by
  rw [along,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

structure SegmentRadius (D : LagBall ip) (δ : ℝ) : Prop where
  pos : 0 < δ
  height : (1+2*ip.rp.fc.fb.C_z) * δ ≤ 1/8
  mean : Real.sqrt ((12/5 : ℝ) * (1 + 2*ip.rp.fc.fb.C_z)) * Real.sqrt δ ≤ D.R/2

lemma segment_radius (D : LagBall ip) : ∃ δ, SegmentRadius D δ := by
  obtain ⟨d,hd,h₁⟩ := small_radius (f := fun x => (1+2*ip.rp.fc.fb.C_z)*x)
    (a := 1/8) (by fun_prop) (by norm_num)
  obtain ⟨q,hq,h₂⟩ := small_radius (f := fun x =>
    Real.sqrt ((12/5 : ℝ) * (1 + 2*ip.rp.fc.fb.C_z)) * Real.sqrt x)
    (a := D.R/2) (by fun_prop) (by simpa using half_pos D.hR)
  have hp := lt_min hd hq
  exact ⟨min d q,hp,(h₁ _ ⟨hp.le,min_le_left _ _⟩).le,(h₂ _ ⟨hp.le,min_le_right _ _⟩).le⟩

lemma SegmentRadius.segment (H : SegmentRadius D δ) (hk : 1 ≤ k)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hkr : (k⁻¹)^2 ≤ r/8)
    (hp : proj n v = v) (hv : ‖v‖ < D.R) (hw : ‖w‖ < D.R)
    (hon : onLower p n (buildChart ip.rp.fc n) w)
    (hh : r/4 ≤ (buildChart ip.rp.fc n).height w)
    (ha : |(buildChart ip.rp.fc n).low w| < D.R/2) (hd : ‖v-w‖ ≤ δ*r) :
    ∀ t ∈ Icc (0:ℝ) 1, RootRegion ip n k (along w v t) := by
  intro t ht
  have h₁ : proj n (along w v t) = along w v t := by
    rw [along,← projCLM_eq_proj,map_add,map_smul,map_sub,projCLM_eq_proj,projCLM_eq_proj,hp,hon.1.1]
  have h₂ : ‖along w v t‖ < D.R := by
    rw [← mem_ball_zero_iff,show along w v t = (1-t) • w + t • v by unfold along; module]
    exact (convex_ball (0:X) D.R) (mem_ball_zero_iff.mpr hw)
      (mem_ball_zero_iff.mpr hv) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  obtain ⟨hl,hH,hL⟩ := perturbed_lower ip n hr hr₁ h₁ (h₂.trans_le D.hinc)
    H.height H.mean ((along_sub w v ht).trans hd) hon hh ha
  exact ⟨⟨hl,h₂.trans_le D.hinc,D.graph n hL h₂⟩,hk,hkr.trans hH⟩

lemma lower_taylor (A : OperatorWindow ip)
    (hc : chartOK p n (buildChart ip.rp.fc n) B)
    (hseg : ∀ t ∈ Icc (0:ℝ) 1, RootRegion ip n k (along w v t)) :
    let g := buildChart ip.rp.fc n
    ‖g.lower v - g.lower w - fderiv ℝ g.lower w (v-w)‖ ≤
      A.duLip * k^3 * ‖v-w‖^2 := by
  intro g
  have h₀ := hseg 0 (left_mem_Icc.mpr zero_le_one)
  have h₁ := hseg 1 (right_mem_Icc.mpr zero_le_one)
  rw [along_zero] at h₀
  rw [along_one] at h₁
  have hp := projected_sub h₁.lower.1.1 h₀.lower.1.1
  let U := fun z => fderiv ℝ g.lower z (v-w)
  let f := fun t => g.lower (along w v t) - t • U w
  let f' := fun t => U (along w v t) - U w
  have hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (f' t) t := by
    intro t ht
    have ha : HasDerivAt (along w v) (v-w) t := by
      unfold along
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (v-w)).const_add w)
    have hb := ((hseg t ht).lower_diff hc (hseg t ht).positive).hasFDerivAt
    have hy := hb.comp_hasDerivAt (l := g.lower) t ha
    have hz : HasDerivAt (fun t : ℝ => t • U w) (U w) t := by
      simpa using (hasDerivAt_id' t).smul_const (U w)
    exact hy.sub hz
  have hL := A.duLip_nonneg
  have hk := h₀.pos
  have hbd : ∀ t ∈ Ioc (0:ℝ) 1, ‖f' t‖ ≤ A.duLip * k^3 * ‖v-w‖^2 := by
    intro t ht
    have hs := Ioc_subset_Icc_self ht
    have h := hseg t hs
    unfold f' U
    rw [← duNeg1_invQ_eq_fderiv_lower _ n h.lower h.positive hp,
      ← duNeg1_invQ_eq_fderiv_lower _ n h₀.lower h₀.positive hp,
      ← sub_apply]
    have hs' := (h.du_lip h₀ A).trans
      (mul_le_mul_of_nonneg_left (along_sub w v hs) (by positivity))
    rw [sq,← mul_assoc]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hs' (norm_invQCLM_le _ _) (norm_nonneg _) (by positivity))
  have h := norm_sub_le_of_left_deriv (f := f) (f' := f') zero_le_one (by positivity :
    0 ≤ A.duLip * k^3 * ‖v-w‖^2) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ioc_subset_Icc_self ht)).hasDerivWithinAt) hbd
  simp only [f,along_zero,along_one,one_smul,zero_smul,sub_zero,mul_one] at h
  rwa [sub_right_comm] at h

end FoldExit.Incoming
