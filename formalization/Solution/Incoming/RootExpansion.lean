module

public import Solution.Incoming.StarModulus

@[expose] public section

/-! # Attracting root at reduced contact -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {n : ℕ}
    {v w : X} {b c σ M θ s t d : ℝ} {z : Contact} {J : LagRates}

lemma left_estimate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hst : s ≤ t) (hM : 0 ≤ M) (hc : ContinuousOn f (Icc s t))
    (hd : ∀ r ∈ Ioo s t, ∃ y, HasDerivWithinAt f y (Iic r) r ∧ ‖y‖ ≤ M) :
    ‖f t-f s‖ ≤ M * (t-s) := by
  rcases hst.eq_or_lt with he|h
  · simp [he]
  have ht : Tendsto f (𝓝[<] t) (𝓝 (f t)) :=
    (hc t (right_mem_Icc.mpr h.le)).mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT h) Ioo_subset_Icc_self)))
  have hu : Tendsto (fun r => M*(r-s)) (𝓝[<] t) (𝓝 (M*(t-s))) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).continuousWithinAt
  refine le_of_tendsto_of_tendsto (ht.sub_const (f s)).norm hu ?_
  filter_upwards [Ioo_mem_nhdsLT h] with r hr
  have hx : ∀ x ∈ Ioc s r,
      HasDerivWithinAt f (derivWithin f (Iic x) x) (Iic x) x ∧
      ‖derivWithin f (Iic x) x‖ ≤ M := by
    intro x hx
    obtain ⟨y,hy,hb⟩ := hd x ⟨hx.1,hx.2.trans_lt hr.2⟩
    rw [hy.derivWithin (uniqueDiffWithinAt_Iic x)]
    exact ⟨hy,hb⟩
  exact norm_sub_le_of_left_deriv (f' := fun x => derivWithin f (Iic x) x) hr.1.le hM
    (hc.mono (Icc_subset_Icc_right hr.2.le)) (fun x h => (hx x h).1) (fun x h => (hx x h).2)

def rootSlope (p : Model) (n : ℕ) (g : Chart) (z : Contact) :=
  Real.sqrt (ν p n g z / κ p n g z)

lemma RootTube.speed_error (q : RootTube ip D n b z J)
    (ht : t ∈ Ico (b/4) z.T) (hr : z.T-t ≤ 1) {V : X} (hp : proj n V = V)
    (hl : lap p (z.path t) (V - slow p n (buildChart ip.rp.fc n) (z.path t))) :
    let g := buildChart ip.rp.fc n
    |fderiv ℝ g.low (z.path t) V - rootSlope p n g z / (2 * Real.sqrt (z.T-t))| ≤ J.B := by
  have h := ((q.at_path ht hr hp hl).drift V hp hl).2
  simpa only [sub_sub_cancel,sub_self,norm_zero,add_zero,zero_div,zero_add,mul_one,rootSlope]
    using h

lemma ReducedWindow.root_expansion (h : ReducedWindow ip D n b c σ z w)
    (q : RootTube ip D n b z J) (hb : 0 < b) (hT : z.T ≤ 1)
    (hθ : θ ∈ Icc (b/4) z.T) :
    let g := buildChart ip.rp.fc n
    |g.low (z.path θ) - critical g z + rootSlope p n g z * Real.sqrt (z.T-θ)| ≤ J.B*(z.T-θ) := by
  intro g
  let K := rootSlope p n g z
  let f := fun y => g.low (z.path y) + K * Real.sqrt (z.T-y)
  have hθ0 := (by positivity : 0 < b/4).trans_le hθ.1
  have hc : ContinuousOn f (Icc θ z.T) :=
    (h.red.2.2.2.1.mono (Icc_subset_Icc_left hθ0.le)).add
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id).sqrt)
  have hd : ∀ y ∈ Ioo θ z.T, ∃ Y, HasDerivWithinAt f Y (Iic y) y ∧ ‖Y‖ ≤ J.B := by
    intro y hy
    have h₀ := hθ0.trans hy.1
    have ht : y ∈ Ico (b/4) z.T := ⟨hθ.1.trans hy.1.le,hy.2⟩
    obtain ⟨V,hp,hl,hv⟩ := h.velocity ⟨h₀,hy.2⟩
    have he := q.speed_error ht ((sub_le_self _ h₀.le).trans hT) hp hl
    have hon := (q.path _ ht).1
    have hH := h.red.2.2.2.2.1 y ⟨h₀.le,hy.2⟩
    have hlow := ((hon.2.2.2.2.2.2 hH).2.1.differentiableAt (by norm_num)).hasFDerivAt
    have hs := (((hasDerivAt_id' y).const_sub z.T).sqrt (sub_pos.mpr hy.2).ne').const_mul K
    refine ⟨fderiv ℝ g.low (z.path y) V-K/(2*Real.sqrt (z.T-y)),?_,?_⟩
    · exact ((hlow.comp_hasDerivWithinAt y hv).add hs.hasDerivWithinAt).congr_deriv (by ring)
    rw [Real.norm_eq_abs]
    exact he
  have he : g.low z.v = critical g z :=
    (h.red.2.2.1 _ (right_mem_Icc.mpr h.red.1.le)).2.2.2.2.2.1 h.red.2.2.2.2.2.1
  have h₁ := left_estimate hθ.2 J.hB.le hc hd
  rw [norm_sub_rev,Real.norm_eq_abs] at h₁
  simpa only [f,sub_self,Real.sqrt_zero,mul_zero,add_zero,show g.low (z.path z.T) =
    critical g z from he,add_sub_right_comm] using h₁

end FoldExit.Incoming
