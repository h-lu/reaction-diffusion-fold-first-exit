/-
  Solution/Incoming/TrackingRoot.lean
  Strong endpoint regularity of the reduced contact path, linear height decay
  `H(r_orb.path θ) = d_* * r + O(r^(3/2))`, and root-speed asymptotics (eq. 4.18)
  for Section 4.2 of the fold first-exit formalization.
-/
module

public import Solution.Incoming.TrackingHgt
public import Solution.Incoming.TrackingAv
public import Solution.Incoming.TrackingStrip
public import Solution.Incoming.StripBootstrap
public import Solution.Incoming.VelSmooth
public import Solution.PDE.StrongMild

public section

open scoped Topology ContDiff
open Set Filter MeasureTheory

namespace FoldExit.Incoming

open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

/-! ### 1. Pure 1D quadratic-fold derivative comparison -/

lemma fold_1d_deriv_approx {φ : ℝ → ℝ} {a a_f H h2s δ : ℝ}
    (hle : a ≤ a_f) (hH : 0 < H) (hh2_lo : 5 / 6 ≤ h2s) (hδ : 0 ≤ δ)
    (hcd : ∀ t ∈ Icc a a_f, ContDiffAt ℝ 2 φ t)
    (hd0 : deriv φ a_f = 0)
    (hdiff : φ a - φ a_f = H)
    (hquad_lo : (5 / 12 : ℝ) * (a - a_f) ^ 2 ≤ H)
    (hd2_close : ∀ t ∈ Icc a a_f, |iteratedDeriv 2 φ t - h2s| ≤ δ) :
    |-deriv φ a - Real.sqrt (2 * h2s * H)| ≤ 2 * δ * (a_f - a) ∧
    a_f - a ≤ Real.sqrt ((12 / 5 : ℝ) * H) := by
  have hh2_pos : 0 < h2s := by linarith only [hh2_lo]
  have hda_nn : 0 ≤ a_f - a := sub_nonneg.mpr hle
  have hda_le : a_f - a ≤ Real.sqrt ((12 / 5 : ℝ) * H) := by
    have hsq : (a_f - a) ^ 2 ≤ (12 / 5 : ℝ) * H := by
      have : (a - a_f) ^ 2 = (a_f - a) ^ 2 := by ring
      linarith only [hquad_lo, this]
    calc a_f - a = Real.sqrt ((a_f - a) ^ 2) := (Real.sqrt_sq hda_nn).symm
      _ ≤ Real.sqrt ((12 / 5 : ℝ) * H) := Real.sqrt_le_sqrt hsq
  have hd_d2 : ∀ t ∈ Icc a a_f, HasDerivAt (deriv φ) (iteratedDeriv 2 φ t) t := fun t ht => by
    have hc1 : ContDiffAt ℝ 1 (deriv φ) t :=
      ((hcd t ht).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
    exact (hc1.differentiableAt (by norm_num)).hasDerivAt
  have hd_d1 : ∀ t ∈ Icc a a_f, HasDerivAt φ (deriv φ t) t := fun t ht =>
    ((hcd t ht).differentiableAt (by norm_num)).hasDerivAt
  -- For `t ≤ a_f`, `h2s - δ ≤ φ'' ≤ h2s + δ` gives:
  -- `(h2s + δ) * (t - a_f) ≤ φ'(t) ≤ (h2s - δ) * (t - a_f)`.
  have hlin_lo : ∀ t ∈ Icc a a_f, (h2s + δ) * (t - a_f) ≤ deriv φ t := fun t ht => by
    let g₁ : ℝ → ℝ := fun s => (h2s + δ) * (s - a_f) - deriv φ s
    have hg_d : ∀ s ∈ Icc t a_f, HasDerivAt g₁ ((h2s + δ) - iteratedDeriv 2 φ s) s := fun s hs =>
      ((((hasDerivAt_id s).sub_const a_f).const_mul (h2s + δ)).congr_deriv (by ring)).sub
        (hd_d2 s ⟨ht.1.trans hs.1, hs.2⟩)
    have hmono : MonotoneOn g₁ (Icc t a_f) :=
      monotoneOn_of_deriv_nonneg (convex_Icc t a_f)
        (fun s hs => (hg_d s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hg_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' := interior_subset hs; rw [(hg_d s hs').deriv]
          have := (abs_le.mp (hd2_close s ⟨ht.1.trans hs'.1, hs'.2⟩)).2; linarith only [this])
    have h := hmono ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2
    simp only [g₁, hd0, sub_zero] at h; linarith only [h]
  have hlin_hi : ∀ t ∈ Icc a a_f, deriv φ t ≤ (h2s - δ) * (t - a_f) := fun t ht => by
    let g₂ : ℝ → ℝ := fun s => deriv φ s - (h2s - δ) * (s - a_f)
    have hg_d : ∀ s ∈ Icc t a_f, HasDerivAt g₂ (iteratedDeriv 2 φ s - (h2s - δ)) s := fun s hs =>
      (hd_d2 s ⟨ht.1.trans hs.1, hs.2⟩).sub
        ((((hasDerivAt_id s).sub_const a_f).const_mul (h2s - δ)).congr_deriv (by ring))
    have hmono : MonotoneOn g₂ (Icc t a_f) :=
      monotoneOn_of_deriv_nonneg (convex_Icc t a_f)
        (fun s hs => (hg_d s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hg_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' := interior_subset hs; rw [(hg_d s hs').deriv]
          have := (abs_le.mp (hd2_close s ⟨ht.1.trans hs'.1, hs'.2⟩)).1; linarith only [this])
    have h := hmono ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2
    simp only [g₂, hd0] at h; linarith only [h]
  have hd1_err : |-deriv φ a - h2s * (a_f - a)| ≤ δ * (a_f - a) := by
    have h1 := hlin_lo a ⟨le_rfl, hle⟩
    have h2 := hlin_hi a ⟨le_rfl, hle⟩
    rw [abs_le]; constructor <;> linarith only [h1, h2]
  have hH_hi : H ≤ ((h2s + δ) / 2) * (a_f - a) ^ 2 := by
    let ψ₁ : ℝ → ℝ := fun s => φ s - ((h2s + δ) / 2) * (s - a_f) ^ 2
    have hψ_d : ∀ s ∈ Icc a a_f, HasDerivAt ψ₁ (deriv φ s - (h2s + δ) * (s - a_f)) s := fun s hs =>
      (hd_d1 s hs).sub
        (((((hasDerivAt_id s).sub_const a_f).pow 2).const_mul ((h2s + δ) / 2)).congr_deriv (by dsimp only [id]; ring))
    have hmono : MonotoneOn ψ₁ (Icc a a_f) :=
      monotoneOn_of_deriv_nonneg (convex_Icc a a_f)
        (fun s hs => (hψ_d s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hψ_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' := interior_subset hs; rw [(hψ_d s hs').deriv]; linarith only [hlin_lo s hs'])
    have h := hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    simp only [ψ₁, sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero] at h
    have : (a - a_f) ^ 2 = (a_f - a) ^ 2 := by ring
    linarith only [h, hdiff, this]
  have hH_lo : ((h2s - δ) / 2) * (a_f - a) ^ 2 ≤ H := by
    let ψ₂ : ℝ → ℝ := fun s => φ s - ((h2s - δ) / 2) * (s - a_f) ^ 2
    have hψ_d : ∀ s ∈ Icc a a_f, HasDerivAt ψ₂ (deriv φ s - (h2s - δ) * (s - a_f)) s := fun s hs =>
      (hd_d1 s hs).sub
        (((((hasDerivAt_id s).sub_const a_f).pow 2).const_mul ((h2s - δ) / 2)).congr_deriv (by dsimp only [id]; ring))
    have hanti : AntitoneOn ψ₂ (Icc a a_f) :=
      antitoneOn_of_deriv_nonpos (convex_Icc a a_f)
        (fun s hs => (hψ_d s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hψ_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' := interior_subset hs; rw [(hψ_d s hs').deriv]; linarith only [hlin_hi s hs'])
    have h := hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    simp only [ψ₂, sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero] at h
    have : (a - a_f) ^ 2 = (a_f - a) ^ 2 := by ring
    linarith only [h, hdiff, this]
  have hsq_err : |h2s * (a_f - a) - Real.sqrt (2 * h2s * H)| ≤ δ * (a_f - a) := by
    have hden_pos : 0 < h2s * (a_f - a) + Real.sqrt (2 * h2s * H) :=
      add_pos_of_nonneg_of_pos (mul_nonneg hh2_pos.le hda_nn) (Real.sqrt_pos.mpr (by positivity))
    have hfac : (h2s * (a_f - a) - Real.sqrt (2 * h2s * H)) *
        (h2s * (a_f - a) + Real.sqrt (2 * h2s * H)) =
        h2s * (h2s * (a_f - a) ^ 2 - 2 * H) := by
      have hs : Real.sqrt (2 * h2s * H) ^ 2 = 2 * h2s * H := Real.sq_sqrt (by positivity)
      nlinarith only [hs]
    have hnum : |h2s * (h2s * (a_f - a) ^ 2 - 2 * H)| ≤ h2s * (a_f - a) * (δ * (a_f - a)) := by
      rw [abs_mul, abs_of_pos hh2_pos]
      have h1 : |h2s * (a_f - a) ^ 2 - 2 * H| ≤ δ * (a_f - a) ^ 2 := by
        rw [abs_le]; constructor <;> linarith only [hH_hi, hH_lo]
      exact (mul_le_mul_of_nonneg_left h1 hh2_pos.le).trans_eq (by ring)
    have hprod : |h2s * (a_f - a) - Real.sqrt (2 * h2s * H)| *
        (h2s * (a_f - a) + Real.sqrt (2 * h2s * H)) ≤
        (δ * (a_f - a)) * (h2s * (a_f - a) + Real.sqrt (2 * h2s * H)) := by
      calc _ = |h2s * (h2s * (a_f - a) ^ 2 - 2 * H)| := by
            rw [← abs_of_pos hden_pos, ← abs_mul, hfac]
        _ ≤ h2s * (a_f - a) * (δ * (a_f - a)) := hnum
        _ ≤ (h2s * (a_f - a) + Real.sqrt (2 * h2s * H)) * (δ * (a_f - a)) :=
            mul_le_mul_of_nonneg_right (by linarith only [Real.sqrt_nonneg (2 * h2s * H)]) (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_right hprod hden_pos
  have htri : |-deriv φ a - Real.sqrt (2 * h2s * H)| ≤
      |-deriv φ a - h2s * (a_f - a)| + |h2s * (a_f - a) - Real.sqrt (2 * h2s * H)| := by
    simpa [sub_add_sub_cancel] using abs_add_le (-deriv φ a - h2s * (a_f - a)) (h2s * (a_f - a) - Real.sqrt (2 * h2s * H))
  exact ⟨by linarith only [htri, hd1_err, hsq_err], hda_le⟩

/-! ### 3. Rank-uniform ball for `fderiv speed (flat 1) ≈ -1` and `AvNeg1` -/

theorem exists_speed_v1_ball {p : Model} (ip : IncomingParams p) (ha : admissible p) :
    ∃ r_s > (0 : ℝ), r_s ≤ min ip.rp.fc.fb.A₀ (min ip.rp.fc.fb.V₀ ip.R_inc) ∧
    ∃ L_s > (0 : ℝ), ∃ M_fv > (0 : ℝ), ∃ M_Av > (0 : ℝ), ∃ L_Av > (0 : ℝ),
      ∀ (n : ℕ) {a₁ a₂ : ℝ} {v₁ v₂ : X},
        let g := buildChart ip.rp.fc n
        |a₁| < r_s → |a₂| < r_s → ‖v₁‖ < r_s → ‖v₂‖ < r_s →
        ‖g.U a₁ v₁‖ < r_s → ‖g.U a₂ v₂‖ < r_s →
        speed p n g a₁ v₁ = 0 → speed p n g a₂ v₂ = 0 →
        |fderiv ℝ (speed p n g a₁) v₁ (flat 1) + 1| ≤ 1 / 4 ∧
        ‖graphFv p ip.rp.fc.fb.hL ip.rp.fc.fb.gp n a₁ v₁‖ ≤ M_fv ∧
        ‖AvNeg1 ip.rp.fc n a₁ v₁‖ ≤ M_Av ∧
        ‖AvNeg1 ip.rp.fc n a₁ v₁ - AvNeg1 ip.rp.fc n a₂ v₂‖ ≤ L_Av * (|a₁ - a₂| + ‖v₁ - v₂‖) ∧
        |fderiv ℝ (speed p n g a₁) v₁ (flat 1) - fderiv ℝ (speed p n g a₂) v₂ (flat 1)| ≤
          L_s * (|a₁ - a₂| + ‖v₁ - v₂‖) ∧
        |AvNeg1 ip.rp.fc n a₁ v₁ (invQCLM p (flat (-1))) - 1| ≤ 1 / 4 := by
  have hL : 0 < p.L := ha.1
  let fc := ip.rp.fc; let gp := fc.fb.gp
  obtain ⟨r_op, hr_op, hr_op_le, L_op, hL_op, hop⟩ := exists_op_lip_ball ip ha
  have h0e : (0 : ℝ) ∈ Icc 0 ip.e_safe := ⟨le_rfl, ip.he_safe_pos.le⟩
  have h0n : ‖(0 : X)‖ < ip.R_inc := by simpa using ip.hR_inc_pos
  have hs0 : safe p 0 0 0 := ip.hsafe_ball 0 h0e 0 0 h0n h0n
  let fv0 : X := fderiv ℝ (fun v' => F p 0 0 0 v') 0 (flat 1)
  have hfv0 : fv0 = flat (-1) := by
    have hdv1 : fderiv ℝ p.f (0, 0, 0) (0, 1, 0) = -1 := by
      have ⟨_, _, C, _, hev⟩ := ha
      have hbd : ∀ᶠ t : ℝ in 𝓝 0, |p.H (0, t, 0)| ≤ C * |t| ^ 2 := by
        have ht : Tendsto (fun t : ℝ => ((0 : ℝ), t, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0, 0)) :=
          continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
        exact (ht.eventually hev).mono fun t ht' => by simpa [sq_abs] using ht'.2 le_rfl
      have h0 : p.H (0, 0, 0) = 0 := by simpa [abs_nonpos_iff] using hbd.self_of_nhds
      have hder0 : HasDerivAt (fun t : ℝ => p.H (0, t, 0)) 0 0 := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have ht0 : Tendsto (fun t : ℝ => C * |t|) (𝓝[≠] 0) (𝓝 0) := by
          have hc : ContinuousAt (fun t : ℝ => C * |t|) 0 := continuousAt_const.mul continuous_abs.continuousAt
          have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
          rwa [abs_zero, mul_zero] at this
        refine squeeze_zero_norm' ?_ ht0
        filter_upwards [nhdsWithin_le_nhds hbd, self_mem_nhdsWithin] with t ht (hne : t ≠ 0)
        rw [Real.norm_eq_abs, zero_add, h0, sub_zero, smul_eq_mul, abs_mul, abs_inv]
        calc |t|⁻¹ * |p.H (0, t, 0)|
            ≤ |t|⁻¹ * (C * |t| ^ 2) := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr (abs_nonneg t))
          _ = C * |t| := by have hta : |t| ≠ 0 := abs_ne_zero.mpr hne; field_simp [hta]
      have hf_d : HasFDerivAt p.f (fderiv ℝ p.f (0, 0, 0)) (0, 0, 0) :=
        ((contDiffAt_f_reaction hev.self_of_nhds.1.1).differentiableAt (by simp)).hasFDerivAt
      have hpair_d : HasDerivAt (fun t : ℝ => ((0 : ℝ), t, (0 : ℝ))) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) 0 :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
      have hf_v : HasDerivAt (fun t : ℝ => p.f (0, t, 0)) (fderiv ℝ p.f (0, 0, 0) (0, 1, 0)) 0 :=
        HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((0 : ℝ), t, (0 : ℝ))) 0 hf_d hpair_d
      have hf_v' : HasDerivAt (fun t : ℝ => (0 : ℝ) ^ 2 - t + p.H (0, t, 0)) (-1) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => (0 : ℝ) ^ 2 - t) (-1) 0 :=
          ((hasDerivAt_const (0 : ℝ) ((0 : ℝ) ^ 2)).sub (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
        exact (h1.fun_add hder0).congr_deriv (by ring)
      exact hf_v.unique hf_v'
    dsimp only [fv0]; rw [fderiv_F_v_eq_mulX hL 0 hs0, proj_zero]
    have hb : bundle (pointwise p (fun z => fderiv ℝ p.f z (0, 1, 0)) 0 0 0) = flat (-1) := by
      have hfn : pointwise p (fun z => fderiv ℝ p.f z (0, 1, 0)) 0 0 0 =
          fun j => if j = 0 then (-1 : ℝ) else 0 := funext fun j => by
        dsimp only [pointwise, analysis]
        simp_rw [value_zero, hdv1]
        by_cases hj : j = 0
        · subst hj; simp [mode, q_zero]; field_simp [hL.ne']
        · simp only [hj, ↓reduceIte, mode]
          have ho := integral_mode_mul_mode hL 0 j
          rw [ite_eq_right (Ne.symm hj)] at ho
          have hm0 : ∀ x, mode p 0 x = 1 := fun _ => by simp [mode]
          simp_rw [hm0, one_mul] at ho
          rw [show (∫ x in -(p.L / 2)..(p.L / 2), (-1 : ℝ) * (Real.sqrt 2 * Real.cos ((j : ℝ) * Real.pi * (x + p.L / 2) / p.L))) =
              -(∫ x in -(p.L / 2)..(p.L / 2), Real.sqrt 2 * Real.cos ((j : ℝ) * Real.pi * (x + p.L / 2) / p.L)) by
            rw [← intervalIntegral.integral_neg]; congr 1; ext; ring]
          have ho' : ∫ x in -(p.L / 2)..(p.L / 2), Real.sqrt 2 * Real.cos ((j : ℝ) * Real.pi * (x + p.L / 2) / p.L) = 0 := by
            have := congrArg (· * p.L) ho; simp only [zero_mul, div_mul_cancel₀ _ hL.ne'] at this
            simpa only [mode, hj, ↓reduceIte] using this
          rw [ho', neg_zero, mul_zero, zero_div]
      rw [hfn]; rfl
    rw [hb, mulX_flat p hL, neg_one_smul]; ext j; by_cases hj : j = 0 <;> simp [flat_apply, hj]
  let C_s := 2 * (1 + (9 / 4) * (μ p 1)⁻¹)
  let C_m := ‖mulXCLM p hL‖
  have hC_s : 0 < C_s := by have := mu_pos hL one_pos; positivity
  have hC_m : 0 ≤ C_m := norm_nonneg (mulXCLM p hL)
  let M_fv := (5 / 4 : ℝ)
  let M_Av := (gp.C₁ * gp.R_g * C_s + 1) * C_m * M_fv + 1
  let L_Av := gp.C₁ * gp.R_g *
      (2 * (μ p 1)⁻¹ * ((9 / 4) * L_op + gp.C₁ * gp.R_g * L_op) * (C_s * C_m * M_fv) +
       2 * (1 + (9 / 4) * (μ p 1)⁻¹) * C_m * L_op +
       2 * (μ p 1)⁻¹ * C_m * M_fv * L_op) +
      L_op * (C_s * C_m * M_fv) + C_m * L_op + 1
  let L_s := L_Av
  have hM_Av : 0 < M_Av := by have := gp.hC₁_pos; have := gp.hR_pos; positivity
  have hL_Av : 0 < L_Av := by have := gp.hC₁_pos; have := gp.hR_pos; have := mu_pos hL one_pos; positivity
  have hL_s : 0 < L_s := hL_Av
  have hfv_ev : ∀ᶠ q : X × X in 𝓝 (0, 0),
      ‖fderiv ℝ (fun v' => F p 0 0 q.1 v') q.2 (flat 1) - flat (-1)‖ ≤ 1 / 4 := by
    let F0 : X × X → X := fun q => F p 0 0 q.1 q.2
    have hF0_cd : ContDiffAt ℝ 2 F0 (0, 0) :=
      (ContDiffAt.comp (g := fun y : ℝ × X × X => F p 0 y.1 y.2.1 y.2.2)
        (f := fun q : X × X => ((0 : ℝ), q.1, q.2)) (0, 0)
        (contDiffAt_F hL 0 hs0) ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)).of_le (by norm_num)
    have hDF_c : ContinuousAt (fun q : X × X => fderiv ℝ F0 q (0, flat 1)) (0, 0) :=
      (hF0_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousAt.clm_apply continuousAt_const
    have h0eq : fderiv ℝ F0 (0, 0) (0, flat 1) = fv0 := by
      have hinr : HasFDerivAt (fun v' : X => ((0 : X), v')) (ContinuousLinearMap.inr ℝ X X) 0 :=
        (hasFDerivAt_const 0 0).prodMk (hasFDerivAt_id 0)
      have hc := (hF0_cd.differentiableAt (by norm_num)).hasFDerivAt.comp (g := F0)
        (f := fun v' : X => ((0 : X), v')) 0 hinr
      exact (congrArg (fun T : X →L[ℝ] X => T (flat 1)) hc.fderiv).symm
    have hmem : ∀ᶠ q : X × X in 𝓝 (0, 0),
        ‖fderiv ℝ F0 q (0, flat 1) - flat (-1)‖ ≤ 1 / 4 ∧ DifferentiableAt ℝ F0 q :=
      (((hDF_c.sub (continuousAt_const (y := flat (-1)))).norm.eventually
        (gt_mem_nhds (by dsimp only [Pi.sub_apply]; rw [h0eq, hfv0, sub_self, norm_zero]; norm_num))).mono fun _ h => h.le).and
        ((hF0_cd.eventually (by simp)).mono fun _ h => h.differentiableAt (by norm_num))
    refine hmem.mono fun q ⟨hqb, hqd⟩ => ?_
    have hinr : HasFDerivAt (fun v' : X => (q.1, v')) (ContinuousLinearMap.inr ℝ X X) q.2 :=
      (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
    have hc := hqd.hasFDerivAt.comp (g := F0) (f := fun v' : X => (q.1, v')) q.2 hinr
    have heq : fderiv ℝ (fun v' => F p 0 0 q.1 v') q.2 (flat 1) = fderiv ℝ F0 q (0, flat 1) :=
      congrArg (fun T : X →L[ℝ] X => T (flat 1)) hc.fderiv
    rw [heq]; exact hqb
  obtain ⟨r_fv, hr_fv, hfv_b⟩ := Metric.eventually_nhds_iff.mp hfv_ev
  let r_s := min (min fc.fb.A₀ (min fc.fb.V₀ ip.R_inc))
    (min r_op (min r_fv (1 / (4 * (2 * L_Av + 1)))))
  have hr_s : 0 < r_s := by
    have := fc.fb.hA₀_pos; have := fc.fb.hV₀_pos; have := ip.hR_inc_pos; positivity
  have hr_s_op : r_s ≤ r_op := (min_le_right _ _).trans (min_le_left _ _)
  have hr_s_fv : r_s ≤ r_fv := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_s_A0 : r_s ≤ fc.fb.A₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hr_s_V0 : r_s ≤ fc.fb.V₀ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hU0_eq : ∀ n : ℕ, (buildChart fc n).U 0 0 = 0 := fun n => by
    have h := norm_graphFluct_le_Q hL gp n 0 (by rw [norm_zero]; exact gp.hR_pos)
    have hQ0 : Q (0 : X) = 0 := by ext j; by_cases hj : j = 0 <;> simp [Q_apply, hj]
    rw [hQ0, norm_zero, mul_zero] at h
    have hfl0 : graphFluct p hL gp n 0 0 = 0 := by
      rw [← norm_le_zero_iff]; exact h
    change flat 0 + graphFluct p hL gp n 0 0 = 0
    rw [hfl0, show flat (0 : ℝ) = 0 by ext j; simp [flat_apply], add_zero]
  have hsp0_eq : ∀ n : ℕ, speed p n (buildChart fc n) 0 0 = 0 := fun n => by
    have hch := chartOK_buildChart fc n (B := ⟨0, 0, 0, 0⟩) (by simpa using fc.hA_pos) fc.hV_pos
    have hmc := hch.2.2.2.2.2.1 0 (by ext j; simp [proj_apply]) (by simp [avg]) (by rw [norm_zero]; exact fc.hZ_pos)
    have hb0 : (buildChart fc n).hgt 0 0 = 0 := hch.2.2.2.2.1
    have hsp := (hmc.2.2.2 0 (by rw [abs_zero]; exact fc.hA_pos)).2.1
    rw [hb0, show flat (0 : ℝ) + (0 : X) = 0 by ext j; simp [flat_apply]] at hsp
    exact hsp
  have hfv_close_fn : ∀ (n : ℕ) (a : ℝ) (v : X),
      |a| < gp.A_g → ‖v‖ < gp.V_g → dist ((buildChart fc n).U a v, v) (0, 0) < r_fv →
      ‖graphFv p hL gp n a v - flat (-1)‖ ≤ 1 / 4 := fun n a v ha hv hd => by
    have hraw := hfv_b hd
    have heq : graphFv p hL gp n a v = fderiv ℝ (fun v' => F p 0 0 ((buildChart fc n).U a v) v') v (flat 1) := by
      have hs := safe_graphU hL gp n ha hv
      rw [graphFv_eq_fderiv_F hL gp n hs]
      have hin : HasFDerivAt (fun v' : X => ((0 : ℝ), graphU p hL gp n a v, v'))
          ((0 : X →L[ℝ] ℝ).prod ((0 : X →L[ℝ] X).prod (ContinuousLinearMap.id ℝ X))) v :=
        (hasFDerivAt_const (0 : ℝ) v).prodMk ((hasFDerivAt_const _ v).prodMk (hasFDerivAt_id v))
      have hc := ((contDiffAt_F hL 0 hs).differentiableAt (by simp)).hasFDerivAt.comp
        (g := fun z : ℝ × X × X => F p 0 z.1 z.2.1 z.2.2)
        (f := fun v' : X => ((0 : ℝ), graphU p hL gp n a v, v')) v hin
      have hf := congrArg (fun L : X →L[ℝ] X => L (flat 1)) hc.fderiv
      have h_eq : fderiv ℝ (fun v' => F p 0 0 (graphU p hL gp n a v) v') v (flat 1) =
          fderiv ℝ (fun z : ℝ × X × X => F p 0 z.1 z.2.1 z.2.2) (0, graphU p hL gp n a v, v) (0, 0, flat 1) := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          zero_apply, ContinuousLinearMap.id_apply] using hf
      exact h_eq.symm
    rwa [heq]
  have hpf1_all : ∀ n : ℕ, proj n (flat 1) = flat 1 := fun n => by
    ext j; simp only [proj_apply, flat_apply]
    by_cases hj : j = 0
    · subst hj; by_cases hn : n = 0 <;> simp [hn, Nat.pos_of_ne_zero]
    · simp [hj]
  have hpfm1_all : ∀ n : ℕ, proj n (flat (-1)) = flat (-1) := fun n => by
    ext j; simp only [proj_apply, flat_apply]
    by_cases hj : j = 0
    · subst hj; by_cases hn : n = 0 <;> simp [hn, Nat.pos_of_ne_zero]
    · simp [hj]
  have hAv0_1 : ∀ n : ℕ, AvNeg1 fc n 0 0 (invQCLM p (flat (-1))) = 1 := fun n => by
    have hfv_eq : graphFv p hL gp n 0 0 = flat (-1) := by
      have hs_u : safe p 0 (graphU p hL gp n 0 0) 0 :=
        safe_graphU hL gp n (by rw [abs_zero]; exact gp.hA_pos) (by rw [norm_zero]; exact gp.hV_pos)
      rw [graphFv_eq_fderiv_F hL gp n hs_u]
      have hU0' : graphU p hL gp n 0 0 = 0 := hU0_eq n
      rw [hU0']
      have hin : HasFDerivAt (fun v' : X => ((0 : ℝ), (0 : X), v'))
          ((0 : X →L[ℝ] ℝ).prod ((0 : X →L[ℝ] X).prod (ContinuousLinearMap.id ℝ X))) 0 :=
        (hasFDerivAt_const (0 : ℝ) 0).prodMk ((hasFDerivAt_const (0 : X) 0).prodMk (hasFDerivAt_id 0))
      have hc := ((contDiffAt_F hL 0 hs0).differentiableAt (by simp)).hasFDerivAt.comp
        (g := fun z : ℝ × X × X => F p 0 z.1 z.2.1 z.2.2)
        (f := fun v' : X => ((0 : ℝ), (0 : X), v')) 0 hin
      have hf := congrArg (fun L : X →L[ℝ] X => L (flat 1)) hc.fderiv
      have heq : fderiv ℝ (fun z : ℝ × X × X => F p 0 z.1 z.2.1 z.2.2) (0, 0, 0) (0, 0, flat 1) = fv0 := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          zero_apply, ContinuousLinearMap.id_apply] using hf.symm
      rw [heq, hfv0]
    have hFu0 : fderiv ℝ (fun u' => F p n 0 u' 0) 0 = 0 := by
      ext y j; rw [fderiv_F_u hL n hs0]
      have hd1 : fderiv ℝ p.f (0, 0, 0) (1, 0, 0) = 0 := by
        have ⟨_, _, C, _, hev⟩ := ha
        have hbd : ∀ᶠ t : ℝ in 𝓝 0, |p.H (t, 0, 0)| ≤ C * |t| ^ 3 :=
          ((continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_const)).eventually hev).mono
            fun t ht => by simpa using ht.2 le_rfl
        have hH0 : p.H (0, 0, 0) = 0 := by simpa [abs_nonpos_iff] using hbd.self_of_nhds
        have hHd : HasDerivAt (fun t : ℝ => p.H (t, 0, 0)) 0 0 := by
          rw [hasDerivAt_iff_tendsto_slope_zero]
          have ht0 : Tendsto (fun t : ℝ => C * |t| ^ 2) (𝓝[≠] 0) (𝓝 0) := by
            have hc : ContinuousAt (fun t : ℝ => C * |t| ^ 2) 0 :=
              continuousAt_const.mul (continuous_abs.continuousAt.pow 2)
            have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
            rwa [abs_zero, zero_pow (by norm_num), mul_zero] at h
          refine squeeze_zero_norm' ?_ ht0
          filter_upwards [nhdsWithin_le_nhds hbd, self_mem_nhdsWithin] with t ht (hne : t ≠ 0)
          rw [Real.norm_eq_abs, zero_add, hH0, sub_zero, smul_eq_mul, abs_mul, abs_inv]
          calc |t|⁻¹ * |p.H (t, 0, 0)|
              ≤ |t|⁻¹ * (C * |t| ^ 3) := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr (abs_nonneg t))
            _ = C * |t| ^ 2 := by have hta : |t| ≠ 0 := abs_ne_zero.mpr hne; field_simp [hta]
        have hf_d : HasFDerivAt p.f (fderiv ℝ p.f (0, 0, 0)) (0, 0, 0) :=
          ((contDiffAt_f_reaction hev.self_of_nhds.1.1).differentiableAt (by simp)).hasFDerivAt
        have hp_d : HasDerivAt (fun t : ℝ => (t, (0 : ℝ), (0 : ℝ))) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) 0 :=
          (hasDerivAt_id (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
        have hf1 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, (0 : ℝ), (0 : ℝ))) 0 hf_d hp_d
        have hf2 : HasDerivAt (fun t : ℝ => t ^ 2 - (0 : ℝ) + p.H (t, 0, 0)) 0 0 :=
          ((((hasDerivAt_id (0 : ℝ)).pow 2).sub_const (0 : ℝ)).fun_add hHd).congr_deriv (by simp)
        exact hf1.unique hf2
      have hfn : (fun x => fderiv ℝ p.f (value p 0 x, value p 0 x, 0) (1, 0, 0) * value p y x) = fun _ => 0 :=
        funext fun x => by simp only [value_zero, hd1, zero_mul]
      rw [proj_apply]; split_ifs
      · change (bundle (analysis p fun x => fderiv ℝ p.f (value p 0 x, value p 0 x, 0) (1, 0, 0) * value p y x)) j = 0
        rw [hfn, show analysis p (fun _ => (0 : ℝ)) = fun _ => 0 from funext fun _ => by simp [analysis]]
        have hmem0 : Memℓp (fun _ : ℕ => (0 : ℝ)) 2 := by
          rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]; simp
        rw [bundle_apply_of_mem hmem0 j]
      · rfl
    dsimp only [AvNeg1]; simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [hU0_eq n, hFu0, zero_apply, map_zero, zero_add,
      hfv_eq, mulXNeg1CLM_invQ hL n (flat (-1)) (flat (-1)) (hpfm1_all n),
      mulX_flat p hL (-1) (flat (-1)),
      show (-1 : ℝ) • flat (-1) = flat 1 by ext j; by_cases hj : j = 0 <;> simp [flat_apply, hj]]
    rw [hpf1_all n, show invQCLM p (flat 1) = flat 1 by ext j; by_cases hj : j = 0 <;> simp [invQCLM_apply, flat_apply, q_zero, hj],
      real_inner_self_eq_norm_sq, FoldExit.Spectral.norm_flat]; norm_num
  refine ⟨r_s, hr_s, min_le_left _ _, L_s, hL_s, M_fv, by positivity, M_Av, hM_Av, L_Av, hL_Av, ?_⟩
  intro n a₁ a₂ v₁ v₂ g ha₁ ha₂ hv₁ hv₂ hu₁ hu₂ hsp₁ hsp₂
  have h1 := hop n (lt_of_lt_of_le ha₁ hr_s_op) (lt_of_lt_of_le ha₂ hr_s_op)
    (lt_of_lt_of_le hv₁ hr_s_op) (lt_of_lt_of_le hv₂ hr_s_op)
    (lt_of_lt_of_le hu₁ hr_s_op) (lt_of_lt_of_le hu₂ hr_s_op)
  have ha₁_gp : |a₁| < gp.A_g := lt_of_lt_of_le (lt_of_lt_of_le ha₁ hr_s_A0) fc.fb.hA₀_le
  have hv₁_gp : ‖v₁‖ < gp.V_g := lt_of_lt_of_le (lt_of_lt_of_le hv₁ hr_s_V0) fc.fb.hV₀_le
  have ha₂_gp : |a₂| < gp.A_g := lt_of_lt_of_le (lt_of_lt_of_le ha₂ hr_s_A0) fc.fb.hA₀_le
  have hv₂_gp : ‖v₂‖ < gp.V_g := lt_of_lt_of_le (lt_of_lt_of_le hv₂ hr_s_V0) fc.fb.hV₀_le
  have hfv1_bd : ‖graphFv p hL gp n a₁ v₁ - flat (-1)‖ ≤ 1 / 4 :=
    hfv_close_fn n a₁ v₁ ha₁_gp hv₁_gp (by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt (lt_of_lt_of_le hu₁ hr_s_fv) (lt_of_lt_of_le hv₁ hr_s_fv))
  have hfv2_bd : ‖graphFv p hL gp n a₂ v₂ - flat (-1)‖ ≤ 1 / 4 :=
    hfv_close_fn n a₂ v₂ ha₂_gp hv₂_gp (by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt (lt_of_lt_of_le hu₂ hr_s_fv) (lt_of_lt_of_le hv₂ hr_s_fv))
  have hM_fv1 : ‖graphFv p hL gp n a₁ v₁‖ ≤ M_fv := by
    have htri := norm_add_le (flat (-1)) (graphFv p hL gp n a₁ v₁ - flat (-1))
    rw [add_sub_cancel, FoldExit.Spectral.norm_flat, abs_neg, abs_one] at htri
    dsimp only [M_fv]; linarith only [htri, hfv1_bd]
  have hM_fv2 : ‖graphFv p hL gp n a₂ v₂‖ ≤ M_fv := by
    have htri := norm_add_le (flat (-1)) (graphFv p hL gp n a₂ v₂ - flat (-1))
    rw [add_sub_cancel, FoldExit.Spectral.norm_flat, abs_neg, abs_one] at htri
    dsimp only [M_fv]; linarith only [htri, hfv2_bd]
  have hAv_bd : ‖AvNeg1 fc n a₁ v₁‖ ≤ M_Av := by
    have h := norm_AvNeg1_le fc n ha₁_gp hv₁_gp (by positivity) hM_fv1
    dsimp only at h
    exact h.trans (by dsimp only [M_Av, C_s, C_m]; linarith)
  have hAv_lip : ‖AvNeg1 fc n a₁ v₁ - AvNeg1 fc n a₂ v₂‖ ≤ L_Av * (|a₁ - a₂| + ‖v₁ - v₂‖) := by
    have ⟨hUa, _⟩ := h1.2.2.2 hsp₁ hsp₂
    have hraw := AvNeg1_lip fc n ha₁_gp hv₁_gp ha₂_gp hv₂_gp (by positivity) hM_fv2
    dsimp only at hraw hUa h1
    refine hraw.trans ?_
    have hFu := h1.2.1; have hfv := h1.2.2.1
    have hC₁R : 0 ≤ gp.C₁ * gp.R_g := mul_nonneg gp.hC₁_pos.le gp.hR_pos.le
    have hμ1 := mu_pos hL one_pos
    have hdd : 0 ≤ |a₁ - a₂| + ‖v₁ - v₂‖ := by positivity
    set K_s := C_s * C_m * M_fv
    have hK_s : 0 ≤ K_s := by positivity
    have hterm1 : 2 * (μ p 1)⁻¹ * ((9 / 4) * ‖fderiv ℝ (fun u' => F p n 0 u' v₁) (g.U a₁ v₁) -
          fderiv ℝ (fun u' => F p n 0 u' v₂) (g.U a₂ v₂)‖ +
          gp.C₁ * gp.R_g * ‖deriv (fun b => g.U b v₁) a₁ - deriv (fun b => g.U b v₂) a₂‖) * K_s ≤
        2 * (μ p 1)⁻¹ * ((9 / 4) * L_op + gp.C₁ * gp.R_g * L_op) * K_s * (|a₁ - a₂| + ‖v₁ - v₂‖) := by
      have ha' := add_le_add (mul_le_mul_of_nonneg_left hFu (by norm_num : (0 : ℝ) ≤ 9 / 4))
        (mul_le_mul_of_nonneg_left hUa hC₁R)
      calc _ ≤ 2 * (μ p 1)⁻¹ * ((9 / 4) * (L_op * (|a₁ - a₂| + ‖v₁ - v₂‖)) +
              gp.C₁ * gp.R_g * (L_op * (|a₁ - a₂| + ‖v₁ - v₂‖))) * K_s := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha' (by positivity)) hK_s
        _ = _ := by ring
    have hterm2 : 2 * (1 + (9 / 4) * (μ p 1)⁻¹) * C_m * ‖graphFv p hL gp n a₁ v₁ - graphFv p hL gp n a₂ v₂‖ ≤
        2 * (1 + (9 / 4) * (μ p 1)⁻¹) * C_m * L_op * (|a₁ - a₂| + ‖v₁ - v₂‖) :=
      (mul_le_mul_of_nonneg_left hfv (by positivity)).trans_eq (by ring)
    have hterm3 : 2 * (μ p 1)⁻¹ * C_m * M_fv * ‖deriv (fun b => g.U b v₁) a₁ - deriv (fun b => g.U b v₂) a₂‖ ≤
        2 * (μ p 1)⁻¹ * C_m * M_fv * L_op * (|a₁ - a₂| + ‖v₁ - v₂‖) :=
      (mul_le_mul_of_nonneg_left hUa (by positivity)).trans_eq (by ring)
    have hterm4 : ‖fderiv ℝ (fun u' => F p n 0 u' v₁) (g.U a₁ v₁) -
        fderiv ℝ (fun u' => F p n 0 u' v₂) (g.U a₂ v₂)‖ * K_s ≤
        L_op * K_s * (|a₁ - a₂| + ‖v₁ - v₂‖) :=
      (mul_le_mul_of_nonneg_right hFu hK_s).trans_eq (by ring)
    have hterm5 : C_m * ‖graphFv p hL gp n a₁ v₁ - graphFv p hL gp n a₂ v₂‖ ≤
        C_m * L_op * (|a₁ - a₂| + ‖v₁ - v₂‖) :=
      (mul_le_mul_of_nonneg_left hfv hC_m).trans_eq (by ring)
    have hgrp := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hterm1 hterm2) hterm3) hC₁R
    have hsum := add_le_add (add_le_add hgrp hterm4) hterm5
    calc _ ≤ _ := hsum
      _ = (L_Av - 1) * (|a₁ - a₂| + ‖v₁ - v₂‖) := by dsimp only [L_Av, K_s]; ring
      _ ≤ L_Av * (|a₁ - a₂| + ‖v₁ - v₂‖) := by linarith only [hdd]
  have hpf1 := hpf1_all n
  have hAv0_diff : |AvNeg1 fc n a₁ v₁ (invQCLM p (flat (-1))) - 1| ≤ 1 / 4 := by
    have hfv0_bd : ‖graphFv p hL gp n 0 0‖ ≤ M_fv := by
      have h0b := hfv_close_fn n 0 0 (by rw [abs_zero]; exact gp.hA_pos) (by rw [norm_zero]; exact gp.hV_pos)
        (by rw [hU0_eq n, dist_self]; exact hr_fv)
      have htri := norm_add_le (flat (-1)) (graphFv p hL gp n 0 0 - flat (-1))
      rw [add_sub_cancel, FoldExit.Spectral.norm_flat, abs_neg, abs_one] at htri
      dsimp only [M_fv]; linarith only [htri, h0b]
    have h10 := hop n (lt_of_lt_of_le ha₁ hr_s_op) (by rw [abs_zero]; exact hr_op)
      (lt_of_lt_of_le hv₁ hr_s_op) (by rw [norm_zero]; exact hr_op)
      (lt_of_lt_of_le hu₁ hr_s_op) (by rw [hU0_eq n, norm_zero]; exact hr_op)
    have ⟨hUa0, _⟩ := h10.2.2.2 hsp₁ (hsp0_eq n)
    have hdiff0 : ‖AvNeg1 fc n a₁ v₁ - AvNeg1 fc n 0 0‖ ≤ L_Av * (|a₁| + ‖v₁‖) := by
      have hraw := AvNeg1_lip fc n ha₁_gp hv₁_gp
        (by rw [abs_zero]; exact gp.hA_pos) (by rw [norm_zero]; exact gp.hV_pos) (by positivity) hfv0_bd
      dsimp only at hraw h10 hUa0
      simp only [sub_zero] at hraw h10 hUa0
      have hC₁R : 0 ≤ gp.C₁ * gp.R_g := mul_nonneg gp.hC₁_pos.le gp.hR_pos.le
      have hμ1 := mu_pos hL one_pos
      have hdd : 0 ≤ |a₁| + ‖v₁‖ := by positivity
      set K_s := C_s * C_m * M_fv
      have hK_s : 0 ≤ K_s := by positivity
      have ht1 : 2 * (μ p 1)⁻¹ * ((9 / 4) * ‖fderiv ℝ (fun u' => F p n 0 u' v₁) (g.U a₁ v₁) -
            fderiv ℝ (fun u' => F p n 0 u' 0) (g.U 0 0)‖ +
            gp.C₁ * gp.R_g * ‖deriv (fun b => g.U b v₁) a₁ - deriv (fun b => g.U b 0) 0‖) * K_s ≤
          2 * (μ p 1)⁻¹ * ((9 / 4) * L_op + gp.C₁ * gp.R_g * L_op) * K_s * (|a₁| + ‖v₁‖) := by
        have ha' := add_le_add (mul_le_mul_of_nonneg_left h10.2.1 (by norm_num : (0 : ℝ) ≤ 9 / 4))
          (mul_le_mul_of_nonneg_left hUa0 hC₁R)
        calc _ ≤ 2 * (μ p 1)⁻¹ * ((9 / 4) * (L_op * (|a₁| + ‖v₁‖)) +
                gp.C₁ * gp.R_g * (L_op * (|a₁| + ‖v₁‖))) * K_s :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha' (by positivity)) hK_s
          _ = _ := by ring
      have ht2 : 2 * (1 + (9 / 4) * (μ p 1)⁻¹) * C_m * ‖graphFv p hL gp n a₁ v₁ - graphFv p hL gp n 0 0‖ ≤
          2 * (1 + (9 / 4) * (μ p 1)⁻¹) * C_m * L_op * (|a₁| + ‖v₁‖) :=
        (mul_le_mul_of_nonneg_left h10.2.2.1 (by positivity)).trans_eq (by ring)
      have ht3 : 2 * (μ p 1)⁻¹ * C_m * M_fv * ‖deriv (fun b => g.U b v₁) a₁ - deriv (fun b => g.U b 0) 0‖ ≤
          2 * (μ p 1)⁻¹ * C_m * M_fv * L_op * (|a₁| + ‖v₁‖) :=
        (mul_le_mul_of_nonneg_left hUa0 (by positivity)).trans_eq (by ring)
      have ht4 : ‖fderiv ℝ (fun u' => F p n 0 u' v₁) (g.U a₁ v₁) -
          fderiv ℝ (fun u' => F p n 0 u' 0) (g.U 0 0)‖ * K_s ≤
          L_op * K_s * (|a₁| + ‖v₁‖) :=
        (mul_le_mul_of_nonneg_right h10.2.1 hK_s).trans_eq (by ring)
      have ht5 : C_m * ‖graphFv p hL gp n a₁ v₁ - graphFv p hL gp n 0 0‖ ≤
          C_m * L_op * (|a₁| + ‖v₁‖) :=
        (mul_le_mul_of_nonneg_left h10.2.2.1 hC_m).trans_eq (by ring)
      refine hraw.trans ?_
      have hgrp := mul_le_mul_of_nonneg_left (add_le_add (add_le_add ht1 ht2) ht3) hC₁R
      have hsum := add_le_add (add_le_add hgrp ht4) ht5
      calc _ ≤ _ := hsum
        _ = (L_Av - 1) * (|a₁| + ‖v₁‖) := by dsimp only [L_Av, K_s]; ring
        _ ≤ L_Av * (|a₁| + ‖v₁‖) := by linarith only [hdd]
    have hinv_le : ‖invQCLM p (flat (-1))‖ ≤ 1 :=
      (norm_invQCLM_le p _).trans_eq (by rw [FoldExit.Spectral.norm_flat, abs_neg, abs_one])
    calc |AvNeg1 fc n a₁ v₁ (invQCLM p (flat (-1))) - 1|
        = |(AvNeg1 fc n a₁ v₁ - AvNeg1 fc n 0 0) (invQCLM p (flat (-1)))| := by
            rw [sub_apply, hAv0_1 n]
      _ ≤ ‖AvNeg1 fc n a₁ v₁ - AvNeg1 fc n 0 0‖ * ‖invQCLM p (flat (-1))‖ :=
            (AvNeg1 fc n a₁ v₁ - AvNeg1 fc n 0 0).le_opNorm _
      _ ≤ L_Av * (|a₁| + ‖v₁‖) * 1 :=
            mul_le_mul hdiff0 hinv_le (norm_nonneg _) (by positivity)
      _ ≤ L_Av * (2 * r_s) := by nlinarith only [ha₁, hv₁, hL_Av]
      _ ≤ 1 / 4 := by
            have hr_b : r_s ≤ 1 / (4 * (2 * L_Av + 1)) :=
              (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
            have h1' : r_s * (4 * (2 * L_Av + 1)) ≤ 1 :=
              (le_div_iff₀ (by positivity : 0 < 4 * (2 * L_Av + 1))).mp hr_b
            nlinarith only [h1', hL_Av, hr_s]
  have hf1_close : |fderiv ℝ (speed p n g a₁) v₁ (flat 1) + 1| ≤ 1 / 4 := by
    rw [← AvNeg1_invQ_eq_fderiv_speed fc n ha₁_gp hv₁_gp hsp₁ hpf1]
    have hneg : invQCLM p (flat 1) = -invQCLM p (flat (-1)) := by
      rw [← map_neg]; congr 1; ext j; by_cases hj : j = 0 <;> simp [flat_apply, hj]
    rw [hneg, map_neg]
    have : |-AvNeg1 fc n a₁ v₁ (invQCLM p (flat (-1))) + 1| =
        |AvNeg1 fc n a₁ v₁ (invQCLM p (flat (-1))) - 1| := by
      rw [show -AvNeg1 fc n a₁ v₁ (invQCLM p (flat (-1))) + 1 =
          -(AvNeg1 fc n a₁ v₁ (invQCLM p (flat (-1))) - 1) by ring, abs_neg]
    rw [this]; exact hAv0_diff
  have hf1_lip : |fderiv ℝ (speed p n g a₁) v₁ (flat 1) - fderiv ℝ (speed p n g a₂) v₂ (flat 1)| ≤
      L_s * (|a₁ - a₂| + ‖v₁ - v₂‖) := by
    rw [← AvNeg1_invQ_eq_fderiv_speed fc n ha₁_gp hv₁_gp hsp₁ hpf1,
        ← AvNeg1_invQ_eq_fderiv_speed fc n ha₂_gp hv₂_gp hsp₂ hpf1]
    have hinv_le : ‖invQCLM p (flat 1)‖ ≤ 1 :=
      (norm_invQCLM_le p _).trans_eq (by rw [FoldExit.Spectral.norm_flat, abs_one])
    exact ((AvNeg1 fc n a₁ v₁ - AvNeg1 fc n a₂ v₂).le_opNorm _).trans
      ((mul_le_mul hAv_lip hinv_le (norm_nonneg _) (by positivity)).trans_eq (by ring))
  exact ⟨hf1_close, hM_fv1, hAv_bd, hAv_lip, hf1_lip, hAv0_diff⟩

/-- Rank-uniform Lipschitz bound on `g.fold z` near `0`, proved purely from
`exists_op_lip_ball`, `hgt_min_lipschitz`, `chart_hgt_quad`, `chart_hgt_d2`, and `speed_deriv_a_eq`. -/
lemma chart_fold_lip_ball {p : Model} (ip : IncomingParams p) (ha : admissible p) :
    ∃ r_fl > (0 : ℝ), r_fl ≤ min ip.rp.fc.A_c (min ip.rp.fc.Z_c ip.rp.fc.V_c) ∧
    ∃ L_fl > (0 : ℝ), ∀ (n : ℕ) {z₁ z₂ : X},
      let g := buildChart ip.rp.fc n
      proj n z₁ = z₁ → avg z₁ = 0 → ‖z₁‖ < r_fl →
      proj n z₂ = z₂ → avg z₂ = 0 → ‖z₂‖ < r_fl →
      |g.fold z₁ - g.fold z₂| ≤ L_fl * ‖z₁ - z₂‖ := by
  let fc := ip.rp.fc; let gp := fc.fb.gp
  obtain ⟨r_s, hr_s, _, _, _, _, _, _, _, _, _, _hsp_ball⟩ := exists_speed_v1_ball ip ha
  obtain ⟨r_op, hr_op, _, L_op, hL_op, hop⟩ := exists_op_lip_ball ip ha
  let C_f := (8 / 3 : ℝ) * fc.fb.C_a0 * (2 * fc.fb.C_z + 1)
  have hC_f : 0 < C_f := by have := fc.fb.hC_a0_pos; have := fc.fb.hC_z_pos; positivity
  let K_v := 2 * fc.fb.C_z + (11 / 4 : ℝ) * (2 * C_f) ^ 2 + 1
  have hK_v : 0 < K_v := by have := fc.fb.hC_z_pos; positivity
  let r_min := min r_s r_op
  have hr_min : 0 < r_min := lt_min hr_s hr_op
  let r_fl := min (min fc.A_c (min fc.Z_c fc.V_c))
    (min 1 (min (r_min / (2 * (C_f + K_v + gp.C_v + 1))) (5 / (16 * 11 * L_op * (C_f + 1)))))
  have hr_fl : 0 < r_fl := by
    have := fc.hA_pos; have := fc.hZ_pos; have := fc.hV_pos; have := gp.hC_v_pos; positivity
  let L_fl := (16 / 5 : ℝ) * L_op * (2 * fc.fb.C_z + 1)
  have hL_fl : 0 < L_fl := by have := fc.fb.hC_z_pos; positivity
  refine ⟨r_fl, hr_fl, min_le_left _ _, L_fl, hL_fl, ?_⟩
  intro n z₁ z₂ g hzp₁ hz0₁ hz₁ hzp₂ hz0₂ hz₂
  have hch := chartOK_buildChart fc n (B := ⟨0, 0, 0, 0⟩) (by simpa using fc.hA_pos) fc.hV_pos
  have hz₁Z : ‖z₁‖ < fc.Z_c := lt_of_lt_of_le hz₁ ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hz₂Z : ‖z₂‖ < fc.Z_c := lt_of_lt_of_le hz₂ ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hmc₁ := hch.2.2.2.2.2.1 z₁ hzp₁ hz0₁ hz₁Z
  have hmc₂ := hch.2.2.2.2.2.1 z₂ hzp₂ hz0₂ hz₂Z
  set a₁ := g.fold z₁; set a₂ := g.fold z₂
  have ha1A : |a₁| < fc.A_c := hmc₁.1
  have ha2A : |a₂| < fc.A_c := hmc₂.1
  have ha₁_le : |a₁| ≤ C_f * ‖z₁‖ := chart_fold_norm_le fc n hz₁Z
  have ha₂_le : |a₂| ≤ C_f * ‖z₂‖ := chart_fold_norm_le fc n hz₂Z
  have hr1 : r_fl ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_rm : r_fl * (2 * (C_f + K_v + gp.C_v + 1)) ≤ r_min := by
    have h1 : r_fl ≤ r_min / (2 * (C_f + K_v + gp.C_v + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    exact (le_div_iff₀ (by have := gp.hC_v_pos; positivity)).mp h1
  have hr_abs : r_fl * (16 * 11 * L_op * (C_f + 1)) ≤ 5 := by
    have h1 : r_fl ≤ 5 / (16 * 11 * L_op * (C_f + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (le_div_iff₀ (by positivity)).mp h1
  have hda_le : |a₁ - a₂| ≤ 2 * C_f * r_fl := by
    have := abs_sub a₁ a₂; nlinarith only [this, ha₁_le, ha₂_le, hz₁.le, hz₂.le, hC_f]
  have hd1_lo : (5 / 6 : ℝ) * |a₁ - a₂| ≤ |deriv (fun b => g.hgt b z₂) a₁| := by
    by_cases heq : a₁ = a₂
    · simp [heq]
    · have hcd : ∀ t ∈ Icc (min a₁ a₂) (max a₁ a₂),
          HasDerivAt (fun b => deriv (fun s => g.hgt s z₂) b)
            (iteratedDeriv 2 (fun s => g.hgt s z₂) t) t := fun t ht => by
        have htA : |t| < fc.A_c := abs_lt.mpr
          ⟨by have h1 := (abs_lt.mp ha1A).1; have h2 := (abs_lt.mp ha2A).1; linarith [ht.1, lt_min h1 h2],
           by have h1 := (abs_lt.mp ha1A).2; have h2 := (abs_lt.mp ha2A).2; linarith [ht.2, max_lt h1 h2]⟩
        have hc := (ContDiffAt.comp (g := fun q : ℝ × X => g.hgt q.1 q.2) (f := fun s : ℝ => (s, z₂)) t
          (chart_hgt_contDiffAt fc n (by linarith only [htA, fc.hA_eq, fc.fb.hA₀_pos]) hz₂Z)
          (contDiffAt_id.prodMk contDiffAt_const)).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 5)
        have hc1 : ContDiffAt ℝ 1 (deriv (fun s => g.hgt s z₂)) t :=
          (hc.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
        exact (hc1.differentiableAt (by norm_num)).hasDerivAt
      have hlt : min a₁ a₂ < max a₁ a₂ := lt_of_le_of_ne min_le_max (by
        intro h; rcases le_total a₁ a₂ with h' | h'
        · rw [min_eq_left h', max_eq_right h'] at h; exact heq h
        · rw [min_eq_right h', max_eq_left h'] at h; exact heq h.symm)
      obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (deriv (fun s => g.hgt s z₂))
        (iteratedDeriv 2 (fun s => g.hgt s z₂)) hlt
        (fun t ht => (hcd t ht).continuousAt.continuousWithinAt)
        (fun t ht => hcd t (Ioo_subset_Icc_self ht))
      have hξA : |ξ| < fc.A_c := abs_lt.mpr
        ⟨by have h1 := (abs_lt.mp ha1A).1; have h2 := (abs_lt.mp ha2A).1; linarith [hξ.1, lt_min h1 h2],
         by have h1 := (abs_lt.mp ha1A).2; have h2 := (abs_lt.mp ha2A).2; linarith [hξ.2, max_lt h1 h2]⟩
      have hd2_lo : 5 / 6 ≤ iteratedDeriv 2 (fun s => g.hgt s z₂) ξ := (chart_hgt_d2 fc n hξA hz₂Z).1
      have hdiff_eq : |deriv (fun s => g.hgt s z₂) a₁| =
          |iteratedDeriv 2 (fun s => g.hgt s z₂) ξ| * |a₁ - a₂| := by
        have h1 : deriv (fun s => g.hgt s z₂) (max a₁ a₂) - deriv (fun s => g.hgt s z₂) (min a₁ a₂) =
            iteratedDeriv 2 (fun s => g.hgt s z₂) ξ * (max a₁ a₂ - min a₁ a₂) := by
          have := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hsl; linarith only [this]
        have h2 := congrArg abs h1
        rw [abs_mul, abs_of_pos (sub_pos.mpr hlt)] at h2
        rcases le_total a₁ a₂ with h' | h'
        · rw [min_eq_left h', max_eq_right h', hmc₂.2.1, zero_sub, abs_neg] at h2
          rwa [abs_of_nonpos (sub_nonpos.mpr h'), neg_sub]
        · rw [min_eq_right h', max_eq_left h', hmc₂.2.1, sub_zero] at h2
          rwa [abs_of_nonneg (sub_nonneg.mpr h')]
      rw [hdiff_eq, abs_of_nonneg (by linarith only [hd2_lo] : 0 ≤ iteratedDeriv 2 (fun s => g.hgt s z₂) ξ)]
      exact mul_le_mul_of_nonneg_right hd2_lo (abs_nonneg _)
  set v₁₁ := flat (g.hgt a₁ z₁) + z₁
  set v₁₂ := flat (g.hgt a₁ z₂) + z₂
  have hsp₁₁ := hmc₁.2.2.2 a₁ hmc₁.1
  have hsp₁₂ := hmc₂.2.2.2 a₁ hmc₁.1
  have hmin_diff : |g.hgt a₁ z₁ - g.hgt a₂ z₂| ≤ 2 * fc.fb.C_z * ‖z₁ - z₂‖ :=
    hgt_min_lipschitz fc n hz₁Z hz₂Z
  have hquad_12 : 0 ≤ g.hgt a₁ z₂ - g.hgt a₂ z₂ ∧ g.hgt a₁ z₂ - g.hgt a₂ z₂ ≤ (11 / 4 : ℝ) * (a₁ - a₂) ^ 2 := by
    have hq := chart_hgt_quad fc n hmc₁.1.le hz₂Z
    exact ⟨le_trans (by positivity) hq.1, hq.2⟩
  have hh12_diff : |g.hgt a₁ z₂ - g.hgt a₁ z₁| ≤ (11 / 4 : ℝ) * (a₁ - a₂) ^ 2 + 2 * fc.fb.C_z * ‖z₁ - z₂‖ := by
    have htri := abs_sub (g.hgt a₁ z₂ - g.hgt a₂ z₂) (g.hgt a₁ z₁ - g.hgt a₂ z₂)
    rw [sub_sub_sub_cancel_right, abs_of_nonneg hquad_12.1] at htri
    linarith only [htri, hquad_12.2, hmin_diff]
  have hv12_diff : ‖v₁₂ - v₁₁‖ ≤ (11 / 4 : ℝ) * (a₁ - a₂) ^ 2 + (2 * fc.fb.C_z + 1) * ‖z₁ - z₂‖ := by
    have heq : v₁₂ - v₁₁ = flat (g.hgt a₁ z₂ - g.hgt a₁ z₁) + (z₂ - z₁) := by
      ext j; simp only [v₁₂, v₁₁, lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply, flat_apply]
      by_cases hj : j = 0 <;> simp [hj]; ring
    rw [heq]
    have ht : ‖flat (g.hgt a₁ z₂ - g.hgt a₁ z₁) + (z₂ - z₁)‖ ≤
        |g.hgt a₁ z₂ - g.hgt a₁ z₁| + ‖z₁ - z₂‖ :=
      (norm_add_le _ _).trans_eq (by rw [FoldExit.Spectral.norm_flat, norm_sub_rev z₂ z₁])
    linarith only [ht, hh12_diff]
  have hmem_rm : ∀ (z : X), proj n z = z → avg z = 0 → ‖z‖ < r_fl →
      let v := flat (g.hgt a₁ z) + z
      |a₁| < r_min ∧ ‖v‖ < r_min ∧ ‖g.U a₁ v‖ < r_min := by
    intro z hzp hz0 hz v
    have hzZ : ‖z‖ < fc.Z_c := lt_of_lt_of_le hz ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have ha_rm : |a₁| < r_min := by
      have := gp.hC_v_pos
      nlinarith only [ha₁_le, hz₁, hC_f, hK_v, this, hr_rm, hr_fl]
    have hmin_z : |g.hgt (g.fold z) z| ≤ 2 * fc.fb.C_z * ‖z‖ := by
      have hm := hgt_min_lipschitz fc n hzZ (by rw [norm_zero]; exact fc.hZ_pos)
      rwa [hch.2.2.2.1, hch.2.2.2.2.1, sub_zero, sub_zero] at hm
    have hqz := (chart_hgt_quad fc n hmc₁.1.le hzZ).2
    have hqz0 := (chart_hgt_quad fc n hmc₁.1.le hzZ).1
    have hdif_z : |a₁ - g.fold z| ≤ 2 * C_f * r_fl := by
      have hfz : |g.fold z| ≤ C_f * ‖z‖ := chart_fold_norm_le fc n hzZ
      have h1 := mul_le_mul_of_nonneg_left hz₁.le hC_f.le
      have h2 := mul_le_mul_of_nonneg_left hz.le hC_f.le
      linarith only [abs_sub a₁ (g.fold z), ha₁_le, hfz, h1, h2]
    have hh_z : |g.hgt a₁ z| ≤ (2 * fc.fb.C_z + (11 / 4 : ℝ) * (2 * C_f) ^ 2) * r_fl := by
      have h0 : 0 ≤ g.hgt a₁ z - g.hgt (g.fold z) z := le_trans (by positivity) hqz0
      have hsq : (a₁ - g.fold z) ^ 2 ≤ (2 * C_f * r_fl) ^ 2 := by
        rw [← sq_abs (a₁ - g.fold z)]
        exact sq_le_sq' (by nlinarith only [abs_nonneg (a₁ - g.fold z), hC_f, hr_fl]) hdif_z
      have hsq1 : r_fl ^ 2 ≤ r_fl := by nlinarith only [hr_fl, hr1]
      have htri : |g.hgt a₁ z| ≤ |g.hgt (g.fold z) z| + (g.hgt a₁ z - g.hgt (g.fold z) z) := by
        have := abs_add_le (g.hgt (g.fold z) z) (g.hgt a₁ z - g.hgt (g.fold z) z)
        simpa [add_sub_cancel, abs_of_nonneg h0] using this
      have hCz := fc.fb.hC_z_pos
      have h2 : (11 / 4 : ℝ) * (2 * C_f * r_fl) ^ 2 = (11 / 4 : ℝ) * (2 * C_f) ^ 2 * r_fl ^ 2 := by ring
      nlinarith only [htri, hmin_z, hz.le, hqz, hsq, hsq1, h2, hCz, hC_f]
    have hv_rm : ‖v‖ < r_min := by
      have h1 : ‖v‖ ≤ |g.hgt a₁ z| + ‖z‖ := (norm_add_le _ _).trans_eq (by rw [FoldExit.Spectral.norm_flat])
      have hCv := gp.hC_v_pos
      have hKv : K_v * r_fl ≤ r_min := by
        have hK_le : K_v ≤ 2 * (C_f + K_v + gp.C_v + 1) := by linarith only [hC_f, hK_v, hCv]
        exact (mul_le_mul_of_nonneg_right hK_le hr_fl.le).trans (by linarith only [hr_rm])
      have hsum : (2 * fc.fb.C_z + (11 / 4 : ℝ) * (2 * C_f) ^ 2) * r_fl + r_fl = K_v * r_fl := by
        dsimp only [K_v]; ring
      linarith only [h1, hh_z, hz, hsum, hKv]
    have hU_rm : ‖g.U a₁ v‖ < r_min := by
      have hQv : Q v = z := by
        ext j; simp only [v, Q_apply, lp.coeFn_add, Pi.add_apply, flat_apply]
        by_cases hj : j = 0 <;> simp [hj, show z 0 = 0 from hz0]
      have hmc_z := hch.2.2.2.2.2.1 z hzp hz0 hzZ
      have hv_R : ‖v‖ < gp.R_g := lt_of_lt_of_le
        (by have h := (hmc_z.2.2.2 a₁ hmc₁.1).1.2.1; change ‖v‖ < fc.V_c at h; linarith only [h, fc.hV_eq, fc.fb.hV₀_pos] : ‖v‖ < fc.fb.V₀)
        (fc.fb.hV₀_le.trans gp.hV_le_R)
      have h1 : ‖g.U a₁ v‖ ≤ |a₁| + gp.C_v * ‖z‖ := by
        have hQvf : Q v = z := hQv
        have hv_R : ‖v‖ < gp.R_g := lt_of_lt_of_le
          (by have h := (hmc_z.2.2.2 a₁ hmc₁.1).1.2.1; change ‖v‖ < fc.V_c at h; linarith only [h, fc.hV_eq, fc.fb.hV₀_pos] : ‖v‖ < fc.fb.V₀)
          (fc.fb.hV₀_le.trans gp.hV_le_R)
        change ‖flat a₁ + graphFluct p fc.fb.hL gp n a₁ v‖ ≤ _
        exact (norm_add_le _ _).trans (by rw [FoldExit.Spectral.norm_flat]; exact add_le_add le_rfl (by rw [← hQvf]; exact norm_graphFluct_le_Q fc.fb.hL gp n a₁ hv_R))
      have := gp.hC_v_pos
      nlinarith only [h1, ha₁_le, hz₁, hz, hC_f, hK_v, this, hr_rm, hr_fl]
    exact ⟨ha_rm, hv_rm, hU_rm⟩
  obtain ⟨ha_rm, hv11_rm, hu11_rm⟩ := hmem_rm z₁ hzp₁ hz0₁ hz₁
  obtain ⟨_, hv12_rm, hu12_rm⟩ := hmem_rm z₂ hzp₂ hz0₂ hz₂
  have hsp12_b := _hsp_ball n (lt_of_lt_of_le ha_rm (min_le_left _ _)) (lt_of_lt_of_le ha_rm (min_le_left _ _))
    (lt_of_lt_of_le hv12_rm (min_le_left _ _)) (lt_of_lt_of_le hv12_rm (min_le_left _ _))
    (lt_of_lt_of_le hu12_rm (min_le_left _ _)) (lt_of_lt_of_le hu12_rm (min_le_left _ _))
    hsp₁₂.2.1 hsp₁₂.2.1
  have hAa_diff : |deriv (fun b => speed p n g b v₁₂) a₁ - deriv (fun b => speed p n g b v₁₁) a₁| ≤
      L_op * ‖v₁₂ - v₁₁‖ := by
    have h := (hop n (lt_of_lt_of_le ha_rm (min_le_right _ _)) (lt_of_lt_of_le ha_rm (min_le_right _ _))
      (lt_of_lt_of_le hv12_rm (min_le_right _ _)) (lt_of_lt_of_le hv11_rm (min_le_right _ _))
      (lt_of_lt_of_le hu12_rm (min_le_right _ _)) (lt_of_lt_of_le hu11_rm (min_le_right _ _))).2.2.2 hsp₁₂.2.1 hsp₁₁.2.1
    simpa only [sub_self, abs_zero, zero_add] using h.2
  have hAa11_0 : deriv (fun b => speed p n g b v₁₁) a₁ = 0 := by
    have hQ11 : Q v₁₁ = z₁ := by
      ext j; simp only [v₁₁, Q_apply, lp.coeFn_add, Pi.add_apply, flat_apply]
      by_cases hj : j = 0 <;> simp [hj, show z₁ 0 = 0 from hz0₁]
    rw [speed_deriv_a_eq fc n hmc₁.1 hsp₁₁.1 hsp₁₁.2.1, hQ11, hmc₁.2.1, mul_zero]
  have hd1_hi : |deriv (fun b => g.hgt b z₂) a₁| ≤ (4 / 3 : ℝ) * (L_op * ‖v₁₂ - v₁₁‖) := by
    have hQ12 : Q v₁₂ = z₂ := by
      ext j; simp only [v₁₂, Q_apply, lp.coeFn_add, Pi.add_apply, flat_apply]
      by_cases hj : j = 0 <;> simp [hj, show z₂ 0 = 0 from hz0₂]
    have hspd := speed_deriv_a_eq fc n hmc₁.1 hsp₁₂.1 hsp₁₂.2.1
    rw [hQ12] at hspd
    have hα_lo : 3 / 4 ≤ -fderiv ℝ (speed p n g a₁) v₁₂ (flat 1) := by
      linarith only [(abs_le.mp hsp12_b.1).2]
    have hmul : (3 / 4 : ℝ) * |deriv (fun b => g.hgt b z₂) a₁| ≤ |deriv (fun b => speed p n g b v₁₂) a₁| := by
      rw [hspd, abs_mul, abs_of_pos (by linarith only [hα_lo] : 0 < -fderiv ℝ (speed p n g a₁) v₁₂ (flat 1))]
      exact mul_le_mul_of_nonneg_right hα_lo (abs_nonneg _)
    rw [hAa11_0, sub_zero] at hAa_diff
    linarith only [hmul, hAa_diff]
  have habs_term : (4 / 3 : ℝ) * L_op * ((11 / 4 : ℝ) * (a₁ - a₂) ^ 2) ≤ (5 / 12 : ℝ) * |a₁ - a₂| := by
    have hsq : (a₁ - a₂) ^ 2 ≤ (2 * C_f * r_fl) * |a₁ - a₂| := by
      rw [← sq_abs (a₁ - a₂), sq]; exact mul_le_mul_of_nonneg_right hda_le (abs_nonneg _)
    have hcoef : (4 / 3 : ℝ) * L_op * (11 / 4 : ℝ) * (2 * C_f * r_fl) ≤ 5 / 12 := by
      have : r_fl * (16 * 11 * L_op * C_f) ≤ r_fl * (16 * 11 * L_op * (C_f + 1)) := by nlinarith only [hr_fl, hL_op]
      nlinarith only [this, hr_abs]
    calc (4 / 3 : ℝ) * L_op * ((11 / 4 : ℝ) * (a₁ - a₂) ^ 2)
        ≤ (4 / 3 : ℝ) * L_op * ((11 / 4 : ℝ) * ((2 * C_f * r_fl) * |a₁ - a₂|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by positivity)
      _ = ((4 / 3 : ℝ) * L_op * (11 / 4 : ℝ) * (2 * C_f * r_fl)) * |a₁ - a₂| := by ring
      _ ≤ (5 / 12 : ℝ) * |a₁ - a₂| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
  have hcomb : (5 / 12 : ℝ) * |a₁ - a₂| ≤ (4 / 3 : ℝ) * L_op * (2 * fc.fb.C_z + 1) * ‖z₁ - z₂‖ := by
    have hv' := mul_le_mul_of_nonneg_left hv12_diff (by positivity : 0 ≤ (4 / 3 : ℝ) * L_op)
    linarith only [hd1_lo, hd1_hi, hv', habs_term]
  dsimp only [L_fl]; linarith only [hcomb]

/-! ### 3. Strong endpoint regularity and linear height decay along the reduced path -/

/-- For a reduced contact path inside a small rank-uniform ball, `StrongMild` with `α = 1 / 4`
gives a uniformly bounded left derivative `V_red θ` on `[b / 4, r_orb.T]` with
`‖invQCLM p (V_red θ - r_orb.V)‖ ≤ C_invQ * √r`, `d_* ∈ [1/2, 11/6]`, and
`|g.height (r_orb.path θ) - d_* * r| ≤ C_h * r^(3/2)`. -/
theorem reduced_path_strong_and_height {p : Model} (ip : IncomingParams p) (ha : admissible p) :
    ∃ r_root > (0 : ℝ), r_root ≤ min ip.rp.V_red (min ip.rp.Z_red (min ip.rp.A_red ip.R_inc)) ∧
    ∃ b_root > (0 : ℝ), b_root ≤ ip.rp.b_max ∧
      ∀ b ∈ Ioo 0 b_root,
        ∃ M_Vred > (0 : ℝ), ∃ C_invQ > (0 : ℝ), ∃ C_h > (0 : ℝ),
          ∀ (n : ℕ) {v₀ : X} {r_orb : Contact},
            let g := buildChart ip.rp.fc n
            reduced p n g r_orb v₀ →
            b / 2 ≤ r_orb.T → r_orb.T ≤ 2 * b →
            ‖v₀‖ < ip.rp.V_red →
            (∀ θ ∈ Icc 0 r_orb.T,
              onLower p n g (r_orb.path θ) ∧
              ‖r_orb.path θ‖ < r_root ∧
              ‖Q (r_orb.path θ)‖ < r_root ∧
              |g.low (r_orb.path θ)| < r_root) →
            proj n r_orb.V = r_orb.V →
            let α := -fderiv ℝ (speed p n g (critical g r_orb)) r_orb.v (flat 1)
            let dStar := ν p n g r_orb / α
            α ∈ Icc (3 / 4 : ℝ) (5 / 4) ∧
            dStar ∈ Icc (1 / 2 : ℝ) (11 / 6) ∧
            ∃ V_red : ℝ → X,
              V_red r_orb.T = r_orb.V ∧
              (∀ θ ∈ Icc (b / 4) r_orb.T,
                let r := r_orb.T - θ
                proj n (V_red θ) = V_red θ ∧
                lap p (r_orb.path θ) (V_red θ - slow p n g (r_orb.path θ)) ∧
                HasDerivWithinAt r_orb.path (V_red θ) (Iic θ) θ ∧
                ‖V_red θ‖ ≤ M_Vred ∧
                ‖r_orb.path θ - r_orb.v‖ ≤ M_Vred * r ∧
                ‖invQCLM p (V_red θ - r_orb.V)‖ ≤ C_invQ * Real.sqrt r ∧
                |g.height (r_orb.path θ) - dStar * r| ≤ C_h * r ^ (3 / 2 : ℝ) ∧
                (1 / 4 : ℝ) * r ≤ g.height (r_orb.path θ) ∧
                g.height (r_orb.path θ) ≤ 2 * r) := by
  let rp := ip.rp; let fc := rp.fc; let gp := fc.fb.gp
  obtain ⟨r_s, hr_s, _, L_s, hL_s, _M_fv, _hM_fv, M_Av, hM_Av, L_Av, hL_Av, hsp_ball⟩ :=
    exists_speed_v1_ball ip ha
  obtain ⟨r_fl, hr_fl, _, L_fl, hL_fl, hfl_lip⟩ := chart_fold_lip_ball ip ha
  let C_f := rp.C_f
  have hC_f : 0 < C_f := by
    dsimp only [C_f]; rw [rp.hC_f_eq]; have := fc.fb.hC_a0_pos; have := fc.fb.hC_z_pos; positivity
  let r_root := min (min rp.V_red (min rp.Z_red (min rp.A_red ip.R_inc)))
    (min (min r_fl (r_s / (1 + C_f + 2 * fc.fb.C_z + gp.C_v + 2)))
      (min (1 / (8 * (M_Av * (1 + rp.L_S) + 1))) (1 / (2 * rp.L_S + 2))))
  have hr_root : 0 < r_root := by
    have := rp.hV_red_pos; have := rp.hZ_red_pos; have := rp.hA_red_pos; have := ip.hR_inc_pos
    have := gp.hC_v_pos; have := fc.fb.hC_z_pos
    have : 0 < rp.L_S := by rw [rp.hL_S_eq]; have := rp.hL_G_ge; positivity
    positivity
  have hrr_V : r_root ≤ rp.V_red := (min_le_left _ _).trans (min_le_left _ _)
  have hrr_Z : r_root ≤ rp.Z_red := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrr_A : r_root ≤ rp.A_red :=
    (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrr_fl : r_root ≤ r_fl := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrr_s : r_root * (1 + C_f + 2 * fc.fb.C_z + gp.C_v + 2) ≤ r_s := by
    have h1 : r_root ≤ r_s / (1 + C_f + 2 * fc.fb.C_z + gp.C_v + 2) :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    exact (le_div_iff₀ (by have := gp.hC_v_pos; have := fc.fb.hC_z_pos; positivity)).mp h1
  have hrr_Av : r_root * (8 * (M_Av * (1 + rp.L_S) + 1)) ≤ 1 := by
    have h1 : r_root ≤ 1 / (8 * (M_Av * (1 + rp.L_S) + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hLS : 0 < rp.L_S := by rw [rp.hL_S_eq]; have := rp.hL_G_ge; have := gp.hC_v_pos; positivity
    exact (le_div_iff₀ (by positivity)).mp h1
  have hrr_LS : r_root * (2 * rp.L_S + 2) ≤ 1 := by
    have h1 : r_root ≤ 1 / (2 * rp.L_S + 2) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hLS : 0 < rp.L_S := by rw [rp.hL_S_eq]; have := rp.hL_G_ge; have := gp.hC_v_pos; positivity
    exact (le_div_iff₀ (by positivity)).mp h1
  let K_af : ℝ := L_fl + 2 * fc.fb.C_z + 1
  have hK_af : 0 < K_af := by have := fc.fb.hC_z_pos; positivity
  refine ⟨r_root, hr_root, min_le_left _ _, rp.b_max, rp.hb_max_pos, le_rfl, ?_⟩
  intro b hb
  have hb_pos : 0 < b := hb.1
  let M_slow : ℝ := 2
  let C_path : ℝ := (Real.sqrt (b / 8))⁻¹ * rp.V_red + 3 * M_slow * Real.sqrt (2 * b) + 1
  have hC_path : 0 < C_path := by have := rp.hV_red_pos; positivity
  let C_sh : ℝ := rp.C_slow_H * Real.sqrt C_path
  have hC_sh : 0 < C_sh := by
    have h1 : 0 < rp.C_slow_H := by
      rw [rp.hC_slow_H_eq]; have := rp.hL_G_ge; have := gp.hC_v_pos; have := fc.fb.hC_z_pos; positivity
    positivity
  let M_Vred : ℝ := (b / 8)⁻¹ * r_root + 4 * C_sh * (2 * b) ^ (1 / 4 : ℝ) + M_slow + 1
  have hM_Vred : 0 < M_Vred := by positivity
  let C_invQ : ℝ := M_Vred * Real.sqrt (2 * b) + rp.C_slow_H * Real.sqrt M_Vred
  have hC_invQ : 0 < C_invQ := by
    have h1 : 0 < rp.C_slow_H := by
      rw [rp.hC_slow_H_eq]; have := rp.hL_G_ge; have := gp.hC_v_pos; have := fc.fb.hC_z_pos; positivity
    positivity
  let C_h : ℝ := (4 / 3 : ℝ) * (M_Av * C_invQ +
      L_Av * (K_af + 1) * M_Vred * Real.sqrt (2 * b) * M_Vred +
      (4 / 3 : ℝ) * (M_Av * M_Vred) * L_s * (K_af + 1) * M_Vred * Real.sqrt (2 * b)) + 1
  have hC_h : 0 < C_h := by positivity
  refine ⟨M_Vred, hM_Vred, C_invQ, hC_invQ, C_h, hC_h, ?_⟩
  intro n v₀ r_orb g hred hTb_lo hTb_hi _hv0 hbox hVp
  have hLS_pos : 0 < rp.L_S := by rw [rp.hL_S_eq]; have := rp.hL_G_ge; have := gp.hC_v_pos; positivity
  have hT_pos : 0 < r_orb.T := hred.1
  have hCH_pos : 0 < rp.C_slow_H := by
    rw [rp.hC_slow_H_eq]; have := rp.hL_G_ge; have := gp.hC_v_pos; have := fc.fb.hC_z_pos; positivity
  have hQp_fn : ∀ v : X, proj n v = v → proj n (Q v) = Q v := fun v hvp => by
    ext j; simp only [proj_apply, Q_apply]
    by_cases hj : j = 0
    · simp [hj]
    · by_cases hm : n = 0 ∨ j < n
      · simp [hm, hj]
      · have h0 : v j = 0 := by rw [← hvp, proj_apply, ite_eq_right hm]
        simp [hm, hj, h0]
  have hfold_spec_pt : ∀ v : X, proj n v = v → ‖v‖ < r_root → ‖Q v‖ < r_root →
      let a_f := g.fold (Q v)
      let vf := flat (g.hgt a_f (Q v)) + Q v
      inside n g vf ∧ |a_f| < r_s ∧ ‖vf‖ < r_s ∧ ‖g.U a_f vf‖ < r_s ∧ speed p n g a_f vf = 0 := by
    intro v hvp hvn hQn a_f vf
    have hQp := hQp_fn v hvp
    have hQ0 : avg (Q v) = 0 := by simp [Q, avg, flat_apply]
    have hQZ : ‖Q v‖ < fc.Z_c := lt_of_lt_of_le (lt_of_lt_of_le hQn hrr_Z) rp.hZ_red_le_Zc
    obtain ⟨hvf_in, _, hsp_f, _, _⟩ := fold_point_spec fc n hQp hQ0 hQZ
    have haf_le : |a_f| ≤ C_f * ‖Q v‖ := by
      have := chart_fold_norm_le fc n hQZ; rwa [← rp.hC_f_eq] at this
    have haf_s : |a_f| < r_s := by
      have := gp.hC_v_pos; have := fc.fb.hC_z_pos
      have h1 : C_f * r_root ≤ r_root * (1 + C_f + 2 * fc.fb.C_z + gp.C_v + 2) := by
        nlinarith only [hr_root, hC_f, this, ‹0 < gp.C_v›]
      nlinarith only [haf_le, hQn, hC_f, h1, hrr_s]
    have hvf_le : ‖vf‖ ≤ ‖v‖ + (2 * fc.fb.C_z + 1) * ‖Q v‖ := by
      have hmin : |g.hgt a_f (Q v)| ≤ 2 * fc.fb.C_z * ‖Q v‖ := by
        have hch := chartOK_buildChart fc n (B := ⟨0, 0, 0, 0⟩) (by simpa using fc.hA_pos) fc.hV_pos
        have hm := hgt_min_lipschitz fc n hQZ (by rw [norm_zero]; exact fc.hZ_pos)
        rwa [hch.2.2.2.1, hch.2.2.2.2.1, sub_zero, sub_zero] at hm
      have h1 : ‖vf‖ ≤ |g.hgt a_f (Q v)| + ‖Q v‖ :=
        (norm_add_le _ _).trans_eq (by rw [FoldExit.Spectral.norm_flat])
      have h2 : ‖Q v‖ ≤ ‖v‖ := norm_Q_le v
      -- Wait: bound `‖vf‖ ≤ (2 * C_z + 1) * ‖Q v‖` directly!
      nlinarith only [h1, hmin, norm_nonneg v, norm_nonneg (Q v)]
    have hvf_s : ‖vf‖ < r_s := by
      have hCz := fc.fb.hC_z_pos; have hCv := gp.hC_v_pos
      have h1 : (2 * fc.fb.C_z + 2) * r_root ≤ r_root * (1 + C_f + 2 * fc.fb.C_z + gp.C_v + 2) := by
        nlinarith only [hr_root, hC_f, hCz, hCv]
      nlinarith only [hvf_le, hvn, hQn, hCz, h1, hrr_s]
    have hU_s : ‖g.U a_f vf‖ < r_s := by
      have h1 : ‖g.U a_f vf‖ ≤ |a_f| + gp.C_v * ‖Q v‖ := by
        have hQvf : Q vf = Q v := by
          ext j; simp only [vf, Q_apply, lp.coeFn_add, Pi.add_apply, flat_apply]
          by_cases hj : j = 0 <;> simp [hj]
        have hv_R : ‖vf‖ < gp.R_g := lt_of_lt_of_le (by have h := hvf_in.2.1; change ‖vf‖ < fc.V_c at h; linarith only [h, fc.hV_eq, fc.fb.hV₀_pos] : ‖vf‖ < fc.fb.V₀) (fc.fb.hV₀_le.trans gp.hV_le_R)
        change ‖flat a_f + graphFluct p fc.fb.hL gp n a_f vf‖ ≤ _
        exact (norm_add_le _ _).trans (by rw [FoldExit.Spectral.norm_flat]; exact add_le_add le_rfl (by rw [← hQvf]; exact norm_graphFluct_le_Q fc.fb.hL gp n a_f hv_R))
      have hCz := fc.fb.hC_z_pos; have hCv := gp.hC_v_pos
      have h2 : (C_f + gp.C_v) * r_root < r_s := by
        nlinarith only [hr_root, hC_f, hCz, hCv, hrr_s]
      have h1a := mul_le_mul_of_nonneg_left hQn.le hC_f.le
      have h1b := mul_le_mul_of_nonneg_left hQn.le hCv.le
      linarith only [h1, haf_le, h1a, h1b, h2]
    exact ⟨hvf_in, haf_s, hvf_s, hU_s, hsp_f⟩
  have hslow_bd : ∀ θ ∈ Icc 0 r_orb.T, ‖slow p n g (r_orb.path θ)‖ ≤ M_slow := fun θ hθ => by
    obtain ⟨_, hvn, hQn, han⟩ := hbox θ hθ
    have hs := (norm_Q_slow_le rp n (lt_of_lt_of_le hvn hrr_V) (lt_of_lt_of_le hQn hrr_Z) (lt_of_lt_of_le han hrr_A)).2
    have h1 : rp.L_S * ‖Q (r_orb.path θ)‖ ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_left hQn.le hLS_pos.le
      nlinarith only [h2, hr_root, hrr_LS, hLS_pos]
    dsimp only [M_slow]; linarith only [hs, h1]
  have hslow_c : ContinuousOn (fun θ => slow p n g (r_orb.path θ)) (Icc 0 r_orb.T) := by
    intro θ hθ
    obtain ⟨hon_θ, hvn, hQn, han⟩ := hbox θ hθ
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hpath_d⟩ := Metric.continuousWithinAt_iff.mp (hred.2.1.2.1 θ hθ)
      ((ε / (2 * rp.C_slow_H)) ^ 2) (by positivity)
    refine ⟨δ, hδ, fun t ht htd => ?_⟩
    have hhd := slow_holder_half rp n (hbox t ht).1 hon_θ
      (lt_of_lt_of_le (hbox t ht).2.1 hrr_V) (lt_of_lt_of_le hvn hrr_V)
      (lt_of_lt_of_le (hbox t ht).2.2.1 hrr_Z) (lt_of_lt_of_le hQn hrr_Z)
      (lt_of_lt_of_le (hbox t ht).2.2.2 hrr_A) (lt_of_lt_of_le han hrr_A)
    rw [dist_eq_norm]
    have hpd : ‖r_orb.path t - r_orb.path θ‖ < (ε / (2 * rp.C_slow_H)) ^ 2 := by
      rw [← dist_eq_norm]; exact hpath_d ht htd
    have hsq : Real.sqrt ‖r_orb.path t - r_orb.path θ‖ < ε / (2 * rp.C_slow_H) :=
      (Real.sqrt_lt_sqrt (norm_nonneg _) hpd).trans_eq (Real.sqrt_sq (by positivity))
    have hlt := mul_lt_mul_of_pos_left hsq hCH_pos
    rw [show rp.C_slow_H * (ε / (2 * rp.C_slow_H)) = ε / 2 by field_simp [hCH_pos.ne']] at hlt
    linarith only [hhd, hlt, hε]
  have hm_ico : mild p n 1 0 (Ico 0 r_orb.T) (proj n v₀) (fun t => slow p n g (r_orb.path t)) r_orb.path :=
    mild_mono hred.2.1 Ico_subset_Icc_self
  have hpath_hol : ∀ t₁ ∈ Ico (b / 8) r_orb.T, ∀ t₂ ∈ Ico (b / 8) r_orb.T, t₁ ≤ t₂ →
      ‖r_orb.path t₂ - r_orb.path t₁‖ ≤ C_path * Real.sqrt (t₂ - t₁) := by
    have hraw := mild_holder_half_explicit one_pos (by positivity : (0 : ℝ) < b / 8)
      (by linarith only [hTb_lo, hb_pos] : b / 8 ≤ r_orb.T) (by norm_num : (0 : ℝ) ≤ M_slow)
      hm_ico (hslow_c.mono Ico_subset_Icc_self) (fun r hr => hslow_bd r (Ico_subset_Icc_self hr))
    intro t₁ ht₁ t₂ ht₂ h12
    have h1 := hraw t₁ ht₁ t₂ ht₂ h12
    have hv0_le : ‖proj n v₀‖ ≤ rp.V_red := (norm_proj_le n v₀).trans _hv0.le
    have hC_le : (Real.sqrt (b / 8 - 0))⁻¹ * ‖proj n v₀‖ + 3 * M_slow * Real.sqrt (r_orb.T - 0) + 1 ≤ C_path := by
      simp only [sub_zero]; dsimp only [C_path]
      linarith only [mul_le_mul_of_nonneg_left hv0_le (inv_nonneg.mpr (Real.sqrt_nonneg (b / 8))),
        Real.sqrt_le_sqrt hTb_hi]
    exact h1.trans (mul_le_mul_of_nonneg_right hC_le (Real.sqrt_nonneg _))
  have hpath_hol_cc : ∀ t₁ ∈ Icc (b / 8) r_orb.T, ∀ t₂ ∈ Icc (b / 8) r_orb.T, t₁ ≤ t₂ →
      ‖r_orb.path t₂ - r_orb.path t₁‖ ≤ C_path * Real.sqrt (t₂ - t₁) := by
    intro t₁ ht₁ t₂ ht₂ h12
    by_cases h2 : t₂ < r_orb.T
    · exact hpath_hol t₁ ⟨ht₁.1, lt_of_le_of_lt h12 h2⟩ t₂ ⟨ht₂.1, h2⟩ h12
    · have ht2_eq : t₂ = r_orb.T := le_antisymm ht₂.2 (not_lt.mp h2); subst ht2_eq
      by_cases h1 : t₁ = r_orb.T
      · subst h1; simp
      · have ht1_lt : t₁ < r_orb.T := lt_of_le_of_ne ht₁.2 h1
        have hLHS : Tendsto (fun s => ‖r_orb.path s - r_orb.path t₁‖) (𝓝[<] r_orb.T)
            (𝓝 ‖r_orb.path r_orb.T - r_orb.path t₁‖) := by
          have hc : Tendsto r_orb.path (𝓝[<] r_orb.T) (𝓝 (r_orb.path r_orb.T)) :=
            (hred.2.1.2.1 r_orb.T ⟨hT_pos.le, le_rfl⟩).tendsto.mono_left
              (nhdsWithin_le_iff.mpr (by
                filter_upwards [Ioo_mem_nhdsLT hT_pos] with s hs; exact ⟨hs.1.le, hs.2.le⟩))
          exact (hc.sub_const _).norm
        have hRHS : Tendsto (fun s => C_path * Real.sqrt (s - t₁)) (𝓝[<] r_orb.T)
            (𝓝 (C_path * Real.sqrt (r_orb.T - t₁))) :=
          ((continuousAt_id.sub continuousAt_const).sqrt.const_mul C_path).tendsto.mono_left nhdsWithin_le_nhds
        refine le_of_tendsto_of_tendsto hLHS hRHS ?_
        filter_upwards [Ioo_mem_nhdsLT ht1_lt] with s hs
        exact hpath_hol t₁ ⟨ht₁.1, ht1_lt⟩ s ⟨ht₁.1.trans hs.1.le, hs.2⟩ hs.1.le
  have hV_ex : ∀ θ ∈ Icc (b / 4) r_orb.T, ∃ V : X,
      proj n V = V ∧ lap p (r_orb.path θ) (V - slow p n g (r_orb.path θ)) ∧
      HasDerivWithinAt r_orb.path V (Iic θ) θ ∧ ‖V‖ ≤ M_Vred := by
    intro θ hθ
    have hsθ : b / 8 < θ := by linarith only [hθ.1, hb_pos]
    have hm_sub : mild p n 1 (b / 8) (Icc (b / 8) θ) (r_orb.path (b / 8))
        (fun r => slow p n g (r_orb.path r)) r_orb.path :=
      mild_restrict_right zero_le_one (by positivity : (0 : ℝ) ≤ b / 8) hsθ.le
        (mild_mono hred.2.1 (Icc_subset_Icc_right hθ.2))
    have hslow_h : ∀ r ∈ Icc (b / 8) θ,
        ‖slow p n g (r_orb.path r) - slow p n g (r_orb.path θ)‖ ≤ C_sh * (θ - r) ^ (1 / 4 : ℝ) := by
      intro r hr
      have hrT : r ∈ Icc 0 r_orb.T := ⟨by linarith only [hr.1, hb_pos], hr.2.trans hθ.2⟩
      have hθT : θ ∈ Icc 0 r_orb.T := ⟨by linarith only [hθ.1, hb_pos], hθ.2⟩
      have h1 := slow_holder_half rp n (hbox r hrT).1 (hbox θ hθT).1
        (lt_of_lt_of_le (hbox r hrT).2.1 hrr_V) (lt_of_lt_of_le (hbox θ hθT).2.1 hrr_V)
        (lt_of_lt_of_le (hbox r hrT).2.2.1 hrr_Z) (lt_of_lt_of_le (hbox θ hθT).2.2.1 hrr_Z)
        (lt_of_lt_of_le (hbox r hrT).2.2.2 hrr_A) (lt_of_lt_of_le (hbox θ hθT).2.2.2 hrr_A)
      have h2 := hpath_hol_cc r ⟨hr.1, hr.2.trans hθ.2⟩ θ ⟨hsθ.le, hθ.2⟩ hr.2
      have hsq : Real.sqrt ‖r_orb.path r - r_orb.path θ‖ ≤ Real.sqrt C_path * (θ - r) ^ (1 / 4 : ℝ) := by
        have h2' : ‖r_orb.path r - r_orb.path θ‖ ≤ C_path * Real.sqrt (θ - r) := by
          rwa [norm_sub_rev]
        calc Real.sqrt ‖r_orb.path r - r_orb.path θ‖
            ≤ Real.sqrt (C_path * Real.sqrt (θ - r)) := Real.sqrt_le_sqrt h2'
          _ = Real.sqrt C_path * Real.sqrt (Real.sqrt (θ - r)) := Real.sqrt_mul hC_path.le _
          _ = Real.sqrt C_path * (θ - r) ^ (1 / 4 : ℝ) := by
              congr 1; rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (sub_nonneg.mpr hr.2)]
              norm_num
      exact h1.trans ((mul_le_mul_of_nonneg_left hsq hCH_pos.le).trans_eq (by dsimp only [C_sh]; ring))
    obtain ⟨hii, hlap_θ, hderiv_θ⟩ := mild_lap_and_deriv_of_holder one_pos hsθ
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1) hC_sh.le hm_sub
      (hslow_c.mono (Icc_subset_Icc (by linarith only [hb_pos]) hθ.2)) hslow_h
    set V := (1 : ℝ) • lapHeat p 1 (θ - b / 8) (r_orb.path (b / 8)) +
      (1 : ℝ) • (∫ r in (b / 8)..θ, lapHeat p 1 (θ - r) (slow p n g (r_orb.path r) - slow p n g (r_orb.path θ))) +
      heat p (1 * (θ - b / 8)) (slow p n g (r_orb.path θ))
    have hV_proj : proj n V = V := by
      have hp_lh : ∀ (s : ℝ) (u : X), proj n u = u → projCLM n (lapHeat p 1 s u) = lapHeat p 1 s u := by
        intro s u hu; by_cases hs0 : 0 < s
        · rw [projCLM_eq_proj]; ext j; rw [proj_apply]
          by_cases hm : n = 0 ∨ j < n
          · simp [hm]
          · simp only [hm, ↓reduceIte, lapHeat_apply (show 0 < (1 : ℝ) * s by linarith only [hs0])]
            have : u j = 0 := by rw [← hu, proj_apply, ite_eq_right hm]
            simp [this]
        · have hle : s ≤ 0 := not_lt.mp hs0
          have h0 : lapHeat p 1 s u = 0 := by
            ext j; dsimp only [lapHeat]
            simp only [show ¬(0 < (1 : ℝ) * s) by linarith only [hle], ↓reduceDIte]; rfl
          rw [h0, map_zero]
      have hpr_b8 : proj n (r_orb.path (b / 8)) = r_orb.path (b / 8) :=
        (hbox (b / 8) ⟨by positivity, by linarith only [hsθ, hθ.2]⟩).1.1.1
      have hpr_sl : ∀ r, proj n (slow p n g (r_orb.path r)) = slow p n g (r_orb.path r) :=
        fun r => by
          ext j
          by_cases hm : n = 0 ∨ j < n
          · simp [slow, G, proj_apply, hm]
          · have hj0 : j ≠ 0 := by rintro rfl; exact hm (Nat.eq_zero_or_pos n)
            simp [slow, G, proj_apply, flat_apply, hm, hj0]
      dsimp only [V]; rw [one_smul, one_smul, one_mul, ← projCLM_eq_proj, map_add, map_add]
      have ht1 := hp_lh (θ - b / 8) (r_orb.path (b / 8)) hpr_b8
      have ht3 : projCLM n (heat p (θ - b / 8) (slow p n g (r_orb.path θ))) =
          heat p (θ - b / 8) (slow p n g (r_orb.path θ)) := by
        rw [projCLM_eq_proj, ← heat_proj_comm p n (sub_nonneg.mpr hsθ.le), hpr_sl θ]
      have ht2 : projCLM n (∫ r in (b / 8)..θ, lapHeat p 1 (θ - r) (slow p n g (r_orb.path r) - slow p n g (r_orb.path θ))) =
          ∫ r in (b / 8)..θ, lapHeat p 1 (θ - r) (slow p n g (r_orb.path r) - slow p n g (r_orb.path θ)) := by
        rw [← (projCLM n).intervalIntegral_comp_comm hii]
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => ?_)
        rw [uIoc_of_le hsθ.le] at hr
        exact hp_lh (θ - r) _ (by rw [← projCLM_eq_proj, map_sub, projCLM_eq_proj, projCLM_eq_proj, hpr_sl r, hpr_sl θ])
      rw [ht1, ht2, ht3]
    have hV_bd : ‖V‖ ≤ M_Vred := by
      have hts : b / 8 ≤ θ - b / 8 := by linarith only [hθ.1]
      have h1 : ‖lapHeat p 1 (θ - b / 8) (r_orb.path (b / 8))‖ ≤ (b / 8)⁻¹ * r_root :=
        (norm_lapHeat_apply_le (by linarith only [hsθ]) _).trans (mul_le_mul
          (inv_anti₀ (by positivity) (by linarith only [hts]))
          (hbox (b / 8) ⟨by positivity, by linarith only [hsθ, hθ.2]⟩).2.1.le
          (norm_nonneg _) (by positivity))
      have h2 : ‖∫ r in (b / 8)..θ, lapHeat p 1 (θ - r) (slow p n g (r_orb.path r) - slow p n g (r_orb.path θ))‖ ≤
          4 * C_sh * (2 * b) ^ (1 / 4 : ℝ) := by
        have hint : ‖∫ r in (b / 8)..θ, lapHeat p 1 (θ - r) (slow p n g (r_orb.path r) - slow p n g (r_orb.path θ))‖ ≤
            ∫ r in (b / 8)..θ, C_sh * (θ - r) ^ ((1 / 4 : ℝ) - 1) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hsθ.le (ae_of_all _ fun r hr => ?_) ?_
          · by_cases hre : r = θ
            · subst hre
              have h0 : lapHeat p 1 (r - r) (slow p n g (r_orb.path r) - slow p n g (r_orb.path r)) = 0 := by
                ext j; dsimp only [lapHeat]
                simp only [show ¬(0 < (1 : ℝ) * (r - r)) by norm_num, ↓reduceDIte]; rfl
              rw [h0, norm_zero, sub_self, Real.zero_rpow (by norm_num), mul_zero]
            · have hpos : 0 < θ - r := sub_pos.mpr (lt_of_le_of_ne hr.2 hre)
              calc _ ≤ (1 * (θ - r))⁻¹ * ‖slow p n g (r_orb.path r) - slow p n g (r_orb.path θ)‖ :=
                    norm_lapHeat_apply_le (by simpa using hpos) _
                _ ≤ (θ - r)⁻¹ * (C_sh * (θ - r) ^ (1 / 4 : ℝ)) := by
                    rw [one_mul]; exact mul_le_mul_of_nonneg_left (hslow_h r ⟨hr.1.le, hr.2⟩) (inv_nonneg.mpr hpos.le)
                _ = C_sh * (θ - r) ^ ((1 / 4 : ℝ) - 1) := by
                    rw [Real.rpow_sub hpos, Real.rpow_one, div_eq_mul_inv]; ring
          · have h := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := θ - b / 8)
              (r := (1 / 4 : ℝ) - 1) (by norm_num)).comp_sub_left θ
            rw [show θ - 0 = θ by ring, show θ - (θ - b / 8) = b / 8 by ring] at h
            exact h.symm.const_mul C_sh
        have heval : ∫ r in (b / 8)..θ, C_sh * (θ - r) ^ ((1 / 4 : ℝ) - 1) =
            4 * C_sh * (θ - b / 8) ^ (1 / 4 : ℝ) := by
          rw [intervalIntegral.integral_const_mul]
          have h := intervalIntegral.integral_comp_sub_left (fun x => x ^ ((1 / 4 : ℝ) - 1)) θ (a := b / 8) (b := θ)
          rw [h, sub_self, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < (1 / 4 : ℝ) - 1)),
            Real.zero_rpow (by norm_num)]; norm_num; ring
        exact hint.trans (heval ▸ mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sub_nonneg.mpr hsθ.le) (by linarith only [hθ.2, hTb_hi, hb_pos]) (by norm_num))
          (by positivity))
      have h3 : ‖heat p (1 * (θ - b / 8)) (slow p n g (r_orb.path θ))‖ ≤ M_slow :=
        (norm_heat_le p (by linarith only [hsθ]) _).trans (hslow_bd θ ⟨by linarith only [hθ.1, hb_pos], hθ.2⟩)
      dsimp only [V, M_Vred]; rw [one_smul, one_smul]
      have htri := (norm_add_le (lapHeat p 1 (θ - b / 8) (r_orb.path (b / 8)) +
          ∫ r in (b / 8)..θ, lapHeat p 1 (θ - r) (slow p n g (r_orb.path r) - slow p n g (r_orb.path θ)))
        (heat p (1 * (θ - b / 8)) (slow p n g (r_orb.path θ)))).trans (add_le_add (norm_add_le _ _) le_rfl)
      linarith only [htri, h1, h2, h3]
    exact ⟨V, hV_proj, by simpa only [inv_one, one_smul] using hlap_θ, hderiv_θ, hV_bd⟩
  choose V_raw hV_raw using fun θ (hθ : θ ∈ Icc (b / 4) r_orb.T) => hV_ex θ hθ
  let V_red : ℝ → X := fun θ => if hθ : θ ∈ Icc (b / 4) r_orb.T then V_raw θ hθ else r_orb.V
  have hV_red_eq : ∀ s (hs : s ∈ Icc (b / 4) r_orb.T), V_red s = V_raw s hs := fun s hs => by
    dsimp only [V_red]; split_ifs; rfl
  have hVT : V_red r_orb.T = r_orb.V := by
    have hmem : r_orb.T ∈ Icc (b / 4) r_orb.T := ⟨by linarith only [hTb_lo, hb_pos], le_rfl⟩
    rw [hV_red_eq r_orb.T hmem]
    exact ((hV_raw r_orb.T hmem).2.2.1.derivWithin (uniqueDiffWithinAt_Iic r_orb.T)).symm.trans
      (hred.2.2.2.2.2.2.2.derivWithin (uniqueDiffWithinAt_Iic r_orb.T))
  have hinvQ_V_bound : ∀ v V : X, proj n v = v → ‖v‖ < r_root → ‖Q v‖ < r_root →
      |g.low v| < r_root → proj n V = V → lap p v (V - slow p n g v) →
      -fderiv ℝ g.height v V ∈ Icc (1 / 4 : ℝ) 2 ∧
      |AvNeg1 fc n (g.fold (Q v)) (flat (g.hgt (g.fold (Q v)) (Q v)) + Q v) (invQCLM p V) - 1| ≤ 3 / 8 := by
    intro v V hvp hvn hQn han hVp_loc hlap_loc
    set a_f := g.fold (Q v)
    set vf := flat (g.hgt a_f (Q v)) + Q v
    obtain ⟨_, haf_s, hvf_s, hU_s, hsp_f⟩ := hfold_spec_pt v hvp hvn hQn
    have hsp_v := hsp_ball n haf_s haf_s hvf_s hvf_s hU_s hU_s hsp_f hsp_f
    have havg_V : avg V = -1 := by
      have h0 := hlap_loc 0; rw [mu_zero, neg_zero, zero_mul] at h0
      have hs0 : avg (slow p n g v) = -1 := avg_G p n 0 (g.lower v) v
      change avg V - avg (slow p n g v) = 0 at h0; linarith only [h0, hs0]
    have hinvQV_le : ‖invQCLM p (Q V)‖ ≤ (1 + rp.L_S) * ‖Q v‖ := by
      have hlap_Q : lap p (Q v) (Q V - Q (slow p n g v)) := fun j => by
        by_cases hj : j = 0
        · subst hj; simp [Q_apply, mu_zero]
        · simpa only [Q_apply, hj, ↓reduceIte, lp.coeFn_sub, Pi.sub_apply] using hlap_loc j
      have h1 := invQCLM_of_lap hlap_Q; rw [map_sub] at h1
      have heq : invQCLM p (Q V) = lapToNeg1 p (Q v) + invQCLM p (Q (slow p n g v)) := by
        have : invQCLM p (Q V) = invQCLM p (Q V) - invQCLM p (Q (slow p n g v)) +
            invQCLM p (Q (slow p n g v)) := by abel
        rw [this, h1]
      rw [heq]
      have ht1 : ‖lapToNeg1 p (Q v)‖ ≤ ‖Q v‖ := norm_lapToNeg1_le p _
      have ht2 : ‖invQCLM p (Q (slow p n g v))‖ ≤ rp.L_S * ‖Q v‖ :=
        (norm_invQCLM_le p _).trans (norm_Q_slow_le rp n (lt_of_lt_of_le hvn hrr_V)
          (lt_of_lt_of_le hQn hrr_Z) (lt_of_lt_of_le han hrr_A)).1
      exact (norm_add_le _ _).trans (by linarith only [ht1, ht2])
    have hAv_close : |AvNeg1 fc n a_f vf (invQCLM p V) - 1| ≤ 3 / 8 := by
      have hsp_V : invQCLM p V = invQCLM p (flat (-1)) + invQCLM p (Q V) := by
        rw [← map_add]; congr 1; rw [← havg_V]; simp [Q]
      rw [hsp_V, map_add]
      have ht2 : |AvNeg1 fc n a_f vf (invQCLM p (Q V))| ≤ 1 / 8 := by
        calc _ ≤ ‖AvNeg1 fc n a_f vf‖ * ‖invQCLM p (Q V)‖ := (AvNeg1 fc n _ _).le_opNorm _
          _ ≤ M_Av * ((1 + rp.L_S) * ‖Q v‖) := mul_le_mul hsp_v.2.2.1 hinvQV_le (norm_nonneg _) hM_Av.le
          _ ≤ 1 / 8 := by
                have h1 : (1 + rp.L_S) * ‖Q v‖ ≤ (1 + rp.L_S) * r_root :=
                  mul_le_mul_of_nonneg_left hQn.le (by linarith only [hLS_pos])
                have h2 : M_Av * ((1 + rp.L_S) * ‖Q v‖) ≤ M_Av * ((1 + rp.L_S) * r_root) :=
                  mul_le_mul_of_nonneg_left h1 hM_Av.le
                nlinarith only [h2, hrr_Av, hr_root]
      have htri := abs_add_le (AvNeg1 fc n a_f vf (invQCLM p (flat (-1))) - 1)
        (AvNeg1 fc n a_f vf (invQCLM p (Q V)))
      rw [show AvNeg1 fc n a_f vf (invQCLM p (flat (-1))) - 1 + AvNeg1 fc n a_f vf (invQCLM p (Q V)) =
          AvNeg1 fc n a_f vf (invQCLM p (flat (-1))) + AvNeg1 fc n a_f vf (invQCLM p (Q V)) - 1 by ring] at htri
      linarith only [htri, hsp_v.2.2.2.2.2, ht2]
    have hv_in : inside n g v :=
      ⟨hvp, lt_of_lt_of_le (lt_of_lt_of_le hvn hrr_V) rp.hV_red_le_Vc,
        lt_of_lt_of_le (lt_of_lt_of_le hQn hrr_Z) rp.hZ_red_le_Zc⟩
    have hht := (fderiv_height_eq_AvNeg1 fc n hv_in hVp_loc).2
    set α_loc := -fderiv ℝ (speed p n g a_f) vf (flat 1)
    have hα_l : α_loc ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
      have := abs_le.mp hsp_v.1; exact ⟨by dsimp only [α_loc]; linarith only [this.2], by dsimp only [α_loc]; linarith only [this.1]⟩
    have hα_p : 0 < α_loc := by linarith only [hα_l.1]
    have hneg_eq : -fderiv ℝ g.height v V = AvNeg1 fc n a_f vf (invQCLM p V) / α_loc := by
      change fderiv ℝ g.height v V = AvNeg1 fc n a_f vf (invQCLM p V) /
        fderiv ℝ (speed p n g a_f) vf (flat 1) at hht
      rw [hht, show fderiv ℝ (speed p n g a_f) vf (flat 1) = -α_loc by dsimp only [α_loc]; ring, div_neg, neg_neg]
    rw [hneg_eq]
    have hlo : 5 / 8 ≤ AvNeg1 fc n a_f vf (invQCLM p V) := by linarith only [(abs_le.mp hAv_close).1]
    have hhi : AvNeg1 fc n a_f vf (invQCLM p V) ≤ 11 / 8 := by linarith only [(abs_le.mp hAv_close).2]
    exact ⟨⟨by rw [le_div_iff₀ hα_p]; linarith only [hlo, hα_l.2],
            by rw [div_le_iff₀ hα_p]; linarith only [hhi, hα_l.1]⟩, hAv_close⟩
  have hT_mem : r_orb.T ∈ Icc 0 r_orb.T := ⟨hT_pos.le, le_rfl⟩
  have hrv_p : proj n r_orb.v = r_orb.v := (hbox r_orb.T hT_mem).1.1.1
  have hrv_r : ‖r_orb.v‖ < r_root := (hbox r_orb.T hT_mem).2.1
  have hQv_r : ‖Q r_orb.v‖ < r_root := (hbox r_orb.T hT_mem).2.2.1
  have ⟨hvf_in, haf_s, hvf_s, hU_s, hsp_f⟩ := hfold_spec_pt r_orb.v hrv_p hrv_r hQv_r
  have hvf_eq : flat (g.hgt (g.fold (Q r_orb.v)) (Q r_orb.v)) + Q r_orb.v = r_orb.v := by
    have hav : avg r_orb.v = g.hgt (g.fold (Q r_orb.v)) (Q r_orb.v) := by
      have hh0 := hred.2.2.2.2.2.1
      change avg r_orb.v - g.hgt (g.fold (Q r_orb.v)) (Q r_orb.v) = 0 at hh0; linarith only [hh0]
    rw [← hav]; simp [Q]
  rw [hvf_eq] at hvf_in hvf_s hU_s hsp_f
  have hsp_v := hsp_ball n haf_s haf_s hvf_s hvf_s hU_s hU_s hsp_f hsp_f
  set α := -fderiv ℝ (speed p n g (critical g r_orb)) r_orb.v (flat 1)
  have hα_mem : α ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
    have h1' : |fderiv ℝ (speed p n g (critical g r_orb)) r_orb.v (flat 1) + 1| ≤ 1 / 4 := hsp_v.1
    have h1 := abs_le.mp h1'
    exact ⟨by dsimp only [α]; linarith only [h1.2], by dsimp only [α]; linarith only [h1.1]⟩
  have hα_pos : 0 < α := by linarith only [hα_mem.1]
  have ⟨_, hAvV_close⟩ := hinvQ_V_bound r_orb.v r_orb.V hrv_p hrv_r hQv_r (hbox r_orb.T hT_mem).2.2.2
    hVp hred.2.2.2.2.2.2.1
  rw [hvf_eq] at hAvV_close
  have hdStar_eq : ν p n g r_orb / α = -fderiv ℝ g.height r_orb.v r_orb.V := by
    have hnu := nu_eq_mul_height_deriv fc n r_orb (hbox r_orb.T hT_mem).1.1 hred.2.2.2.2.2.1 hVp
    change ν p n g r_orb = α * (-fderiv ℝ g.height r_orb.v r_orb.V) at hnu
    rw [hnu, mul_div_cancel_left₀ _ hα_pos.ne']
  have hdStar_mem : ν p n g r_orb / α ∈ Icc (1 / 2 : ℝ) (11 / 6) := by
    have hht := (fderiv_height_eq_AvNeg1 fc n (hbox r_orb.T hT_mem).1.1 hVp).2
    have hAv_eq : -fderiv ℝ g.height r_orb.v r_orb.V =
        AvNeg1 fc n (critical g r_orb) r_orb.v (invQCLM p r_orb.V) / α := by
      change fderiv ℝ g.height r_orb.v r_orb.V =
        AvNeg1 fc n (critical g r_orb) (flat (g.hgt (g.fold (Q r_orb.v)) (Q r_orb.v)) + Q r_orb.v) (invQCLM p r_orb.V) /
          fderiv ℝ (speed p n g (critical g r_orb)) (flat (g.hgt (g.fold (Q r_orb.v)) (Q r_orb.v)) + Q r_orb.v) (flat 1) at hht
      rw [hvf_eq] at hht; rw [hht]; dsimp only [α]; ring
    rw [hdStar_eq, hAv_eq]
    have hAvV' : |AvNeg1 fc n (critical g r_orb) r_orb.v (invQCLM p r_orb.V) - 1| ≤ 3 / 8 := hAvV_close
    have hlo : 5 / 8 ≤ AvNeg1 fc n (critical g r_orb) r_orb.v (invQCLM p r_orb.V) := by
      linarith only [(abs_le.mp hAvV').1]
    have hhi : AvNeg1 fc n (critical g r_orb) r_orb.v (invQCLM p r_orb.V) ≤ 11 / 8 := by
      linarith only [(abs_le.mp hAvV').2]
    exact ⟨by rw [le_div_iff₀ hα_pos]; linarith only [hlo, hα_mem.2],
           by rw [div_le_iff₀ hα_pos]; linarith only [hhi, hα_mem.1]⟩
  refine ⟨hα_mem, hdStar_mem, V_red, hVT, ?_⟩
  intro θ hθ r
  have hVp_θ : proj n (V_red θ) = V_red θ := by rw [hV_red_eq θ hθ]; exact (hV_raw θ hθ).1
  have hlap_θ : lap p (r_orb.path θ) (V_red θ - slow p n g (r_orb.path θ)) := by
    rw [hV_red_eq θ hθ]; exact (hV_raw θ hθ).2.1
  have hder_θ : HasDerivWithinAt r_orb.path (V_red θ) (Iic θ) θ := by
    rw [hV_red_eq θ hθ]; exact (hV_raw θ hθ).2.2.1
  have hVbd_θ : ‖V_red θ‖ ≤ M_Vred := by rw [hV_red_eq θ hθ]; exact (hV_raw θ hθ).2.2.2
  have hdiff_v : ‖r_orb.path θ - r_orb.v‖ ≤ M_Vred * r := by
    have h := norm_sub_le_of_left_deriv (f := r_orb.path) (f' := V_red) (a := θ) (b := r_orb.T)
      (M := M_Vred) hθ.2 hM_Vred.le
      (hred.2.1.2.1.mono (Icc_subset_Icc (by linarith only [hθ.1, hb_pos]) le_rfl))
      (fun s hs => by
        have hsm : s ∈ Icc (b / 4) r_orb.T := ⟨hθ.1.trans hs.1.le, hs.2⟩
        rw [hV_red_eq s hsm]; exact (hV_raw s hsm).2.2.1)
      (fun s hs => by
        have hsm : s ∈ Icc (b / 4) r_orb.T := ⟨hθ.1.trans hs.1.le, hs.2⟩
        rw [hV_red_eq s hsm]; exact (hV_raw s hsm).2.2.2)
    rwa [norm_sub_rev] at h
  have hinvQ_of_pt : ∀ s ∈ Icc θ r_orb.T, ‖r_orb.path s - r_orb.v‖ ≤ M_Vred * r →
      ‖invQCLM p (V_red s - r_orb.V)‖ ≤ C_invQ * Real.sqrt r := fun s hs hds => by
    have hs_m : s ∈ Icc (b / 4) r_orb.T := ⟨hθ.1.trans hs.1, hs.2⟩
    have hsT : s ∈ Icc 0 r_orb.T := ⟨by linarith only [hs_m.1, hb_pos], hs_m.2⟩
    have hlap_s : lap p (r_orb.path s) (V_red s - slow p n g (r_orb.path s)) := by
      rw [hV_red_eq s hs_m]; exact (hV_raw s hs_m).2.1
    have hlap_d : lap p (r_orb.path s - r_orb.v)
        ((V_red s - r_orb.V) - (slow p n g (r_orb.path s) - slow p n g r_orb.v)) := fun j => by
      have e1 := hlap_s j; have e2 := hred.2.2.2.2.2.2.1 j
      simp only [lp.coeFn_sub, Pi.sub_apply] at e1 e2 ⊢; linarith only [e1, e2]
    have h1 := invQCLM_of_lap hlap_d; rw [map_sub] at h1
    have heq : invQCLM p (V_red s - r_orb.V) = lapToNeg1 p (r_orb.path s - r_orb.v) +
        invQCLM p (slow p n g (r_orb.path s) - slow p n g r_orb.v) := by
      have : invQCLM p (V_red s - r_orb.V) = invQCLM p (V_red s - r_orb.V) -
          invQCLM p (slow p n g (r_orb.path s) - slow p n g r_orb.v) +
          invQCLM p (slow p n g (r_orb.path s) - slow p n g r_orb.v) := by abel
      rw [this, h1]
    rw [heq]
    have ht1 : ‖lapToNeg1 p (r_orb.path s - r_orb.v)‖ ≤ M_Vred * Real.sqrt (2 * b) * Real.sqrt r := by
      have hsr : r = Real.sqrt r * Real.sqrt r := (Real.mul_self_sqrt (sub_nonneg.mpr hθ.2)).symm
      have hsq : Real.sqrt r ≤ Real.sqrt (2 * b) :=
        Real.sqrt_le_sqrt (by linarith only [hθ.1, hTb_hi, hb_pos])
      exact (norm_lapToNeg1_le p _).trans (hds.trans (by
        calc M_Vred * r = M_Vred * Real.sqrt r * Real.sqrt r := by
              conv_lhs => rw [hsr]
              ring
          _ ≤ M_Vred * Real.sqrt (2 * b) * Real.sqrt r :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hM_Vred.le) (Real.sqrt_nonneg _)))
    have ht2 : ‖invQCLM p (slow p n g (r_orb.path s) - slow p n g r_orb.v)‖ ≤
        rp.C_slow_H * Real.sqrt M_Vred * Real.sqrt r := by
      have hsl := slow_holder_half rp n (hbox s hsT).1 (hbox r_orb.T hT_mem).1
        (lt_of_lt_of_le (hbox s hsT).2.1 hrr_V) (lt_of_lt_of_le hrv_r hrr_V)
        (lt_of_lt_of_le (hbox s hsT).2.2.1 hrr_Z) (lt_of_lt_of_le hQv_r hrr_Z)
        (lt_of_lt_of_le (hbox s hsT).2.2.2 hrr_A) (lt_of_lt_of_le (hbox r_orb.T hT_mem).2.2.2 hrr_A)
      have hsq := (Real.sqrt_le_sqrt hds).trans_eq (Real.sqrt_mul hM_Vred.le r)
      exact (norm_invQCLM_le p _).trans (hsl.trans ((mul_le_mul_of_nonneg_left hsq hCH_pos.le).trans_eq (by ring)))
    exact (norm_add_le _ _).trans (by dsimp only [C_invQ]; linarith only [ht1, ht2])
  have hinvQ_diff := hinvQ_of_pt θ ⟨le_rfl, hθ.2⟩ hdiff_v
  set dStar := ν p n g r_orb / α
  have hht_c : ContinuousOn (fun s => g.height (r_orb.path s)) (Icc θ r_orb.T) := fun s hs => by
    have hsT : s ∈ Icc 0 r_orb.T := ⟨by linarith only [hθ.1, hs.1, hb_pos], hs.2⟩
    have hhd := (fderiv_height_eq_AvNeg1 fc n (hbox s hsT).1.1 (by ext j; simp [proj_apply] : proj n (0 : X) = 0)).1
    exact hhd.continuousAt.comp_continuousWithinAt (hred.2.1.2.1.mono (Icc_subset_Icc (by linarith only [hθ.1, hb_pos]) le_rfl) s hs)
  have hht_d : ∀ s ∈ Ioc θ r_orb.T,
      HasDerivWithinAt (fun τ => g.height (r_orb.path τ)) (fderiv ℝ g.height (r_orb.path s) (V_red s)) (Iic s) s :=
    fun s hs => by
      have hs_m : s ∈ Icc (b / 4) r_orb.T := ⟨hθ.1.trans hs.1.le, hs.2⟩
      have hsT : s ∈ Icc 0 r_orb.T := ⟨by linarith only [hs_m.1, hb_pos], hs_m.2⟩
      have hhd := (fderiv_height_eq_AvNeg1 fc n (h := V_red s) (hbox s hsT).1.1
        (by rw [hV_red_eq s hs_m]; exact (hV_raw s hs_m).1)).1
      exact hhd.comp_hasDerivWithinAt s (by rw [hV_red_eq s hs_m]; exact (hV_raw s hs_m).2.2.1)
  have hh_diff : |g.height (r_orb.path θ) - dStar * r| ≤ C_h * r ^ (3 / 2 : ℝ) := by
    let Φ : ℝ → ℝ := fun s => g.height (r_orb.path s) + dStar * s
    have hΦ_d : ∀ s ∈ Ioc θ r_orb.T,
        HasDerivWithinAt Φ (fderiv ℝ g.height (r_orb.path s) (V_red s) + dStar) (Iic s) s := fun s hs =>
      (hht_d s hs).add ((((hasDerivAt_id s).const_mul dStar).congr_deriv (mul_one dStar)).hasDerivWithinAt)
    have hΦ_c : ContinuousOn Φ (Icc θ r_orb.T) :=
      hht_c.add (continuous_const.mul continuous_id).continuousOn
    have hΦ'_bd : ∀ s ∈ Ioc θ r_orb.T,
        |fderiv ℝ g.height (r_orb.path s) (V_red s) + dStar| ≤ C_h * Real.sqrt r := fun s hs => by
      have hs_m : s ∈ Icc (b / 4) r_orb.T := ⟨hθ.1.trans hs.1.le, hs.2⟩
      have hsT : s ∈ Icc 0 r_orb.T := ⟨by linarith only [hs_m.1, hb_pos], hs_m.2⟩
      have hds_v : ‖r_orb.path s - r_orb.v‖ ≤ M_Vred * r := by
        have h := norm_sub_le_of_left_deriv (f := r_orb.path) (f' := V_red) (a := s) (b := r_orb.T)
          (M := M_Vred) hs.2 hM_Vred.le
          (hred.2.1.2.1.mono (Icc_subset_Icc (by linarith only [hs_m.1, hb_pos]) le_rfl))
          (fun τ hτ => by
            have hτm : τ ∈ Icc (b / 4) r_orb.T := ⟨hs_m.1.trans hτ.1.le, hτ.2⟩
            rw [hV_red_eq τ hτm]; exact (hV_raw τ hτm).2.2.1)
          (fun τ hτ => by
            have hτm : τ ∈ Icc (b / 4) r_orb.T := ⟨hs_m.1.trans hτ.1.le, hτ.2⟩
            rw [hV_red_eq τ hτm]; exact (hV_raw τ hτm).2.2.2)
        rw [norm_sub_rev] at h; exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hs.1]) hM_Vred.le)
      have hinvQ_s := hinvQ_of_pt s ⟨hs.1.le, hs.2⟩ hds_v
      have ⟨_, haf_s_b, hvf_s_b, hUs_b, hsp_sf⟩ :=
        hfold_spec_pt (r_orb.path s) (hbox s hsT).1.1.1 (hbox s hsT).2.1 (hbox s hsT).2.2.1
      set a_s := g.fold (Q (r_orb.path s))
      set vf_s := flat (g.hgt a_s (Q (r_orb.path s))) + Q (r_orb.path s)
      set a_st := critical g r_orb
      have hQv_diff : ‖Q (r_orb.path s) - Q r_orb.v‖ ≤ ‖r_orb.path s - r_orb.v‖ := by
        rw [← QCLM_eq_Q, ← QCLM_eq_Q, ← map_sub, QCLM_eq_Q]; exact norm_Q_le _
      have haf_diff : |a_s - a_st| ≤ L_fl * ‖r_orb.path s - r_orb.v‖ :=
        (hfl_lip n (hQp_fn _ (hbox s hsT).1.1.1) (by simp [Q, avg, flat_apply])
          (lt_of_lt_of_le (hbox s hsT).2.2.1 hrr_fl)
          (hQp_fn _ hrv_p) (by simp [Q, avg, flat_apply]) (lt_of_lt_of_le hQv_r hrr_fl)).trans
          (mul_le_mul_of_nonneg_left hQv_diff hL_fl.le)
      have hvf_diff : ‖vf_s - r_orb.v‖ ≤ (2 * fc.fb.C_z + 1) * ‖r_orb.path s - r_orb.v‖ := by
        have hmin_d := hgt_min_lipschitz fc n
          (lt_of_lt_of_le (lt_of_lt_of_le (hbox s hsT).2.2.1 hrr_Z) rp.hZ_red_le_Zc)
          (lt_of_lt_of_le (lt_of_lt_of_le hQv_r hrr_Z) rp.hZ_red_le_Zc)
        have heq : vf_s - r_orb.v = flat (g.hgt a_s (Q (r_orb.path s)) - g.hgt a_st (Q r_orb.v)) +
            (Q (r_orb.path s) - Q r_orb.v) := by
          dsimp only [a_st, critical]
          conv_lhs => rw [← hvf_eq]
          ext j; simp only [vf_s, lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply, flat_apply]
          by_cases hj : j = 0 <;> simp [hj]; ring
        rw [heq]
        have ht : ‖flat (g.hgt a_s (Q (r_orb.path s)) - g.hgt a_st (Q r_orb.v)) +
              (Q (r_orb.path s) - Q r_orb.v)‖ ≤
            |g.hgt a_s (Q (r_orb.path s)) - g.hgt a_st (Q r_orb.v)| +
              ‖Q (r_orb.path s) - Q r_orb.v‖ :=
          (norm_add_le _ _).trans_eq (by rw [FoldExit.Spectral.norm_flat])
        change |g.hgt a_s (Q (r_orb.path s)) - g.hgt a_st (Q r_orb.v)| ≤
          2 * fc.fb.C_z * ‖Q (r_orb.path s) - Q r_orb.v‖ at hmin_d
        have h1 : |g.hgt a_s (Q (r_orb.path s)) - g.hgt a_st (Q r_orb.v)| ≤
            2 * fc.fb.C_z * ‖r_orb.path s - r_orb.v‖ :=
          hmin_d.trans (mul_le_mul_of_nonneg_left hQv_diff (by have := fc.fb.hC_z_pos; positivity))
        linarith only [ht, h1, hQv_diff]
      have hsum_d : |a_s - a_st| + ‖vf_s - r_orb.v‖ ≤ K_af * M_Vred * Real.sqrt (2 * b) * Real.sqrt r := by
        have hsr : r = Real.sqrt r * Real.sqrt r := (Real.mul_self_sqrt (sub_nonneg.mpr hθ.2)).symm
        have hsq := Real.sqrt_le_sqrt (by linarith only [hθ.1, hTb_hi, hb_pos] : r ≤ 2 * b)
        calc _ ≤ K_af * ‖r_orb.path s - r_orb.v‖ := by dsimp only [K_af]; linarith only [haf_diff, hvf_diff]
          _ ≤ K_af * (M_Vred * r) := mul_le_mul_of_nonneg_left hds_v hK_af.le
          _ = K_af * M_Vred * Real.sqrt r * Real.sqrt r := by
              conv_lhs => rw [hsr]
              ring
          _ ≤ K_af * M_Vred * Real.sqrt (2 * b) * Real.sqrt r :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (Real.sqrt_nonneg _)
      have hsp_pair := hsp_ball n haf_s_b haf_s hvf_s_b hvf_s hUs_b hU_s hsp_sf hsp_f
      set α_s := -fderiv ℝ (speed p n g a_s) vf_s (flat 1)
      have hαs_lo : 3 / 4 ≤ α_s := by dsimp only [α_s]; linarith only [(abs_le.mp hsp_pair.1).2]
      have hht_s := (fderiv_height_eq_AvNeg1 fc n (h := V_red s) (hbox s hsT).1.1
        (by rw [hV_red_eq s hs_m]; exact (hV_raw s hs_m).1)).2
      have hht_st := (fderiv_height_eq_AvNeg1 fc n (hbox r_orb.T hT_mem).1.1 hVp).2
      set N_s := AvNeg1 fc n a_s vf_s (invQCLM p (V_red s))
      set N_st := AvNeg1 fc n a_st r_orb.v (invQCLM p r_orb.V)
      have heq_s : -fderiv ℝ g.height (r_orb.path s) (V_red s) = N_s / α_s := by
        change fderiv ℝ g.height (r_orb.path s) (V_red s) = N_s / fderiv ℝ (speed p n g a_s) vf_s (flat 1) at hht_s
        rw [hht_s]; dsimp only [α_s]; ring
      have heq_st : dStar = N_st / α := by
        rw [hdStar_eq]
        change -fderiv ℝ g.height r_orb.v r_orb.V = N_st / α
        change fderiv ℝ g.height r_orb.v r_orb.V =
          AvNeg1 fc n a_st (flat (g.hgt a_st (Q r_orb.v)) + Q r_orb.v) (invQCLM p r_orb.V) /
            fderiv ℝ (speed p n g a_st) (flat (g.hgt a_st (Q r_orb.v)) + Q r_orb.v) (flat 1) at hht_st
        have hvf_eq2 : flat (g.hgt a_st (Q r_orb.v)) + Q r_orb.v = r_orb.v := hvf_eq
        rw [hvf_eq2] at hht_st; rw [hht_st]; dsimp only [α]; ring
      have hdiff_eq : fderiv ℝ g.height (r_orb.path s) (V_red s) + dStar =
          -((N_s - N_st) / α_s) + (N_st / α) * ((α_s - α) / α_s) := by
        rw [show fderiv ℝ g.height (r_orb.path s) (V_red s) = -(N_s / α_s) by linarith only [heq_s], heq_st]
        field_simp [(by linarith only [hαs_lo] : α_s ≠ 0), hα_pos.ne']; ring
      have hN_diff : |N_s - N_st| ≤ (M_Av * C_invQ + L_Av * (K_af + 1) * M_Vred * Real.sqrt (2 * b) * M_Vred) * Real.sqrt r := by
        have hsp_N : N_s - N_st = AvNeg1 fc n a_s vf_s (invQCLM p (V_red s - r_orb.V)) +
            (AvNeg1 fc n a_s vf_s - AvNeg1 fc n a_st r_orb.v) (invQCLM p r_orb.V) := by
          dsimp only [N_s, N_st]; rw [map_sub, map_sub, sub_apply]; ring
        rw [hsp_N]
        have ht1 : |AvNeg1 fc n a_s vf_s (invQCLM p (V_red s - r_orb.V))| ≤ M_Av * C_invQ * Real.sqrt r :=
          ((AvNeg1 fc n a_s vf_s).le_opNorm _).trans
            ((mul_le_mul hsp_pair.2.2.1 hinvQ_s (norm_nonneg _) hM_Av.le).trans_eq (by ring))
        have hV_bd : ‖invQCLM p r_orb.V‖ ≤ M_Vred := by
          have : ‖r_orb.V‖ ≤ M_Vred := by
            rw [← hVT]
            have hmem : r_orb.T ∈ Icc (b / 4) r_orb.T := ⟨by linarith only [hTb_lo, hb_pos], le_rfl⟩
            rw [hV_red_eq r_orb.T hmem]; exact (hV_raw r_orb.T hmem).2.2.2
          exact (norm_invQCLM_le p _).trans this
        have ht2 : |(AvNeg1 fc n a_s vf_s - AvNeg1 fc n a_st r_orb.v) (invQCLM p r_orb.V)| ≤
            L_Av * (K_af + 1) * M_Vred * Real.sqrt (2 * b) * M_Vred * Real.sqrt r := by
          have h1 := ((AvNeg1 fc n a_s vf_s - AvNeg1 fc n a_st r_orb.v).le_opNorm _).trans
            (mul_le_mul hsp_pair.2.2.2.1 hV_bd (norm_nonneg _) (by positivity))
          have h2 : |a_s - a_st| + ‖vf_s - r_orb.v‖ ≤ (K_af + 1) * M_Vred * Real.sqrt (2 * b) * Real.sqrt r := by
            have := mul_nonneg (mul_nonneg hM_Vred.le (Real.sqrt_nonneg (2 * b))) (Real.sqrt_nonneg r)
            linarith only [hsum_d, this]
          exact h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hL_Av.le) hM_Vred.le).trans_eq (by ring))
        exact (abs_add_le _ _).trans (by linarith only [ht1, ht2])
      have hα_diff : |α_s - α| ≤ L_s * (K_af + 1) * M_Vred * Real.sqrt (2 * b) * Real.sqrt r := by
        have h1 : |α_s - α| ≤ L_s * (|a_s - a_st| + ‖vf_s - r_orb.v‖) := by
          rw [show α_s - α = -(fderiv ℝ (speed p n g a_s) vf_s (flat 1) -
            fderiv ℝ (speed p n g a_st) r_orb.v (flat 1)) by dsimp only [α_s, α]; ring, abs_neg]
          exact hsp_pair.2.2.2.2.1
        have h2 : |a_s - a_st| + ‖vf_s - r_orb.v‖ ≤ (K_af + 1) * M_Vred * Real.sqrt (2 * b) * Real.sqrt r := by
          have := mul_nonneg (mul_nonneg hM_Vred.le (Real.sqrt_nonneg (2 * b))) (Real.sqrt_nonneg r)
          linarith only [hsum_d, this]
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 hL_s.le).trans_eq (by ring))
      rw [hdiff_eq]
      have hinv_s : α_s⁻¹ ≤ 4 / 3 := by
        calc α_s⁻¹ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hαs_lo
          _ = 4 / 3 := by norm_num
      have hNst_bd : |N_st / α| ≤ (4 / 3 : ℝ) * (M_Av * M_Vred) := by
        rw [abs_div, abs_of_pos hα_pos, div_eq_mul_inv]
        have hV_bd : ‖invQCLM p r_orb.V‖ ≤ M_Vred := by
          have : ‖r_orb.V‖ ≤ M_Vred := by
            rw [← hVT]
            have hmem : r_orb.T ∈ Icc (b / 4) r_orb.T := ⟨by linarith only [hTb_lo, hb_pos], le_rfl⟩
            rw [hV_red_eq r_orb.T hmem]; exact (hV_raw r_orb.T hmem).2.2.2
          exact (norm_invQCLM_le p _).trans this
        have hNb : |N_st| ≤ M_Av * M_Vred := ((AvNeg1 fc n a_st r_orb.v).le_opNorm _).trans
          (mul_le_mul hsp_v.2.2.1 hV_bd (norm_nonneg _) hM_Av.le)
        have hi : α⁻¹ ≤ 4 / 3 := by
          calc α⁻¹ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hα_mem.1
            _ = 4 / 3 := by norm_num
        exact (mul_le_mul hNb hi (inv_nonneg.mpr hα_pos.le) (by positivity)).trans_eq (by ring)
      have h1 : |-((N_s - N_st) / α_s)| ≤ (4 / 3 : ℝ) * |N_s - N_st| := by
        rw [abs_neg, abs_div, abs_of_pos (by linarith only [hαs_lo] : 0 < α_s), div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_left hinv_s (abs_nonneg _)).trans_eq (by ring)
      have h2 : |(N_st / α) * ((α_s - α) / α_s)| ≤
          (4 / 3 : ℝ) * ((4 / 3 : ℝ) * (M_Av * M_Vred)) * |α_s - α| := by
        rw [abs_mul, abs_div (α_s - α), abs_of_pos (by linarith only [hαs_lo] : 0 < α_s), div_eq_mul_inv |α_s - α|]
        exact (mul_le_mul hNst_bd (mul_le_mul_of_nonneg_left hinv_s (abs_nonneg _)) (by positivity) (by positivity)).trans_eq (by ring)
      have htri := abs_add_le (-((N_s - N_st) / α_s)) ((N_st / α) * ((α_s - α) / α_s))
      dsimp only [C_h]
      have hsr_nn := Real.sqrt_nonneg r
      have h1' := h1.trans (mul_le_mul_of_nonneg_left hN_diff (by norm_num))
      have h2' := h2.trans (mul_le_mul_of_nonneg_left hα_diff (by positivity))
      linarith only [htri, h1', h2', hsr_nn]
    have h := norm_sub_le_of_left_deriv hθ.2 (by positivity) hΦ_c hΦ_d hΦ'_bd
    rw [show Φ r_orb.T - Φ θ = dStar * r - g.height (r_orb.path θ) by
      dsimp only [Φ, r]; change g.height r_orb.v + dStar * r_orb.T - _ = _
      rw [hred.2.2.2.2.2.1]; ring, Real.norm_eq_abs, abs_sub_comm] at h
    have hr32 : r ^ (3 / 2 : ℝ) = Real.sqrt r * r := by
      have hr0 : 0 ≤ r := sub_nonneg.mpr hθ.2
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one' hr0 (by norm_num)]; norm_num
    rw [hr32]; linarith only [h]
  let Ψ : ℝ → ℝ := fun s => g.height (r_orb.path s) + (9 / 8 : ℝ) * s
  have hΨ_bd := norm_sub_le_of_left_deriv (f := Ψ)
    (f' := fun s => fderiv ℝ g.height (r_orb.path s) (V_red s) + 9 / 8)
    (a := θ) (b := r_orb.T) (M := 7 / 8) hθ.2 (by norm_num)
    (hht_c.add (continuous_const.mul continuous_id).continuousOn)
    (fun s hs => (hht_d s hs).add ((((hasDerivAt_id s).const_mul (9 / 8 : ℝ)).congr_deriv (mul_one _)).hasDerivWithinAt))
    (fun s hs => by
      have hs_m : s ∈ Icc (b / 4) r_orb.T := ⟨hθ.1.trans hs.1.le, hs.2⟩
      have hsT : s ∈ Icc 0 r_orb.T := ⟨by linarith only [hs_m.1, hb_pos], hs_m.2⟩
      have hb' := (hinvQ_V_bound (r_orb.path s) (V_red s) (hbox s hsT).1.1.1 (hbox s hsT).2.1
        (hbox s hsT).2.2.1 (hbox s hsT).2.2.2 (by rw [hV_red_eq s hs_m]; exact (hV_raw s hs_m).1)
        (by rw [hV_red_eq s hs_m]; exact (hV_raw s hs_m).2.1)).1
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith only [hb'.1, hb'.2])
  rw [show Ψ r_orb.T - Ψ θ = (9 / 8 : ℝ) * r - g.height (r_orb.path θ) by
    dsimp only [Ψ, r]; change g.height r_orb.v + (9 / 8 : ℝ) * r_orb.T - _ = _
    rw [hred.2.2.2.2.2.1]; ring, Real.norm_eq_abs, abs_le] at hΨ_bd
  have hh_lo : (1 / 4 : ℝ) * r ≤ g.height (r_orb.path θ) := by linarith only [hΨ_bd.2]
  have hh_hi : g.height (r_orb.path θ) ≤ 2 * r := by linarith only [hΨ_bd.1]
  exact ⟨hVp_θ, hlap_θ, hder_θ, hVbd_θ, hdiff_v, hinvQ_diff, hh_diff, hh_lo, hh_hi⟩

end FoldExit.Incoming
