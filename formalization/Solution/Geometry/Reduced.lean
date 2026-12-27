module

public import Statement
public import Solution.Spectral.Scale
public import Solution.Spectral.Bridge
public import Solution.PDE.Mild
public import Solution.PDE.StrongMild
public import Solution.Geometry.Graph
public import Solution.Geometry.FoldBounds
public import Solution.Geometry.FoldChart
public import Solution.Geometry.Fold
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! # Reduced Slow Dynamics, Contact Time, and Transversality (Lemma 3.3)

Constructs rank-uniformly (`n : ℕ`, including PDE `n = 0`):
- `ReducedParams`: uniform `G`/`F`/`slow` Lipschitz and Hölder constants, safe box, `b_max`, `d_red`
- `onLower_of_height_nonneg`, `norm_Q_slow_le`, `slow_holder_half`, `slow_lipschitz_away`
- `buildContact`: maximal mild solution up to first contact via stepwise Picard-Lindelöf + `StrongMild`
- `reduced_buildContact`, `simple_buildContact` (`c := μ p 1 / 2`), `nu_buildContact`, `kappa_buildContact`
-/

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical ContDiff NNReal

namespace FoldExit.Geometry

open FoldExit.Spectral FoldExit.PDE

/-! ### 1. Rank-uniform `G`, `F`, `slow` bounds and lower-branch domain -/

structure ReducedParams (p : Model) where
  fc : FoldChartParams p
  R_G : ℝ
  L_G : ℝ
  R_F : ℝ
  L_F : ℝ
  C_Av : ℝ
  L_S : ℝ
  C_f : ℝ
  A_red : ℝ
  V_red : ℝ
  Z_red : ℝ
  b_max : ℝ
  C_slow_H : ℝ
  C_slow_L : ℝ
  hR_G_pos : 0 < R_G
  hL_G_ge : 1 ≤ L_G
  hR_F_pos : 0 < R_F
  hL_F_ge : 1 ≤ L_F
  hC_Av_eq : C_Av = L_F * (fc.fb.gp.C_v + 1)
  hL_S_eq : L_S = L_G * (fc.fb.gp.C_v + 1) + 1
  hC_f_eq : C_f = (8 / 3 : ℝ) * fc.fb.C_a0 * (2 * fc.fb.C_z + 1)
  hA_red_pos : 0 < A_red
  hV_red_pos : 0 < V_red
  hZ_red_pos : 0 < Z_red
  hb_max_pos : 0 < b_max
  hA_red_le_Ac : A_red ≤ fc.A_c
  hA_red_le_RG : A_red ≤ R_G / 4
  hA_red_le_RF : A_red ≤ R_F / 4
  hV_red_le_half : V_red ≤ 1 / 2
  hV_red_le_Vc : V_red ≤ fc.V_c
  hV_red_le_V0 : V_red ≤ fc.fb.V₀
  hV_red_le_RG : V_red ≤ R_G / 4
  hV_red_le_RF : V_red ≤ R_F / 4
  hV_red_hgt : V_red ≤ (5 / 192 : ℝ) * A_red ^ 2
  hZ_red_le_Zc : Z_red ≤ fc.Z_c
  hZ_red_le_Vred : Z_red ≤ V_red / 4
  hZ_red_hgt : 2 * fc.fb.C_z * Z_red ≤ (5 / 192 : ℝ) * A_red ^ 2
  hZ_red_fold : C_f * Z_red ≤ A_red / 4
  hZ_red_RG : (fc.fb.gp.C_v + 1) * Z_red ≤ R_G / 4
  hZ_red_RF : (fc.fb.gp.C_v + 1) * Z_red ≤ R_F / 4
  hb_max_one : b_max ≤ 1
  hb_max_V : b_max ≤ V_red / 4
  hb_max_LS : b_max ≤ 1 / (8 * L_S)
  hb_max_Vc : b_max ≤ fc.V_c / 4
  hb_max_Ac : b_max ≤ (fc.A_c / 2) ^ 2
  hb_max_hgt : b_max ≤ (5 / 48 : ℝ) * A_red ^ 2
  hC_slow_H_eq : C_slow_H = L_G * (2 + fc.fb.gp.C_v) *
    (Real.sqrt ((12 / 5 : ℝ) * (1 + 2 * fc.fb.C_z)) + 2)
  hC_slow_L_eq : C_slow_L = L_G * (2 + fc.fb.gp.C_v) *
    ((6 / 5 : ℝ) * Real.sqrt (11 / 4) * (1 + 2 * fc.fb.C_z) + 2)
  hG_lip : ∀ n : ℕ, ∀ u₁ v₁ u₂ v₂ : X,
    ‖u₁‖ < R_G → ‖v₁‖ < R_G → ‖u₂‖ < R_G → ‖v₂‖ < R_G →
    ‖G p n 0 u₁ v₁ - G p n 0 u₂ v₂‖ ≤ L_G * max ‖u₁ - u₂‖ ‖v₁ - v₂‖
  hF_lip : ∀ n : ℕ, ∀ u₁ v₁ u₂ v₂ : X,
    ‖u₁‖ < R_F → ‖v₁‖ < R_F → ‖u₂‖ < R_F → ‖v₂‖ < R_F →
    ‖F p n 0 u₁ v₁ - F p n 0 u₂ v₂‖ ≤ L_F * max ‖u₁ - u₂‖ ‖v₁ - v₂‖

private lemma hL_S_pos {p : Model} (rp : ReducedParams p) : 0 < rp.L_S := by
  rw [rp.hL_S_eq]; have := rp.hL_G_ge; have := rp.fc.fb.gp.hC_v_pos; positivity

private lemma hC_Av_pos {p : Model} (rp : ReducedParams p) : 0 < rp.C_Av := by
  rw [rp.hC_Av_eq]; have := rp.hL_F_ge; have := rp.fc.fb.gp.hC_v_pos; positivity

private lemma hC_f_pos {p : Model} (rp : ReducedParams p) : 0 < rp.C_f := by
  rw [rp.hC_f_eq]; have := rp.fc.fb.hC_a0_pos; have := rp.fc.fb.hC_z_pos; positivity

private lemma hC_slow_H_pos {p : Model} (rp : ReducedParams p) : 0 < rp.C_slow_H := by
  rw [rp.hC_slow_H_eq]; have := rp.hL_G_ge; have := rp.fc.fb.gp.hC_v_pos; have := rp.fc.fb.hC_z_pos; positivity

private lemma hC_slow_L_pos {p : Model} (rp : ReducedParams p) : 0 < rp.C_slow_L := by
  rw [rp.hC_slow_L_eq]; have := rp.hL_G_ge; have := rp.fc.fb.gp.hC_v_pos; have := rp.fc.fb.hC_z_pos; positivity

private lemma proj_G_zero (p : Model) (n : ℕ) (u v : X) :
    proj n (G p 0 0 u v) = G p n 0 u v := by
  ext j; simp only [G, proj_apply, lp.coeFn_add, Pi.add_apply, flat_apply, Q_apply]
  by_cases h : n = 0 ∨ j < n
  · simp [h]
  · have hj0 : j ≠ 0 := by rintro rfl; exact h (Or.inr (Nat.pos_of_ne_zero fun hn => h (Or.inl hn)))
    simp [h, hj0]

private lemma proj_F_zero (p : Model) (n : ℕ) (u v : X) :
    proj n (F p 0 0 u v) = F p n 0 u v := by
  ext j; simp only [F, proj_apply]
  by_cases h : n = 0 ∨ j < n <;> simp [h]

private lemma norm_Q_sub_le (u₁ u₂ : X) : ‖Q u₁ - Q u₂‖ ≤ ‖u₁ - u₂‖ := by
  rw [← QCLM_eq_Q u₁, ← QCLM_eq_Q u₂, ← map_sub, QCLM_eq_Q]; exact norm_Q_le _

private lemma Q_heat_comm_nonneg (p : Model) {s : ℝ} (hs : 0 ≤ s) (u : X) :
    Q (heat p s u) = heat p s (Q u) := by
  ext j; simp only [Q_apply, heat_apply p s hs]
  by_cases hj : j = 0
  · subst hj; simp
  · simp [hj]

private lemma Q_lapHeat_comm {p : Model} {d t : ℝ} (hdt : 0 < d * t) (u : X) :
    Q (lapHeat p d t u) = lapHeat p d t (Q u) := by
  ext j; simp only [Q_apply, lapHeat_apply hdt]
  by_cases hj : j = 0
  · subst hj; simp
  · simp [hj]

private lemma Q_proj_comm (n : ℕ) (u : X) : Q (proj n u) = proj n (Q u) := by
  ext j; simp only [Q_apply, proj_apply]
  by_cases hj : j = 0
  · subst hj; simp
  · by_cases h : n = 0 ∨ j < n <;> simp [h, hj]

private lemma norm_fderiv_le_of_local_lip {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} {L : ℝ} (hL : 0 ≤ L)
    (hf : DifferentiableAt ℝ f x) (hlip : ∀ᶠ y in 𝓝 x, ‖f y - f x‖ ≤ L * ‖y - x‖) :
    ‖fderiv ℝ f x‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound _ hL fun v => ?_
  by_cases hv : v = 0
  · subst hv; simp
  have hpos_v : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / ‖v‖ := div_pos hε hpos_v
  have ho := hf.hasFDerivAt.isLittleO.bound hε'
  have hboth := ho.and hlip
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hboth
  set t := r / (2 * ‖v‖)
  have ht_pos : 0 < t := div_pos hr (by positivity)
  have hdist : dist (x + t • v) x < r := by
    rw [dist_eq_norm, show x + t • v - x = t • v by abel, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    dsimp only [t]; field_simp [hpos_v.ne']; linarith
  obtain ⟨h1, h2⟩ := hball hdist
  have hsub : x + t • v - x = t • v := by abel
  rw [hsub, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos] at h1
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos] at h2
  have htri : t * ‖fderiv ℝ f x v‖ ≤ ‖f (x + t • v) - f x‖ + ‖f (x + t • v) - f x - t • fderiv ℝ f x v‖ := by
    have := norm_sub_le (f (x + t • v) - f x) (f (x + t • v) - f x - t • fderiv ℝ f x v)
    rw [show (f (x + t • v) - f x) - (f (x + t • v) - f x - t • fderiv ℝ f x v) = t • fderiv ℝ f x v by abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos] at this
    exact this
  have hmul : t * ‖fderiv ℝ f x v‖ ≤ t * (L * ‖v‖ + ε) := by
    have heps : ε / ‖v‖ * (t * ‖v‖) = t * ε := by field_simp [hpos_v.ne']
    linarith
  exact le_of_mul_le_mul_left hmul ht_pos

@[no_expose] def buildReducedParams {p : Model} (ha : admissible p) : ReducedParams p :=
  let fb := buildFoldBounds ha
  let fc := buildFoldChartParams fb
  have hs0 : safe p 0 0 0 :=
    fb.hsafe_small 0 0 (by rw [norm_zero]; have := fb.hC_u_pos; have := fb.hV₀_pos; positivity)
      (by rw [norm_zero]; have := fb.hC_u_pos; have := fb.hV₀_pos; positivity)
  have hG0 := G_locallyLipschitz fb.hL 0 hs0
  have hF0 := F_locallyLipschitz fb.hL 0 hs0
  let KG : ℝ≥0 := hG0.choose
  let UG : Set (X × X) := hG0.choose_spec.choose
  have hUG := hG0.choose_spec.choose_spec
  let KF : ℝ≥0 := hF0.choose
  let UF : Set (X × X) := hF0.choose_spec.choose
  have hUF := hF0.choose_spec.choose_spec
  have hRG_ex := Metric.eventually_nhds_iff_ball.mp hUG.1
  have hRF_ex := Metric.eventually_nhds_iff_ball.mp hUF.1
  let R_G := hRG_ex.choose
  have hRG_pos : 0 < R_G := hRG_ex.choose_spec.1
  have hRG_sub : Metric.ball ((0 : X), (0 : X)) R_G ⊆ UG := hRG_ex.choose_spec.2
  let R_F := hRF_ex.choose
  have hRF_pos : 0 < R_F := hRF_ex.choose_spec.1
  have hRF_sub : Metric.ball ((0 : X), (0 : X)) R_F ⊆ UF := hRF_ex.choose_spec.2
  let L_G := max (KG : ℝ) 1
  let L_F := max (KF : ℝ) 1
  let C_Av := L_F * (fb.gp.C_v + 1)
  let L_S := L_G * (fb.gp.C_v + 1) + 1
  let C_f := (8 / 3 : ℝ) * fb.C_a0 * (2 * fb.C_z + 1)
  have hLS_pos : 0 < L_S := by have := fb.gp.hC_v_pos; positivity
  have hCf_pos : 0 < C_f := by have := fb.hC_a0_pos; have := fb.hC_z_pos; positivity
  let A_red := min fc.A_c (min (R_G / 4) (R_F / 4))
  have hA_pos : 0 < A_red := lt_min fc.hA_pos (lt_min (by positivity) (by positivity))
  let V_red := min (1 / 2 : ℝ) (min (min fc.V_c fb.V₀) (min (min (R_G / 4) (R_F / 4)) ((5 / 192 : ℝ) * A_red ^ 2)))
  have hV_pos : 0 < V_red :=
    lt_min (by norm_num) (lt_min (lt_min fc.hV_pos fb.hV₀_pos) (lt_min (lt_min (by positivity) (by positivity)) (by positivity)))
  let Z_red := min fc.Z_c (min (V_red / 4) (min ((5 / 192 : ℝ) * A_red ^ 2 / (2 * fb.C_z))
    (min (A_red / (4 * C_f)) (min (R_G / (4 * (fb.gp.C_v + 1))) (R_F / (4 * (fb.gp.C_v + 1)))))))
  have hZ_pos : 0 < Z_red :=
    lt_min fc.hZ_pos (lt_min (by positivity) (lt_min
      (by have := fb.hC_z_pos; positivity)
      (lt_min (by positivity) (lt_min (by have := fb.gp.hC_v_pos; positivity) (by have := fb.gp.hC_v_pos; positivity)))))
  let b_max := min 1 (min (min (V_red / 4) (1 / (8 * L_S)))
    (min (fc.V_c / 4) (min ((fc.A_c / 2) ^ 2) ((5 / 48 : ℝ) * A_red ^ 2))))
  have hb_pos : 0 < b_max := lt_min one_pos (lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by have := fc.hV_pos; positivity) (lt_min (by have := fc.hA_pos; positivity) (by positivity))))
  { fc := fc, R_G := R_G, L_G := L_G, R_F := R_F, L_F := L_F, C_Av := C_Av, L_S := L_S, C_f := C_f
    A_red := A_red, V_red := V_red, Z_red := Z_red, b_max := b_max
    C_slow_H := L_G * (2 + fb.gp.C_v) * (Real.sqrt ((12 / 5 : ℝ) * (1 + 2 * fb.C_z)) + 2)
    C_slow_L := L_G * (2 + fb.gp.C_v) * ((6 / 5 : ℝ) * Real.sqrt (11 / 4) * (1 + 2 * fb.C_z) + 2)
    hR_G_pos := hRG_pos, hL_G_ge := le_max_right _ _
    hR_F_pos := hRF_pos, hL_F_ge := le_max_right _ _
    hC_Av_eq := rfl, hL_S_eq := rfl, hC_f_eq := rfl
    hA_red_pos := hA_pos, hV_red_pos := hV_pos, hZ_red_pos := hZ_pos, hb_max_pos := hb_pos
    hA_red_le_Ac := min_le_left _ _
    hA_red_le_RG := (min_le_right _ _).trans (min_le_left _ _)
    hA_red_le_RF := (min_le_right _ _).trans (min_le_right _ _)
    hV_red_le_half := min_le_left _ _
    hV_red_le_Vc := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    hV_red_le_V0 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    hV_red_le_RG := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    hV_red_le_RF := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    hV_red_hgt := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    hZ_red_le_Zc := min_le_left _ _
    hZ_red_le_Vred := (min_le_right _ _).trans (min_le_left _ _)
    hZ_red_hgt := (le_div_iff₀' (by have := fb.hC_z_pos; positivity : 0 < 2 * fb.C_z)).mp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    hZ_red_fold := by
      have hZ_f : Z_red ≤ A_red / (4 * C_f) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have h := (le_div_iff₀' (by positivity : 0 < 4 * C_f)).mp hZ_f
      linarith
    hZ_red_RG := by
      have hZ_G : Z_red ≤ R_G / (4 * (fb.gp.C_v + 1)) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      have h := (le_div_iff₀' (by have := fb.gp.hC_v_pos; positivity : 0 < 4 * (fb.gp.C_v + 1))).mp hZ_G
      change (fb.gp.C_v + 1) * Z_red ≤ R_G / 4; linarith
    hZ_red_RF := by
      have hZ_F : Z_red ≤ R_F / (4 * (fb.gp.C_v + 1)) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      have h := (le_div_iff₀' (by have := fb.gp.hC_v_pos; positivity : 0 < 4 * (fb.gp.C_v + 1))).mp hZ_F
      change (fb.gp.C_v + 1) * Z_red ≤ R_F / 4; linarith
    hb_max_one := min_le_left _ _
    hb_max_V := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    hb_max_LS := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    hb_max_Vc := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    hb_max_Ac := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    hb_max_hgt := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    hC_slow_H_eq := rfl, hC_slow_L_eq := rfl
    hG_lip := fun n u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ => by
      have hmem1 : (u₁, v₁) ∈ UG := hRG_sub (by rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]; exact max_lt hu₁ hv₁)
      have hmem2 : (u₂, v₂) ∈ UG := hRG_sub (by rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]; exact max_lt hu₂ hv₂)
      have hl := hUG.2.dist_le_mul (u₁, v₁) hmem1 (u₂, v₂) hmem2
      rw [dist_eq_norm, dist_eq_norm, Prod.norm_def] at hl
      have heq : G p n 0 u₁ v₁ - G p n 0 u₂ v₂ = proj n (G p 0 0 u₁ v₁ - G p 0 0 u₂ v₂) := by
        rw [← projCLM_eq_proj, map_sub, projCLM_eq_proj, projCLM_eq_proj, proj_G_zero, proj_G_zero]
      rw [heq]
      exact (norm_proj_le n _).trans (hl.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_max_of_le_left (norm_nonneg _))))
    hF_lip := fun n u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ => by
      have hmem1 : (u₁, v₁) ∈ UF := hRF_sub (by rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]; exact max_lt hu₁ hv₁)
      have hmem2 : (u₂, v₂) ∈ UF := hRF_sub (by rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]; exact max_lt hu₂ hv₂)
      have hl := hUF.2.dist_le_mul (u₁, v₁) hmem1 (u₂, v₂) hmem2
      rw [dist_eq_norm, dist_eq_norm, Prod.norm_def] at hl
      have heq : F p n 0 u₁ v₁ - F p n 0 u₂ v₂ = proj n (F p 0 0 u₁ v₁ - F p 0 0 u₂ v₂) := by
        rw [← projCLM_eq_proj, map_sub, projCLM_eq_proj, projCLM_eq_proj, proj_F_zero, proj_F_zero]
      rw [heq]
      exact (norm_proj_le n _).trans (hl.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_max_of_le_left (norm_nonneg _)))) }

lemma Q_G_flat_eq_zero {p : Model} (hL : 0 < p.L) (n : ℕ) (a b : ℝ) :
    Q (G p n 0 (flat a) (flat b)) = 0 := by
  ext j; rw [Q_apply]; by_cases hj : j = 0
  · subst hj; simp
  · simp only [hj, ↓reduceIte, G, lp.coeFn_add, Pi.add_apply, flat_apply, zero_add, proj_apply]
    by_cases h : n = 0 ∨ j < n
    · rw [ite_eq_left h, Q_apply, ite_eq_right hj]
      by_cases hm : Memℓp (pointwise p p.g 0 (flat a) (flat b)) 2
      · change (bundle (pointwise p p.g 0 (flat a) (flat b))) j = 0
        rw [show (bundle (pointwise p p.g 0 (flat a) (flat b))) j =
          pointwise p p.g 0 (flat a) (flat b) j by simp [bundle, dite_eq_left hm]]
        change Real.sqrt (q p j) * (∫ x in -(p.L / 2)..(p.L / 2),
          p.g (value p (flat a) x, value p (flat b) x, 0) * mode p j x) / p.L = 0
        simp_rw [value_flat, intervalIntegral.integral_const_mul]
        have h0 := integral_mode_mul_mode hL j 0
        simp_rw [mode_zero, mul_one] at h0
        rw [ite_eq_right hj] at h0
        have hint : ∫ x in -(p.L / 2)..(p.L / 2), mode p j x = 0 := by
          have := congrArg (· * p.L) h0; simpa [div_mul_cancel₀ _ hL.ne'] using this
        rw [hint, mul_zero, mul_zero, zero_div]
      · simp [bundle, dite_eq_right hm]
    · rw [ite_eq_right h]; simp

lemma onLower_of_height_nonneg {p : Model} (rp : ReducedParams p) (n : ℕ) {v : X}
    (hp : proj n v = v) (hvn : ‖v‖ < rp.V_red) (hQn : ‖Q v‖ < rp.Z_red)
    (hh : 0 ≤ (buildChart rp.fc n).height v) :
    onLower p n (buildChart rp.fc n) v ∧ |(buildChart rp.fc n).low v| < rp.A_red := by
  let g := buildChart rp.fc n
  have hvZ : ‖Q v‖ < rp.fc.Z_c := lt_of_lt_of_le hQn rp.hZ_red_le_Zc
  have hvV : ‖v‖ < rp.fc.V_c := lt_of_lt_of_le hvn rp.hV_red_le_Vc
  have hv_in : inside n g v := ⟨hp, hvV, hvZ⟩
  have hf_le : |g.fold (Q v)| ≤ rp.A_red / 4 := by
    have h1 := chart_fold_norm_le rp.fc n hvZ
    rw [← rp.hC_f_eq] at h1
    have h2 : rp.C_f * ‖Q v‖ ≤ rp.C_f * rp.Z_red :=
      mul_le_mul_of_nonneg_left hQn.le (hC_f_pos rp).le
    linarith [rp.hZ_red_fold]
  let aL := g.fold (Q v) - rp.A_red / 2
  have haL_abs : |aL| ≤ (3 / 4 : ℝ) * rp.A_red := by
    dsimp only [aL]; rw [abs_le]; constructor <;> linarith [(abs_le.mp hf_le).1, (abs_le.mp hf_le).2]
  have hmin0 : |g.hgt (g.fold (Q v)) (Q v)| ≤ 2 * rp.fc.fb.C_z * ‖Q v‖ := by
    have h := hgt_min_lipschitz rp.fc n hvZ (by rw [norm_zero]; exact rp.fc.hZ_pos)
    have hch0 := chartOK_buildChart rp.fc n (B := ⟨0, 0, 0, 0⟩) (by simp [rp.fc.hA_pos]) rp.fc.hV_pos
    simpa [g, hch0.2.2.2.1, hch0.2.2.2.2.1] using h
  have havg_le : |avg v| < rp.V_red := lt_of_le_of_lt (lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) v 0) hvn
  have hht_lt : g.height v < (5 / 48 : ℝ) * rp.A_red ^ 2 := by
    change avg v - g.hgt (g.fold (Q v)) (Q v) < _
    have h1 := mul_le_mul_of_nonneg_left hQn.le (by have := rp.fc.fb.hC_z_pos; positivity : 0 ≤ 2 * rp.fc.fb.C_z)
    linarith [(abs_le.mp hmin0).1, (abs_lt.mp havg_le).2, rp.hV_red_hgt, rp.hZ_red_hgt, sq_nonneg rp.A_red]
  have hqL := (chart_hgt_quad rp.fc n (a := aL) (z := Q v) (by linarith [rp.hA_red_le_Ac, rp.hA_red_pos]) hvZ).1
  have hgtL : avg v < g.hgt aL (Q v) := by
    have hsq : (aL - g.fold (Q v)) ^ 2 = rp.A_red ^ 2 / 4 := by dsimp only [aL]; ring
    change (5 / 12 : ℝ) * (aL - g.fold (Q v)) ^ 2 ≤ g.hgt aL (Q v) - g.hgt (g.fold (Q v)) (Q v) at hqL
    rw [hsq] at hqL
    change avg v - g.hgt (g.fold (Q v)) (Q v) < _ at hht_lt
    linarith
  have hgtR : g.hgt (g.fold (Q v)) (Q v) ≤ avg v := by
    change 0 ≤ avg v - g.hgt (g.fold (Q v)) (Q v) at hh; linarith
  have hcont : ContinuousOn (fun a => g.hgt a (Q v)) (Icc aL (g.fold (Q v))) := fun a ha =>
    (ContinuousAt.comp (g := fun q : ℝ × X => g.hgt q.1 q.2) (f := fun t : ℝ => (t, Q v))
      (chart_hgt_contDiffAt rp.fc n
        (abs_lt.mpr ⟨by linarith [(abs_le.mp haL_abs).1, ha.1, rp.hA_red_le_Ac, rp.fc.hA_eq, rp.fc.fb.hA₀_pos],
          by linarith [(abs_le.mp hf_le).2, ha.2, rp.hA_red_le_Ac, rp.fc.hA_eq, rp.fc.fb.hA₀_pos]⟩)
        hvZ).continuousAt
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  obtain ⟨a₀, ha₀_m, ha₀_eq⟩ := intermediate_value_Icc' (by dsimp only [aL]; linarith [rp.hA_red_pos] : aL ≤ g.fold (Q v))
    hcont ⟨hgtR, hgtL.le⟩
  have ha₀_abs : |a₀| < rp.A_red := abs_lt.mpr
    ⟨by linarith [(abs_le.mp haL_abs).1, ha₀_m.1, rp.hA_red_pos],
     by linarith [(abs_le.mp hf_le).2, ha₀_m.2, rp.hA_red_pos]⟩
  have ha₀_Ac : |a₀| < rp.fc.A_c := lt_of_lt_of_le ha₀_abs rp.hA_red_le_Ac
  have hch := chartOK_buildChart rp.fc n (B := ⟨0, 0, 0, 0⟩) (by simp [rp.fc.hA_pos]) rp.fc.hV_pos
  have hsp0 : speed p n g a₀ v = 0 := ((hch.2.2.2.2.2.2 v hv_in a₀ ha₀_Ac).2.1).mpr ha₀_eq.symm
  have hbr := branch_buildChart rp.fc n v hv_in a₀ ha₀_Ac ha₀_m.2 hsp0
  exact ⟨hbr.2, by rwa [hbr.1]⟩

private lemma norm_lower_bounds {p : Model} (rp : ReducedParams p) (n : ℕ) {v : X}
    (hvn : ‖v‖ < rp.V_red) (hQn : ‖Q v‖ < rp.Z_red) (ha : |(buildChart rp.fc n).low v| < rp.A_red) :
    ‖(buildChart rp.fc n).lower v‖ < rp.R_G ∧ ‖(buildChart rp.fc n).lower v‖ < rp.R_F ∧
    ‖(buildChart rp.fc n).lower v - flat ((buildChart rp.fc n).low v)‖ ≤ rp.fc.fb.gp.C_v * ‖Q v‖ := by
  let g := buildChart rp.fc n
  have hvR : ‖v‖ < rp.fc.fb.gp.R_g := lt_of_lt_of_le hvn (rp.hV_red_le_V0.trans (rp.fc.fb.hV₀_le.trans rp.fc.fb.gp.hV_le_R))
  have hfl : ‖g.fluct (g.low v) v‖ ≤ rp.fc.fb.gp.C_v * ‖Q v‖ :=
    norm_graphFluct_le_Q rp.fc.fb.hL rp.fc.fb.gp n (g.low v) hvR
  have hnorm : ‖g.lower v‖ ≤ |g.low v| + rp.fc.fb.gp.C_v * ‖Q v‖ := by
    calc ‖g.lower v‖ = ‖flat (g.low v) + g.fluct (g.low v) v‖ := rfl
      _ ≤ |g.low v| + ‖g.fluct (g.low v) v‖ := (norm_add_le _ _).trans_eq (by rw [norm_flat])
      _ ≤ |g.low v| + rp.fc.fb.gp.C_v * ‖Q v‖ := add_le_add_right hfl _
  have hCZ_RG : rp.fc.fb.gp.C_v * ‖Q v‖ < rp.R_G / 4 := by
    have h1 := mul_lt_mul_of_pos_left hQn (by have := rp.fc.fb.gp.hC_v_pos; positivity : 0 < rp.fc.fb.gp.C_v + 1)
    nlinarith [rp.hZ_red_RG, norm_nonneg (Q v)]
  have hCZ_RF : rp.fc.fb.gp.C_v * ‖Q v‖ < rp.R_F / 4 := by
    have h1 := mul_lt_mul_of_pos_left hQn (by have := rp.fc.fb.gp.hC_v_pos; positivity : 0 < rp.fc.fb.gp.C_v + 1)
    nlinarith [rp.hZ_red_RF, norm_nonneg (Q v)]
  refine ⟨by linarith [rp.hA_red_le_RG, rp.hR_G_pos], by linarith [rp.hA_red_le_RF, rp.hR_F_pos], ?_⟩
  simpa [Chart.lower, Chart.U] using hfl

lemma norm_Q_slow_le {p : Model} (rp : ReducedParams p) (n : ℕ) {v : X}
    (hvn : ‖v‖ < rp.V_red) (hQn : ‖Q v‖ < rp.Z_red) (ha : |(buildChart rp.fc n).low v| < rp.A_red) :
    ‖Q (slow p n (buildChart rp.fc n) v)‖ ≤ rp.L_S * ‖Q v‖ ∧
    ‖slow p n (buildChart rp.fc n) v‖ ≤ 1 + rp.L_S * ‖Q v‖ := by
  let g := buildChart rp.fc n
  obtain ⟨hu_RG, _, hdiff_u⟩ := norm_lower_bounds rp n hvn hQn ha
  have hv_RG : ‖v‖ < rp.R_G := lt_of_lt_of_le hvn (rp.hV_red_le_RG.trans (by linarith [rp.hR_G_pos]))
  have hbar_v : ‖flat (avg v)‖ < rp.R_G := by
    rw [norm_flat]; exact lt_of_le_of_lt (lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) v 0) hv_RG
  have hbar_u : ‖flat (g.low v)‖ < rp.R_G := by
    rw [norm_flat]; exact lt_of_lt_of_le ha (rp.hA_red_le_RG.trans (by linarith [rp.hR_G_pos]))
  have hlip := rp.hG_lip n (g.lower v) v (flat (g.low v)) (flat (avg v)) hu_RG hv_RG hbar_u hbar_v
  have hdiff_v : ‖v - flat (avg v)‖ = ‖Q v‖ := rfl
  have hmax : max ‖g.lower v - flat (g.low v)‖ ‖v - flat (avg v)‖ ≤ (rp.fc.fb.gp.C_v + 1) * ‖Q v‖ := by
    rw [hdiff_v]; exact max_le (by nlinarith [rp.fc.fb.gp.hC_v_pos, norm_nonneg (Q v)])
      (by nlinarith [rp.fc.fb.gp.hC_v_pos, norm_nonneg (Q v)])
  have hQ_eq : Q (slow p n g v) = Q (G p n 0 (g.lower v) v - G p n 0 (flat (g.low v)) (flat (avg v))) := by
    rw [← QCLM_eq_Q (G p n 0 (g.lower v) v - _), map_sub, QCLM_eq_Q, QCLM_eq_Q,
      Q_G_flat_eq_zero rp.fc.fb.hL n, sub_zero]; rfl
  have hQ_bd : ‖Q (slow p n g v)‖ ≤ rp.L_S * ‖Q v‖ := by
    rw [hQ_eq]
    calc _ ≤ ‖G p n 0 (g.lower v) v - G p n 0 (flat (g.low v)) (flat (avg v))‖ := norm_Q_le _
      _ ≤ rp.L_G * ((rp.fc.fb.gp.C_v + 1) * ‖Q v‖) := hlip.trans (mul_le_mul_of_nonneg_left hmax (by linarith [rp.hL_G_ge]))
      _ ≤ rp.L_S * ‖Q v‖ := by rw [rp.hL_S_eq]; nlinarith [norm_nonneg (Q v)]
  have havg_s : avg (slow p n g v) = -1 := avg_G p n 0 (g.lower v) v
  have hs_bd : ‖slow p n g v‖ ≤ 1 + rp.L_S * ‖Q v‖ := by
    have hd : slow p n g v = flat (avg (slow p n g v)) + Q (slow p n g v) := by simp [Q]
    calc ‖slow p n g v‖ = ‖flat (-1) + Q (slow p n g v)‖ := by rw [← havg_s, ← hd]
      _ ≤ ‖flat (-1)‖ + ‖Q (slow p n g v)‖ := norm_add_le _ _
      _ = 1 + ‖Q (slow p n g v)‖ := by rw [norm_flat]; norm_num
      _ ≤ 1 + rp.L_S * ‖Q v‖ := by linarith
  exact ⟨hQ_bd, hs_bd⟩

private lemma slow_diff_by_low {p : Model} (rp : ReducedParams p) (n : ℕ) {v₁ v₂ : X}
    (hv₁ : ‖v₁‖ < rp.V_red) (hv₂ : ‖v₂‖ < rp.V_red)
    (hQ₁ : ‖Q v₁‖ < rp.Z_red) (hQ₂ : ‖Q v₂‖ < rp.Z_red)
    (ha₁ : |(buildChart rp.fc n).low v₁| < rp.A_red) (ha₂ : |(buildChart rp.fc n).low v₂| < rp.A_red) :
    ‖slow p n (buildChart rp.fc n) v₁ - slow p n (buildChart rp.fc n) v₂‖ ≤
      rp.L_G * (2 + rp.fc.fb.gp.C_v) *
        (|(buildChart rp.fc n).low v₁ - (buildChart rp.fc n).low v₂| + ‖v₁ - v₂‖) := by
  let g := buildChart rp.fc n
  obtain ⟨hu₁, _, _⟩ := norm_lower_bounds rp n hv₁ hQ₁ ha₁
  obtain ⟨hu₂, _, _⟩ := norm_lower_bounds rp n hv₂ hQ₂ ha₂
  have hv₁_R : ‖v₁‖ < rp.R_G := lt_of_lt_of_le hv₁ (rp.hV_red_le_RG.trans (by linarith [rp.hR_G_pos]))
  have hv₂_R : ‖v₂‖ < rp.R_G := lt_of_lt_of_le hv₂ (rp.hV_red_le_RG.trans (by linarith [rp.hR_G_pos]))
  have h1R : ‖v₁‖ < rp.fc.fb.gp.R_g := lt_of_lt_of_le hv₁ (rp.hV_red_le_V0.trans (rp.fc.fb.hV₀_le.trans rp.fc.fb.gp.hV_le_R))
  have h2R : ‖v₂‖ < rp.fc.fb.gp.R_g := lt_of_lt_of_le hv₂ (rp.hV_red_le_V0.trans (rp.fc.fb.hV₀_le.trans rp.fc.fb.gp.hV_le_R))
  have hdu : ‖g.lower v₁ - g.lower v₂‖ ≤ (2 + rp.fc.fb.gp.C_v) * (|g.low v₁ - g.low v₂| + ‖v₁ - v₂‖) := by
    have hfl_a := graphFluct_lipschitz_a rp.fc.fb.hL rp.fc.fb.gp n (g.low v₁) (g.low v₂) h1R
    have hfl_v := graphFluct_lipschitz_v rp.fc.fb.hL rp.fc.fb.gp n (g.low v₂) h1R h2R
    have htri : ‖g.lower v₁ - g.lower v₂‖ ≤ |g.low v₁ - g.low v₂| +
        ‖graphFluct p rp.fc.fb.hL rp.fc.fb.gp n (g.low v₁) v₁ - graphFluct p rp.fc.fb.hL rp.fc.fb.gp n (g.low v₂) v₁‖ +
        ‖graphFluct p rp.fc.fb.hL rp.fc.fb.gp n (g.low v₂) v₁ - graphFluct p rp.fc.fb.hL rp.fc.fb.gp n (g.low v₂) v₂‖ := by
      have hflat_sub : flat (g.low v₁) - flat (g.low v₂) = flat (g.low v₁ - g.low v₂) := by
        rw [← flatCLM_apply, ← flatCLM_apply, ← flatCLM_apply, map_sub]
      have heq : g.lower v₁ - g.lower v₂ = flat (g.low v₁ - g.low v₂) +
          (graphFluct p rp.fc.fb.hL rp.fc.fb.gp n (g.low v₁) v₁ - graphFluct p rp.fc.fb.hL rp.fc.fb.gp n (g.low v₂) v₁) +
          (graphFluct p rp.fc.fb.hL rp.fc.fb.gp n (g.low v₂) v₁ - graphFluct p rp.fc.fb.hL rp.fc.fb.gp n (g.low v₂) v₂) := by
        rw [← hflat_sub]; change (flat (g.low v₁) + graphFluct _ _ _ _ _ _) - (flat (g.low v₂) + graphFluct _ _ _ _ _ _) = _; abel
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans_eq (by rw [norm_flat])) _)
    have hCv := rp.fc.fb.gp.hC_v_pos
    nlinarith [abs_nonneg (g.low v₁ - g.low v₂), norm_nonneg (v₁ - v₂)]
  have hmax : max ‖g.lower v₁ - g.lower v₂‖ ‖v₁ - v₂‖ ≤
      (2 + rp.fc.fb.gp.C_v) * (|g.low v₁ - g.low v₂| + ‖v₁ - v₂‖) :=
    max_le hdu (by nlinarith [rp.fc.fb.gp.hC_v_pos, abs_nonneg (g.low v₁ - g.low v₂), norm_nonneg (v₁ - v₂)])
  exact (rp.hG_lip n (g.lower v₁) v₁ (g.lower v₂) v₂ hu₁ hv₁_R hu₂ hv₂_R).trans
    ((mul_le_mul_of_nonneg_left hmax (by linarith [rp.hL_G_ge] : 0 ≤ rp.L_G)).trans_eq (by ring))

lemma slow_holder_half {p : Model} (rp : ReducedParams p) (n : ℕ) {v₁ v₂ : X}
    (h₁ : onLower p n (buildChart rp.fc n) v₁) (h₂ : onLower p n (buildChart rp.fc n) v₂)
    (hv₁ : ‖v₁‖ < rp.V_red) (hv₂ : ‖v₂‖ < rp.V_red)
    (hQ₁ : ‖Q v₁‖ < rp.Z_red) (hQ₂ : ‖Q v₂‖ < rp.Z_red)
    (ha₁ : |(buildChart rp.fc n).low v₁| < rp.A_red) (ha₂ : |(buildChart rp.fc n).low v₂| < rp.A_red) :
    ‖slow p n (buildChart rp.fc n) v₁ - slow p n (buildChart rp.fc n) v₂‖ ≤
      rp.C_slow_H * Real.sqrt ‖v₁ - v₂‖ := by
  have hd1 : ‖v₁ - v₂‖ ≤ 1 := by linarith [norm_sub_le v₁ v₂, rp.hV_red_le_half]
  have hbase := slow_diff_by_low rp n hv₁ hv₂ hQ₁ hQ₂ ha₁ ha₂
  have hl := low_holder_half rp.fc n h₁ h₂
  have hsq : ‖v₁ - v₂‖ ≤ Real.sqrt ‖v₁ - v₂‖ := by
    have := Real.sqrt_le_sqrt (show ‖v₁ - v₂‖ ^ 2 ≤ ‖v₁ - v₂‖ by nlinarith [norm_nonneg (v₁ - v₂)])
    rwa [Real.sqrt_sq (norm_nonneg _)] at this
  have hsum : |(buildChart rp.fc n).low v₁ - (buildChart rp.fc n).low v₂| + ‖v₁ - v₂‖ ≤
      (Real.sqrt ((12 / 5 : ℝ) * (1 + 2 * rp.fc.fb.C_z)) + 2) * Real.sqrt ‖v₁ - v₂‖ := by
    linarith [Real.sqrt_nonneg ‖v₁ - v₂‖]
  rw [rp.hC_slow_H_eq]
  exact hbase.trans (by
    have hpos : 0 ≤ rp.L_G * (2 + rp.fc.fb.gp.C_v) := by
      have := rp.hL_G_ge; have := rp.fc.fb.gp.hC_v_pos; positivity
    exact (mul_le_mul_of_nonneg_left hsum hpos).trans_eq (by ring))

lemma slow_lipschitz_away {p : Model} (rp : ReducedParams p) (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {v₁ v₂ : X}
    (h₁ : onLower p n (buildChart rp.fc n) v₁) (h₂ : onLower p n (buildChart rp.fc n) v₂)
    (hv₁ : ‖v₁‖ < rp.V_red) (hv₂ : ‖v₂‖ < rp.V_red)
    (hQ₁ : ‖Q v₁‖ < rp.Z_red) (hQ₂ : ‖Q v₂‖ < rp.Z_red)
    (ha₁ : |(buildChart rp.fc n).low v₁| < rp.A_red) (ha₂ : |(buildChart rp.fc n).low v₂| < rp.A_red)
    (hh₁ : ε ≤ (buildChart rp.fc n).height v₁) (hh₂ : ε ≤ (buildChart rp.fc n).height v₂) :
    ‖slow p n (buildChart rp.fc n) v₁ - slow p n (buildChart rp.fc n) v₂‖ ≤
      (rp.C_slow_L / Real.sqrt ε) * ‖v₁ - v₂‖ := by
  have hbase := slow_diff_by_low rp n hv₁ hv₂ hQ₁ hQ₂ ha₁ ha₂
  have hl := low_lipschitz_away rp.fc n hε h₁ h₂ hh₁ hh₂
  have hsq1 : 1 ≤ 1 / Real.sqrt ε := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hε), one_mul]
    exact (Real.sqrt_le_sqrt hε1).trans_eq Real.sqrt_one
  have hsum : |(buildChart rp.fc n).low v₁ - (buildChart rp.fc n).low v₂| + ‖v₁ - v₂‖ ≤
      (((6 / 5 : ℝ) * Real.sqrt (11 / 4) * (1 + 2 * rp.fc.fb.C_z) + 2) / Real.sqrt ε) * ‖v₁ - v₂‖ := by
    have h1 : ‖v₁ - v₂‖ ≤ (2 / Real.sqrt ε) * ‖v₁ - v₂‖ := by
      have h2 : 2 / Real.sqrt ε = 2 * (1 / Real.sqrt ε) := by ring
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 2 / Real.sqrt ε) (norm_nonneg (v₁ - v₂))
      linarith
    calc _ ≤ (6 / 5 : ℝ) * Real.sqrt (11 / 4) * (1 + 2 * rp.fc.fb.C_z) / Real.sqrt ε * ‖v₁ - v₂‖ +
              (2 / Real.sqrt ε) * ‖v₁ - v₂‖ := add_le_add hl h1
      _ = _ := by ring
  rw [rp.hC_slow_L_eq]
  exact hbase.trans (by
    have hpos : 0 ≤ rp.L_G * (2 + rp.fc.fb.gp.C_v) := by
      have := rp.hL_G_ge; have := rp.fc.fb.gp.hC_v_pos; positivity
    exact (mul_le_mul_of_nonneg_left hsum hpos).trans_eq (by ring))

private lemma height_lipschitz {p : Model} (rp : ReducedParams p) (n : ℕ) {v₁ v₂ : X}
    (hQ₁ : ‖Q v₁‖ < rp.Z_red) (hQ₂ : ‖Q v₂‖ < rp.Z_red) :
    |(buildChart rp.fc n).height v₁ - (buildChart rp.fc n).height v₂| ≤
      (1 + 2 * rp.fc.fb.C_z) * ‖v₁ - v₂‖ := by
  have hm := hgt_min_lipschitz rp.fc n (lt_of_lt_of_le hQ₁ rp.hZ_red_le_Zc) (lt_of_lt_of_le hQ₂ rp.hZ_red_le_Zc)
  have havg : |avg v₁ - avg v₂| ≤ ‖v₁ - v₂‖ := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (v₁ - v₂) 0
  have hQsub := norm_Q_sub_le v₁ v₂
  have hCz := rp.fc.fb.hC_z_pos
  change |(avg v₁ - (buildChart rp.fc n).hgt ((buildChart rp.fc n).fold (Q v₁)) (Q v₁)) -
      (avg v₂ - (buildChart rp.fc n).hgt ((buildChart rp.fc n).fold (Q v₂)) (Q v₂))| ≤ _
  have ht := abs_sub (avg v₁ - avg v₂)
    ((buildChart rp.fc n).hgt ((buildChart rp.fc n).fold (Q v₁)) (Q v₁) -
     (buildChart rp.fc n).hgt ((buildChart rp.fc n).fold (Q v₂)) (Q v₂))
  have hrew : (avg v₁ - (buildChart rp.fc n).hgt ((buildChart rp.fc n).fold (Q v₁)) (Q v₁)) -
      (avg v₂ - (buildChart rp.fc n).hgt ((buildChart rp.fc n).fold (Q v₂)) (Q v₂)) =
      (avg v₁ - avg v₂) -
      ((buildChart rp.fc n).hgt ((buildChart rp.fc n).fold (Q v₁)) (Q v₁) -
       (buildChart rp.fc n).hgt ((buildChart rp.fc n).fold (Q v₂)) (Q v₂)) := by ring
  rw [hrew]; nlinarith

private lemma norm_Av_le {p : Model} (rp : ReducedParams p) (n : ℕ) {a : ℝ} {v : X}
    (ha : |a| < rp.A_red) (hv : ‖v‖ < rp.V_red) (hQ : ‖Q v‖ < rp.Z_red) :
    ‖fderiv ℝ (speed p n (buildChart rp.fc n) a) v‖ ≤ rp.C_Av := by
  let g := buildChart rp.fc n
  have ha0 : |a| < rp.fc.fb.A₀ := by linarith [rp.hA_red_le_Ac, rp.fc.hA_eq, rp.fc.fb.hA₀_pos]
  have hv0 : ‖v‖ < rp.fc.fb.V₀ := lt_of_lt_of_le hv rp.hV_red_le_V0
  have hvR : ‖v‖ < rp.fc.fb.gp.R_g := lt_of_lt_of_le hv0 (rp.fc.fb.hV₀_le.trans rp.fc.fb.gp.hV_le_R)
  have hfl : ‖g.fluct a v‖ ≤ rp.fc.fb.gp.C_v * ‖Q v‖ :=
    norm_graphFluct_le_Q rp.fc.fb.hL rp.fc.fb.gp n a hvR
  have hCZ : rp.fc.fb.gp.C_v * ‖Q v‖ < rp.R_F / 4 := by
    have := mul_lt_mul_of_pos_left hQ (by have := rp.fc.fb.gp.hC_v_pos; positivity : 0 < rp.fc.fb.gp.C_v + 1)
    nlinarith [rp.hZ_red_RF, norm_nonneg (Q v)]
  have hu_RF : ‖g.U a v‖ < rp.R_F := by
    calc ‖g.U a v‖ ≤ |a| + ‖g.fluct a v‖ := (norm_add_le _ _).trans_eq (by rw [norm_flat])
      _ < rp.R_F := by linarith [rp.hA_red_le_RF, rp.hR_F_pos]
  have hv_RF : ‖v‖ < rp.R_F := lt_of_lt_of_le hv (rp.hV_red_le_RF.trans (by linarith [rp.hR_F_pos]))
  have hdiff : DifferentiableAt ℝ (speed p n g a) v :=
    (ContDiffAt.comp (g := fun q : ℝ × X => speed p n g q.1 q.2) (f := fun v' : X => (a, v'))
      v (contDiffAt_speed_five_chart rp.fc n ha0 hv0) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  refine norm_fderiv_le_of_local_lip (hC_Av_pos rp).le hdiff ?_
  have hU_c : ContinuousAt (fun v' => ‖g.U a v'‖) v :=
    continuous_norm.continuousAt.comp ((contDiffAt_graphU_five rp.fc.fb.hL rp.fc.fb.gp n a hvR).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id))
  filter_upwards [hU_c.eventually (gt_mem_nhds hu_RF), continuous_norm.continuousAt.eventually (gt_mem_nhds hv_RF),
    continuous_norm.continuousAt.eventually (gt_mem_nhds hvR)] with v' hu' hv' hv'R
  have hdu : ‖g.U a v' - g.U a v‖ ≤ rp.fc.fb.gp.C_v * ‖v' - v‖ := by
    have heq : g.U a v' - g.U a v = g.fluct a v' - g.fluct a v := by simp [Chart.U]
    rw [heq]; exact graphFluct_lipschitz_v rp.fc.fb.hL rp.fc.fb.gp n a hv'R hvR
  have hmax : max ‖g.U a v' - g.U a v‖ ‖v' - v‖ ≤ (rp.fc.fb.gp.C_v + 1) * ‖v' - v‖ :=
    max_le (by nlinarith [rp.fc.fb.gp.hC_v_pos, norm_nonneg (v' - v)])
      (by nlinarith [rp.fc.fb.gp.hC_v_pos, norm_nonneg (v' - v)])
  have havg_le : |avg (F p n 0 (g.U a v') v') - avg (F p n 0 (g.U a v) v)| ≤
      ‖F p n 0 (g.U a v') v' - F p n 0 (g.U a v) v‖ :=
    lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) _ 0
  rw [Real.norm_eq_abs, rp.hC_Av_eq]
  exact havg_le.trans ((rp.hF_lip n _ _ _ _ hu' hv' hu_RF hv_RF).trans
    ((mul_le_mul_of_nonneg_left hmax (by linarith [rp.hL_F_ge])).trans_eq (by ring)))

/-! ### 2. Small-deviation radius `d_red`, bootstrap, local extension, uniqueness -/

def C_y0 {p : Model} (_rp : ReducedParams p) (b : ℝ) : ℝ :=
  (Real.sqrt (b / 4))⁻¹ * (b + 1) + 6 * Real.sqrt (2 * b) + 1

def C_h0 {p : Model} (rp : ReducedParams p) (b : ℝ) : ℝ :=
  rp.C_slow_H * Real.sqrt (C_y0 rp b)

def d_red {p : Model} (rp : ReducedParams p) (b ρ : ℝ) : ℝ :=
  let M_Q := 6 / b + (3 / 2 : ℝ) * rp.L_S
  let K_tot := 2 * rp.fc.fb.C_z + rp.C_Av
  let d1 := min (min (rp.Z_red / 4) (rp.V_red / 8)) (min (b / 4) 1)
  let d2 := min (b / (16 * (2 * rp.fc.fb.C_z + 1))) (1 / (3 * rp.L_S))
  let d3 := 1 / (16 * K_tot * M_Q)
  let d4 := (1 / (128 * K_tot)) ^ 2 / (3 * rp.L_S * C_h0 rp b)
  let d5 := ρ / (3 * rp.C_f + 1)
  min (min (min d1 d2) (min d3 d4)) d5

lemma d_red_pos {p : Model} (rp : ReducedParams p) {b ρ : ℝ} (hb : 0 < b) (hρ : 0 < ρ) :
    0 < d_red rp b ρ := by
  have := rp.hZ_red_pos; have := rp.hV_red_pos; have := rp.fc.fb.hC_z_pos
  have := hL_S_pos rp; have := hC_Av_pos rp; have := hC_slow_H_pos rp; have := hC_f_pos rp
  have hCy : 0 < C_y0 rp b := by unfold C_y0; positivity
  have hCh : 0 < C_h0 rp b := by unfold C_h0; positivity
  unfold d_red; dsimp only; positivity

private lemma d_red_bounds {p : Model} (rp : ReducedParams p) {b ρ : ℝ}
    (hb : 0 < b) (hb_max : b < rp.b_max) (hρ : 0 < ρ) :
    let d := d_red rp b ρ
    2 * d < rp.Z_red ∧ b + 2 * d < rp.V_red ∧
    4 * (2 * rp.fc.fb.C_z + 1) * d ≤ b / 4 ∧ 3 * rp.L_S * d ≤ 1 ∧ d ≤ b / 4 ∧ d ≤ 1 ∧
    rp.C_f * ((3 / 2 : ℝ) * d) < ρ ∧
    (2 * rp.fc.fb.C_z + rp.C_Av) * ((6 / b + (3 / 2 : ℝ) * rp.L_S) * d +
      8 * Real.sqrt (3 * rp.L_S * d * C_h0 rp b)) < 1 / 4 := by
  set d := d_red rp b ρ
  have hd_pos : 0 < d := d_red_pos rp hb hρ
  have hd_d1 : d ≤ min (min (rp.Z_red / 4) (rp.V_red / 8)) (min (b / 4) 1) :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hd_d2 : d ≤ min (b / (16 * (2 * rp.fc.fb.C_z + 1))) (1 / (3 * rp.L_S)) :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hd_d3 : d ≤ 1 / (16 * (2 * rp.fc.fb.C_z + rp.C_Av) * (6 / b + (3 / 2 : ℝ) * rp.L_S)) :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd_d4 : d ≤ (1 / (128 * (2 * rp.fc.fb.C_z + rp.C_Av))) ^ 2 / (3 * rp.L_S * C_h0 rp b) :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hd_d5 : d ≤ ρ / (3 * rp.C_f + 1) := min_le_right _ _
  have hLS : 0 < rp.L_S := hL_S_pos rp
  have hAv : 0 < rp.C_Av := hC_Av_pos rp
  have hCz : 0 < rp.fc.fb.C_z := rp.fc.fb.hC_z_pos
  have hCf : 0 < rp.C_f := hC_f_pos rp
  have hK : 0 < 2 * rp.fc.fb.C_z + rp.C_Av := by positivity
  have hM : 0 < 6 / b + (3 / 2 : ℝ) * rp.L_S := by positivity
  have hCh : 0 < C_h0 rp b := by unfold C_h0 C_y0; have := hC_slow_H_pos rp; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : d ≤ rp.Z_red / 4 := hd_d1.trans ((min_le_left _ _).trans (min_le_left _ _)); linarith [rp.hZ_red_pos]
  · have : d ≤ rp.V_red / 8 := hd_d1.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith [rp.hb_max_V, rp.hV_red_pos]
  · have h := (le_div_iff₀' (by positivity : 0 < 16 * (2 * rp.fc.fb.C_z + 1))).mp (hd_d2.trans (min_le_left _ _))
    linarith
  · exact (le_div_iff₀' (by positivity : 0 < 3 * rp.L_S)).mp (hd_d2.trans (min_le_right _ _))
  · exact hd_d1.trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact hd_d1.trans ((min_le_right _ _).trans (min_le_right _ _))
  · have h := (le_div_iff₀' (by positivity : 0 < 3 * rp.C_f + 1)).mp hd_d5
    nlinarith
  · have h1 : (2 * rp.fc.fb.C_z + rp.C_Av) * ((6 / b + (3 / 2 : ℝ) * rp.L_S) * d) ≤ 1 / 16 := by
      have := (le_div_iff₀' (by positivity : 0 < 16 * (2 * rp.fc.fb.C_z + rp.C_Av) * (6 / b + (3 / 2 : ℝ) * rp.L_S))).mp hd_d3
      linarith
    have hsq : 3 * rp.L_S * d * C_h0 rp b ≤ (1 / (128 * (2 * rp.fc.fb.C_z + rp.C_Av))) ^ 2 := by
      have := (le_div_iff₀' (by positivity : 0 < 3 * rp.L_S * C_h0 rp b)).mp hd_d4
      linarith
    have hrt : Real.sqrt (3 * rp.L_S * d * C_h0 rp b) ≤ 1 / (128 * (2 * rp.fc.fb.C_z + rp.C_Av)) :=
      (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have h2 : (2 * rp.fc.fb.C_z + rp.C_Av) * (8 * Real.sqrt (3 * rp.L_S * d * C_h0 rp b)) ≤ 1 / 16 := by
      have := mul_le_mul_of_nonneg_left hrt (by positivity : 0 ≤ 8 * (2 * rp.fc.fb.C_z + rp.C_Av))
      have heq : 8 * (2 * rp.fc.fb.C_z + rp.C_Av) * (1 / (128 * (2 * rp.fc.fb.C_z + rp.C_Av))) = 1 / 16 := by
        field_simp [hK.ne']; ring
      linarith
    linarith

private lemma hgt_min_abs_le {p : Model} (rp : ReducedParams p) (n : ℕ) {z : X} (hz : ‖z‖ < rp.Z_red) :
    |(buildChart rp.fc n).hgt ((buildChart rp.fc n).fold z) z| ≤ 2 * rp.fc.fb.C_z * ‖z‖ := by
  let g := buildChart rp.fc n
  have hzZ : ‖z‖ < rp.fc.Z_c := lt_of_lt_of_le hz rp.hZ_red_le_Zc
  have h := hgt_min_lipschitz rp.fc n hzZ (by rw [norm_zero]; exact rp.fc.hZ_pos)
  have hf0 : g.fold 0 = 0 := (chartOK_buildChart rp.fc n (B := ⟨0, 0, 0, 0⟩) (by simp [rp.fc.hA_pos]) rp.fc.hV_pos).2.2.2.1
  have hh0 : g.hgt 0 0 = 0 := (chartOK_buildChart rp.fc n (B := ⟨0, 0, 0, 0⟩) (by simp [rp.fc.hA_pos]) rp.fc.hV_pos).2.2.2.2.1
  simpa [g, hf0, hh0] using h

private lemma geom_mean_le {x A B : ℝ} (hx : 0 ≤ x) (hA : x ≤ A) (hB : x ≤ B) :
    x ≤ Real.sqrt (A * B) := by
  have hsq : x ^ 2 ≤ A * B := by nlinarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq' (Real.sqrt_sq hx)

private def Good {p : Model} (rp : ReducedParams p) (n : ℕ) (b ρ : ℝ) (w₀ : X)
    (S : ℝ) (y : ℝ → X) : Prop :=
  let g := buildChart rp.fc n
  let d := d_red rp b ρ
  0 < S ∧ mild p n 1 0 (Icc 0 S) w₀ (fun t => slow p n g (y t)) y ∧
  ∀ t ∈ Icc 0 S, onLower p n g (y t) ∧ |g.low (y t)| < rp.A_red ∧
    0 < g.height (y t) ∧ ‖Q (y t)‖ ≤ (3 / 2 : ℝ) * d ∧ ‖y t‖ < rp.V_red

private lemma good_bootstrap {p : Model} (rp : ReducedParams p) (n : ℕ) {b ρ : ℝ}
    (hb : 0 < b) (hb_max : b < rp.b_max) (hρ : 0 < ρ)
    {w₀ : X} (havg0 : avg w₀ = b) (hQ0 : ‖Q w₀‖ < d_red rp b ρ)
    {S : ℝ} {y : ℝ → X} (_hS0 : 0 ≤ S) (hS_le : S ≤ 2 * b)
    (hm : mild p n 1 0 (Icc 0 S) w₀ (fun t => slow p n (buildChart rp.fc n) (y t)) y)
    (hdom : ∀ t ∈ Icc 0 S, onLower p n (buildChart rp.fc n) (y t) ∧
      |(buildChart rp.fc n).low (y t)| < rp.A_red ∧ ‖Q (y t)‖ ≤ 2 * d_red rp b ρ) :
    ∀ t ∈ Icc 0 S, avg (y t) = b - t ∧ ‖Q (y t)‖ ≤ (3 / 2 : ℝ) * d_red rp b ρ ∧ ‖y t‖ < rp.V_red := by
  let g := buildChart rp.fc n
  set d := d_red rp b ρ
  obtain ⟨hdZ, hdV, _, _, _, _, _, _⟩ := d_red_bounds rp hb hb_max hρ
  have hd_pos : 0 < d := d_red_pos rp hb hρ
  have hLS : 0 < rp.L_S := hL_S_pos rp
  intro t ht
  have havg_t : avg (y t) = b - t := by
    have h := avg_mild (by norm_num : (0 : ℝ) ≤ 1) ht.1 ht hm
    rw [havg0] at h
    have hi : ∫ r in (0 : ℝ)..t, avg (slow p n g (y r)) = -t := by
      have heq : ∫ r in (0 : ℝ)..t, avg (slow p n g (y r)) = ∫ _r in (0 : ℝ)..t, (-1 : ℝ) :=
        intervalIntegral.integral_congr fun r _ => avg_G p n 0 (g.lower (y r)) (y r)
      rw [heq, intervalIntegral.integral_const, smul_eq_mul]; ring
    linarith
  have hQ_t : ‖Q (y t)‖ ≤ (3 / 2 : ℝ) * d := by
    obtain ⟨_, hint, heq⟩ := hm.2.2 t ht
    dsimp only at hint heq
    have hQeq : Q (y t) = heat p (1 * (t - 0)) (Q w₀) +
        ∫ r in (0 : ℝ)..t, heat p (1 * (t - r)) (Q (slow p n g (y r))) := by
      have hQc := QCLM.intervalIntegral_comp_comm hint
      rw [← QCLM_eq_Q (y t), heq, map_add, QCLM_eq_Q,
        Q_heat_comm_nonneg p (by linarith [ht.1]), ← hQc]
      congr 1; refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => ?_)
      rw [uIoc_of_le ht.1] at hr
      rw [QCLM_eq_Q, Q_heat_comm_nonneg p (by linarith [hr.2])]
    rw [hQeq]
    have h1 : ‖heat p (1 * (t - 0)) (Q w₀)‖ ≤ d :=
      (norm_heat_le p (by linarith [ht.1]) _).trans hQ0.le
    have h2 : ‖∫ r in (0 : ℝ)..t, heat p (1 * (t - r)) (Q (slow p n g (y r)))‖ ≤ t * (rp.L_S * (2 * d)) := by
      have hiQ : IntervalIntegrable (fun r => heat p (1 * (t - r)) (Q (slow p n g (y r)))) volume 0 t := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at hint ⊢
        have hc := QCLM.integrable_comp hint
        exact IntegrableOn.congr_fun hc (fun r hr => by
          rw [QCLM_eq_Q, Q_heat_comm_nonneg p (by linarith [hr.2])]) measurableSet_Ioc
      refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
      calc _ ≤ ∫ _r in (0 : ℝ)..t, rp.L_S * (2 * d) :=
            intervalIntegral.integral_mono_on ht.1 hiQ.norm intervalIntegrable_const fun r hr => by
              have hrm : r ∈ Icc 0 S := ⟨hr.1, hr.2.trans ht.2⟩
              have hdom_r := hdom r hrm
              have hnorm_r : ‖y r‖ < rp.V_red := by
                have havg_r : avg (y r) = b - r := by
                  have h := avg_mild (by norm_num : (0 : ℝ) ≤ 1) hr.1 hrm hm
                  rw [havg0] at h
                  have heq_r : ∫ u in (0 : ℝ)..r, avg (slow p n g (y u)) = ∫ _u in (0 : ℝ)..r, (-1 : ℝ) :=
                    intervalIntegral.integral_congr fun u _ => avg_G p n 0 (g.lower (y u)) (y u)
                  rw [heq_r, intervalIntegral.integral_const, smul_eq_mul] at h; linarith
                have habs_r : |b - r| ≤ b := abs_le.mpr ⟨by linarith [hr.1, hr.2, ht.2, hS_le], by linarith [hr.1]⟩
                calc ‖y r‖ = ‖flat (avg (y r)) + Q (y r)‖ := by simp [Q]
                  _ ≤ |avg (y r)| + ‖Q (y r)‖ := (norm_add_le _ _).trans_eq (by rw [norm_flat])
                  _ ≤ b + 2 * d := by rw [havg_r]; linarith [habs_r, hdom_r.2.2]
                  _ < rp.V_red := hdV
              exact (norm_heat_le p (by linarith [hr.2]) _).trans
                ((norm_Q_slow_le rp n hnorm_r (lt_of_le_of_lt hdom_r.2.2 hdZ) hdom_r.2.1).1.trans
                  (mul_le_mul_of_nonneg_left hdom_r.2.2 hLS.le))
        _ = t * (rp.L_S * (2 * d)) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hSL : t * rp.L_S ≤ 1 / 4 := by
      have hbl : b * rp.L_S ≤ 1 / 8 := by
        have := (le_div_iff₀' (by positivity : 0 < 8 * rp.L_S)).mp (hb_max.le.trans rp.hb_max_LS); linarith
      nlinarith [ht.2, hS_le]
    calc _ ≤ ‖heat p (1 * (t - 0)) (Q w₀)‖ + _ := norm_add_le _ _
      _ ≤ d + t * (rp.L_S * (2 * d)) := add_le_add h1 h2
      _ ≤ (3 / 2 : ℝ) * d := by nlinarith
  have hnorm_t : ‖y t‖ < rp.V_red := by
    have habs_t : |b - t| ≤ b := abs_le.mpr ⟨by linarith [ht.1, ht.2, hS_le], by linarith [ht.1]⟩
    calc ‖y t‖ = ‖flat (avg (y t)) + Q (y t)‖ := by simp [Q]
      _ ≤ |avg (y t)| + ‖Q (y t)‖ := (norm_add_le _ _).trans_eq (by rw [norm_flat])
      _ ≤ b + 2 * d := by rw [havg_t]; linarith [habs_t, hQ_t]
      _ < rp.V_red := hdV
  exact ⟨havg_t, hQ_t, hnorm_t⟩

private lemma local_step {p : Model} (rp : ReducedParams p) (n : ℕ) {b ρ : ℝ}
    (hb : 0 < b) (hb_max : b < rp.b_max) (hρ : 0 < ρ)
    {s : ℝ} (hs : s ∈ Icc 0 ((5 / 4 : ℝ) * b)) {y_s : X}
    (hproj : proj n y_s = y_s) (havg : avg y_s = b - s)
    (hQ : ‖Q y_s‖ ≤ (3 / 2 : ℝ) * d_red rp b ρ) (hh : 0 < (buildChart rp.fc n).height y_s) :
    ∃ δ > (0 : ℝ), ∃ y_loc : ℝ → X,
      mild p n 1 s (Icc s (s + δ)) y_s (fun t => slow p n (buildChart rp.fc n) (y_loc t)) y_loc ∧
      ∀ t ∈ Icc s (s + δ), onLower p n (buildChart rp.fc n) (y_loc t) ∧
        |(buildChart rp.fc n).low (y_loc t)| < rp.A_red ∧
        0 < (buildChart rp.fc n).height (y_loc t) ∧ ‖Q (y_loc t)‖ ≤ 2 * d_red rp b ρ := by
  let g := buildChart rp.fc n
  set d := d_red rp b ρ
  obtain ⟨hdZ, hdV, _, hdLS, _, _, _, _⟩ := d_red_bounds rp hb hb_max hρ
  have hd_pos : 0 < d := d_red_pos rp hb hρ
  let ε := min 1 (g.height y_s / 2)
  have hε_pos : 0 < ε := lt_min one_pos (by linarith)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  let R := min (ε / (4 * (1 + 2 * rp.fc.fb.C_z))) (min (rp.V_red / 4) (d / 2))
  have hR_pos : 0 < R := lt_min (by have := rp.fc.fb.hC_z_pos; positivity) (lt_min (by linarith [rp.hV_red_pos]) (by linarith))
  let Lip := rp.C_slow_L / Real.sqrt ε
  have hLip_pos : 0 < Lip := div_pos (hC_slow_L_pos rp) (Real.sqrt_pos.mpr hε_pos)
  let N : X → X := fun u => slow p n g (proj n u)
  have hball : ∀ u : X, ‖u - y_s‖ ≤ R →
      ‖proj n u‖ < rp.V_red ∧ ‖Q (proj n u)‖ < rp.Z_red ∧ ε ≤ g.height (proj n u) ∧
      onLower p n g (proj n u) ∧ |g.low (proj n u)| < rp.A_red ∧ ‖Q (proj n u)‖ ≤ 2 * d := fun u hu => by
    have hpu_sub : ‖proj n u - y_s‖ ≤ R := by
      rw [← hproj, ← projCLM_eq_proj n u, ← projCLM_eq_proj n y_s, ← map_sub, projCLM_eq_proj]; exact (norm_proj_le n _).trans hu
    have hQu_sub : ‖Q (proj n u) - Q y_s‖ ≤ R := (norm_Q_sub_le _ _).trans hpu_sub
    have hRd : R ≤ d / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hQ2d : ‖Q (proj n u)‖ ≤ 2 * d := by
      have ht := norm_add_le (Q (proj n u) - Q y_s) (Q y_s); rw [sub_add_cancel] at ht; linarith
    have hQZ : ‖Q (proj n u)‖ < rp.Z_red := lt_of_le_of_lt hQ2d hdZ
    have hys_norm : ‖y_s‖ ≤ b + (3 / 2 : ℝ) * d := by
      have habs_s : |b - s| ≤ b := abs_le.mpr ⟨by linarith [hs.1, hs.2, hb], by linarith [hs.1]⟩
      calc ‖y_s‖ = ‖flat (avg y_s) + Q y_s‖ := by simp [Q]
        _ ≤ |avg y_s| + ‖Q y_s‖ := (norm_add_le _ _).trans_eq (by rw [norm_flat])
        _ ≤ b + (3 / 2 : ℝ) * d := by rw [havg]; linarith [habs_s, hQ]
    have hpuV : ‖proj n u‖ < rp.V_red := by
      have ht := norm_add_le (proj n u - y_s) y_s; rw [sub_add_cancel] at ht; linarith
    have hysQ : ‖Q y_s‖ < rp.Z_red := by linarith
    have hhd := height_lipschitz rp n hQZ hysQ
    have hR_hgt : (1 + 2 * rp.fc.fb.C_z) * R ≤ ε / 4 := by
      have hR_le : R ≤ ε / (4 * (1 + 2 * rp.fc.fb.C_z)) := min_le_left _ _
      have h := (le_div_iff₀' (by have := rp.fc.fb.hC_z_pos; positivity : 0 < 4 * (1 + 2 * rp.fc.fb.C_z))).mp hR_le
      linarith
    have hhe : ε ≤ g.height (proj n u) := by
      have h1 : ε ≤ g.height y_s / 2 := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_left hpu_sub (by have := rp.fc.fb.hC_z_pos; positivity : 0 ≤ 1 + 2 * rp.fc.fb.C_z)
      linarith [(abs_le.mp hhd).1]
    have ⟨hon, hal⟩ := onLower_of_height_nonneg rp n (proj_idem n u) hpuV hQZ (by linarith)
    exact ⟨hpuV, hQZ, hhe, hon, hal, hQ2d⟩
  have hproj_N : ∀ u : X, proj n (N u) = N u := fun u => by
    change proj n (flat (-1) + proj n (Q (bundle (pointwise p p.g 0 _ _)))) = _
    rw [← projCLM_eq_proj, map_add, projCLM_eq_proj, projCLM_eq_proj, proj_idem]
    congr 1; ext j; rw [proj_apply, flat_apply]
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj]
  have hN_lip : ∀ u₁ u₂ : X, ‖u₁ - y_s‖ ≤ R → ‖u₂ - y_s‖ ≤ R → ‖N u₁ - N u₂‖ ≤ Lip * ‖u₁ - u₂‖ := by
    intro u₁ u₂ hu₁ hu₂
    obtain ⟨hv₁, hQ₁, hh₁, hon₁, ha₁, _⟩ := hball u₁ hu₁
    obtain ⟨hv₂, hQ₂, hh₂, hon₂, ha₂, _⟩ := hball u₂ hu₂
    have hs := slow_lipschitz_away rp n hε_pos hε_le1 hon₁ hon₂ hv₁ hv₂ hQ₁ hQ₂ ha₁ ha₂ hh₁ hh₂
    have hp : ‖proj n u₁ - proj n u₂‖ ≤ ‖u₁ - u₂‖ := by
      rw [← projCLM_eq_proj, ← projCLM_eq_proj, ← map_sub, projCLM_eq_proj]; exact norm_proj_le n _
    exact hs.trans (mul_le_mul_of_nonneg_left hp hLip_pos.le)
  have hN_bd : ∀ u : X, ‖u - y_s‖ ≤ R → ‖N u‖ ≤ 2 := fun u hu => by
    obtain ⟨hv, hQ, _, _, ha, hQ2d⟩ := hball u hu
    have h := (norm_Q_slow_le rp n hv hQ ha).2
    have := mul_le_mul_of_nonneg_left hQ2d (hL_S_pos rp).le
    linarith
  have hhc' : ContinuousWithinAt (fun t : ℝ => heat p (1 * (t - s)) y_s) (Ici s) s :=
    continuousOn_heat_apply_pair p (s := fun t => 1 * (t - s)) (u := fun _ => y_s) (A := Ici s)
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
      (fun t (ht : s ≤ t) => by linarith) continuousOn_const s (Set.mem_Ici.mpr le_rfl)
  rw [Metric.continuousWithinAt_iff] at hhc'
  obtain ⟨δ₀, hδ₀, hδ₀_bd⟩ := hhc' (R / 2) (by linarith)
  let δ := min (δ₀ / 2) (min (R / 4) (min (1 / (2 * Lip)) (b / 4)))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (lt_min (by positivity) (by linarith)))
  have hsmall_R : ∀ t ∈ Icc s (s + δ), ‖heat p (1 * (t - s)) y_s - y_s‖ + δ * 2 ≤ R := fun t ht => by
    have h1 : ‖heat p (1 * (t - s)) y_s - y_s‖ ≤ R / 2 := by
      have hd_t : dist t s < δ₀ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        have : δ ≤ δ₀ / 2 := min_le_left _ _; linarith [ht.2]
      have h := hδ₀_bd ht.1 hd_t
      rw [dist_eq_norm, show 1 * (s - s) = 0 by ring, heat_zero] at h; exact h.le
    have h2 : δ ≤ R / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hsmall_K : δ * Lip ≤ 1 / 2 := by
    have h : δ ≤ 1 / (2 * Lip) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := (le_div_iff₀' (by positivity : 0 < 2 * Lip)).mp h
    linarith
  obtain ⟨y_loc, hm_loc, hbd_loc⟩ := mild_picard_exist (p := p) (n := n) (d := 1) (s := s) (δ := δ)
    (R := R) (Lip := Lip) (M := 2) (y₀ := y_s) (N := N)
    zero_le_one hδ_pos hR_pos hLip_pos.le (by norm_num) hproj hproj_N hN_lip hN_bd hsmall_R hsmall_K
  refine ⟨δ, hδ_pos, y_loc, ?_, fun t ht => ?_⟩
  · refine ⟨hm_loc.1, hm_loc.2.1, fun t ht => ?_⟩
    obtain ⟨hpr, hi, heq⟩ := hm_loc.2.2 t ht
    have hpt : ∀ r ∈ Ioc s t, N (y_loc r) = slow p n g (y_loc r) := fun r hr => by
      dsimp only [N]; exact congrArg (slow p n g) (hm_loc.2.2 r ⟨hr.1.le, hr.2.trans ht.2⟩).1
    have hIeq : ∫ r in s..t, heat p (1 * (t - r)) (N (y_loc r)) =
        ∫ r in s..t, heat p (1 * (t - r)) (slow p n g (y_loc r)) :=
      intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => by
        rw [uIoc_of_le ht.1] at hr; exact congrArg (heat p (1 * (t - r))) (hpt r hr))
    have hi' : IntervalIntegrable (fun r => heat p (1 * (t - r)) (slow p n g (y_loc r))) volume s t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at hi ⊢
      exact IntegrableOn.congr_fun hi (fun r hr => congrArg (heat p (1 * (t - r))) (hpt r hr)) measurableSet_Ioc
    exact ⟨hpr, hi', by rw [heq, hIeq]⟩
  · have hb_t := hball (y_loc t) (hbd_loc t ht)
    rw [(hm_loc.2.2 t ht).1] at hb_t
    exact ⟨hb_t.2.2.2.1, hb_t.2.2.2.2.1, lt_of_lt_of_le hε_pos hb_t.2.2.1, hb_t.2.2.2.2.2⟩

private lemma duhamel_congr {p : Model} {s t : ℝ} (hst : s ≤ t) {f₁ f₂ : ℝ → X}
    (h : ∀ r ∈ Ioc s t, f₁ r = f₂ r)
    (hi : IntervalIntegrable (fun r => heat p (1 * (t - r)) (f₁ r)) volume s t) :
    IntervalIntegrable (fun r => heat p (1 * (t - r)) (f₂ r)) volume s t ∧
    ∫ r in s..t, heat p (1 * (t - r)) (f₁ r) = ∫ r in s..t, heat p (1 * (t - r)) (f₂ r) := by
  refine ⟨?_, intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => by
    rw [uIoc_of_le hst] at hr; exact congrArg (heat p (1 * (t - r))) (h r hr))⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst] at hi ⊢
  exact IntegrableOn.congr_fun hi (fun r hr => congrArg (heat p (1 * (t - r))) (h r hr)) measurableSet_Ioc

private lemma height_continuousOn_of_mild {p : Model} (rp : ReducedParams p) (n : ℕ) {I : Set ℝ} {y : ℝ → X}
    (hc : ContinuousOn y I) (hQ : ∀ t ∈ I, ‖Q (y t)‖ < rp.Z_red) :
    ContinuousOn (fun t => (buildChart rp.fc n).height (y t)) I := fun t ht => by
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hL : 0 < 1 + 2 * rp.fc.fb.C_z := by have := rp.fc.fb.hC_z_pos; positivity
  obtain ⟨δ, hδ, hbd⟩ := Metric.continuousWithinAt_iff.mp (hc t ht) (ε / (1 + 2 * rp.fc.fb.C_z)) (div_pos hε hL)
  refine ⟨δ, hδ, fun s hs hds => ?_⟩
  rw [Real.dist_eq]
  have h1 := height_lipschitz rp n (hQ s hs) (hQ t ht)
  have h2 := hbd hs hds; rw [dist_eq_norm] at h2
  calc |(buildChart rp.fc n).height (y s) - (buildChart rp.fc n).height (y t)|
      ≤ (1 + 2 * rp.fc.fb.C_z) * ‖y s - y t‖ := h1
    _ < (1 + 2 * rp.fc.fb.C_z) * (ε / (1 + 2 * rp.fc.fb.C_z)) := mul_lt_mul_of_pos_left h2 hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

private lemma slow_continuousOn_of_good {p : Model} (rp : ReducedParams p) (n : ℕ) {I : Set ℝ} {y : ℝ → X}
    (hc : ContinuousOn y I)
    (hdom : ∀ t ∈ I, onLower p n (buildChart rp.fc n) (y t) ∧
      |(buildChart rp.fc n).low (y t)| < rp.A_red ∧ ‖y t‖ < rp.V_red ∧ ‖Q (y t)‖ < rp.Z_red) :
    ContinuousOn (fun t => slow p n (buildChart rp.fc n) (y t)) I := fun t ht => by
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hC : 0 < rp.C_slow_H := hC_slow_H_pos rp
  obtain ⟨δ, hδ, hbd⟩ := Metric.continuousWithinAt_iff.mp (hc t ht) ((ε / rp.C_slow_H) ^ 2) (by positivity)
  refine ⟨δ, hδ, fun s hs hds => ?_⟩
  rw [dist_eq_norm]
  have h1 := slow_holder_half rp n (hdom s hs).1 (hdom t ht).1 (hdom s hs).2.2.1 (hdom t ht).2.2.1
    (hdom s hs).2.2.2 (hdom t ht).2.2.2 (hdom s hs).2.1 (hdom t ht).2.1
  have h2 := hbd hs hds; rw [dist_eq_norm] at h2
  have hrt : Real.sqrt ‖y s - y t‖ < ε / rp.C_slow_H :=
    (Real.sqrt_lt_sqrt (norm_nonneg _) h2).trans_eq (Real.sqrt_sq (by positivity))
  calc _ ≤ rp.C_slow_H * Real.sqrt ‖y s - y t‖ := h1
    _ < rp.C_slow_H * (ε / rp.C_slow_H) := mul_lt_mul_of_pos_left hrt hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

private lemma good_unique {p : Model} (rp : ReducedParams p) (n : ℕ) {b ρ : ℝ}
    (hb : 0 < b) (hb_max : b < rp.b_max) (hρ : 0 < ρ) {w₀ : X}
    {S₁ S₂ : ℝ} {y₁ y₂ : ℝ → X}
    (h1 : Good rp n b ρ w₀ S₁ y₁) (h2 : Good rp n b ρ w₀ S₂ y₂) (hle : S₁ ≤ S₂) :
    ∀ t ∈ Icc 0 S₁, y₁ t = y₂ t := by
  let g := buildChart rp.fc n
  obtain ⟨hdZ, _, _, _, _, _, _, _⟩ := d_red_bounds rp hb hb_max hρ
  have hQ1 : ∀ t ∈ Icc 0 S₁, ‖Q (y₁ t)‖ < rp.Z_red := fun t ht =>
    lt_of_le_of_lt (h1.2.2 t ht).2.2.2.1 (by linarith [d_red_pos rp hb hρ])
  have hQ2 : ∀ t ∈ Icc 0 S₁, ‖Q (y₂ t)‖ < rp.Z_red := fun t ht =>
    lt_of_le_of_lt (h2.2.2 t ⟨ht.1, ht.2.trans hle⟩).2.2.2.1 (by linarith [d_red_pos rp hb hρ])
  have hhc : ContinuousOn (fun t => min (g.height (y₁ t)) (g.height (y₂ t))) (Icc 0 S₁) :=
    (height_continuousOn_of_mild rp n h1.2.1.2.1 hQ1).inf
      (height_continuousOn_of_mild rp n (h2.2.1.2.1.mono (Icc_subset_Icc_right hle)) hQ2)
  obtain ⟨t_m, htm_m, htm_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, h1.1.le⟩ hhc
  have hε0_pos : 0 < min (g.height (y₁ t_m)) (g.height (y₂ t_m)) :=
    lt_min (h1.2.2 t_m htm_m).2.2.1 (h2.2.2 t_m ⟨htm_m.1, htm_m.2.trans hle⟩).2.2.1
  let ε := min 1 (min (g.height (y₁ t_m)) (g.height (y₂ t_m)))
  have hε_pos : 0 < ε := lt_min one_pos hε0_pos
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  let K := rp.C_slow_L / Real.sqrt ε
  have hK_pos : 0 < K := div_pos (hC_slow_L_pos rp) (Real.sqrt_pos.mpr hε_pos)
  let φ : ℝ → ℝ := fun t => Real.exp (-2 * K * t) * ‖y₁ t - y₂ t‖
  have hφ_c : ContinuousOn φ (Icc 0 S₁) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((h1.2.1.2.1.sub (h2.2.1.2.1.mono (Icc_subset_Icc_right hle))).norm)
  obtain ⟨t₀, ht0_m, ht0_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, h1.1.le⟩ hφ_c
  set M_w := φ t₀
  have hMw_nn : 0 ≤ M_w := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hstep : M_w ≤ (1 / 2 : ℝ) * M_w := by
    obtain ⟨_, hi1, heq1⟩ := h1.2.1.2.2 t₀ ht0_m
    obtain ⟨_, hi2, heq2⟩ := h2.2.1.2.2 t₀ ⟨ht0_m.1, ht0_m.2.trans hle⟩
    dsimp only at hi1 hi2 heq1 heq2
    have hdiff : y₁ t₀ - y₂ t₀ = ∫ r in (0 : ℝ)..t₀, heat p (1 * (t₀ - r)) (slow p n g (y₁ r) - slow p n g (y₂ r)) := by
      rw [heq1, heq2, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => ?_)
      rw [uIoc_of_le ht0_m.1] at hr
      rw [← heatCLM_eq_heat p _ (by linarith [hr.2]), ← heatCLM_eq_heat p _ (by linarith [hr.2]),
        ← map_sub, heatCLM_eq_heat]
    have hnorm : ‖y₁ t₀ - y₂ t₀‖ ≤ ∫ r in (0 : ℝ)..t₀, K * M_w * Real.exp (2 * K * r) := by
      rw [hdiff]
      refine (intervalIntegral.norm_integral_le_integral_norm ht0_m.1).trans ?_
      have hi_sub : IntervalIntegrable (fun r => ‖heat p (1 * (t₀ - r)) (slow p n g (y₁ r) - slow p n g (y₂ r))‖) volume 0 t₀ := by
        have hi0 := (hi1.sub hi2).norm
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0_m.1] at hi0 ⊢
        refine IntegrableOn.congr_fun hi0 (fun r hr => ?_) measurableSet_Ioc
        change ‖heat p (1 * (t₀ - r)) (slow p n g (y₁ r)) - heat p (1 * (t₀ - r)) (slow p n g (y₂ r))‖ = _
        congr 1; rw [← heatCLM_eq_heat p _ (by linarith [hr.2]), ← heatCLM_eq_heat p _ (by linarith [hr.2]),
          ← map_sub, heatCLM_eq_heat]
      refine intervalIntegral.integral_mono_on ht0_m.1 hi_sub
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
        fun r hr => ?_
      have hrm : r ∈ Icc 0 S₁ := ⟨hr.1, hr.2.trans ht0_m.2⟩
      have hrm2 : r ∈ Icc 0 S₂ := ⟨hr.1, hrm.2.trans hle⟩
      have hmin_r : ε ≤ min (g.height (y₁ r)) (g.height (y₂ r)) :=
        (min_le_right _ _).trans (htm_min hrm)
      have hsl := slow_lipschitz_away rp n hε_pos hε_le1 (h1.2.2 r hrm).1 (h2.2.2 r hrm2).1
        (h1.2.2 r hrm).2.2.2.2 (h2.2.2 r hrm2).2.2.2.2 (hQ1 r hrm) (hQ2 r hrm)
        (h1.2.2 r hrm).2.1 (h2.2.2 r hrm2).2.1
        (hmin_r.trans (min_le_left _ _)) (hmin_r.trans (min_le_right _ _))
      have hφ_r : ‖y₁ r - y₂ r‖ ≤ M_w * Real.exp (2 * K * r) := by
        have hle_r : φ r ≤ M_w := ht0_max hrm
        calc ‖y₁ r - y₂ r‖ = Real.exp (2 * K * r) * φ r := by
              dsimp only [φ]; rw [← mul_assoc, ← Real.exp_add]; simp
          _ ≤ Real.exp (2 * K * r) * M_w := mul_le_mul_of_nonneg_left hle_r (Real.exp_pos _).le
          _ = M_w * Real.exp (2 * K * r) := mul_comm _ _
      exact (norm_heat_le p (by linarith [hr.2]) _).trans
        (hsl.trans ((mul_le_mul_of_nonneg_left hφ_r hK_pos.le).trans_eq (by ring)))
    have hint_exp : ∫ r in (0 : ℝ)..t₀, K * M_w * Real.exp (2 * K * r) =
        (M_w / 2) * (Real.exp (2 * K * t₀) - 1) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t₀)
        (f := fun r => (M_w / 2) * Real.exp (2 * K * r))
        (f' := fun r => K * M_w * Real.exp (2 * K * r))
        (fun r _ => ((((hasDerivAt_id r).const_mul (2 * K)).exp).const_mul (M_w / 2)).congr_deriv (by simp; ring))
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 t₀)
      rw [show (2 * K * (0 : ℝ)) = 0 by ring, Real.exp_zero, mul_one] at h; linarith
    rw [hint_exp] at hnorm
    have hmul := mul_le_mul_of_nonneg_left hnorm (Real.exp_pos (-2 * K * t₀)).le
    have hcancel : Real.exp (-2 * K * t₀) * Real.exp (2 * K * t₀) = 1 := by rw [← Real.exp_add]; simp
    have he1 : Real.exp (-2 * K * t₀) * ((M_w / 2) * (Real.exp (2 * K * t₀) - 1)) =
        (M_w / 2) * (1 - Real.exp (-2 * K * t₀)) := by
      calc _ = (M_w / 2) * (Real.exp (-2 * K * t₀) * Real.exp (2 * K * t₀) - Real.exp (-2 * K * t₀)) := by ring
        _ = _ := by rw [hcancel]
    have hpos_e := Real.exp_pos (-2 * K * t₀)
    change Real.exp (-2 * K * t₀) * ‖y₁ t₀ - y₂ t₀‖ ≤ (1 / 2) * M_w
    nlinarith
  have hMw0 : M_w = 0 := by linarith
  intro t ht
  have hle_t : φ t ≤ 0 := hMw0 ▸ ht0_max ht
  have hn0 : ‖y₁ t - y₂ t‖ = 0 := by
    have := mul_nonneg (Real.exp_pos (-2 * K * t)).le (norm_nonneg (y₁ t - y₂ t))
    have hpos := Real.exp_pos (-2 * K * t)
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hn0)

private lemma good_extend {p : Model} (rp : ReducedParams p) (n : ℕ) {b ρ : ℝ}
    (hb : 0 < b) (hb_max : b < rp.b_max) (hρ : 0 < ρ)
    {w₀ : X} (_hproj0 : proj n w₀ = w₀) (havg0 : avg w₀ = b) (hQ0 : ‖Q w₀‖ < d_red rp b ρ)
    {S : ℝ} {y : ℝ → X} (hS0 : 0 ≤ S) (hS_le : S ≤ (5 / 4 : ℝ) * b)
    (hm : mild p n 1 0 (Icc 0 S) w₀ (fun t => slow p n (buildChart rp.fc n) (y t)) y)
    (hdom : ∀ t ∈ Icc 0 S, onLower p n (buildChart rp.fc n) (y t) ∧
      |(buildChart rp.fc n).low (y t)| < rp.A_red ∧ 0 < (buildChart rp.fc n).height (y t) ∧
      ‖Q (y t)‖ ≤ (3 / 2 : ℝ) * d_red rp b ρ) :
    ∃ δ > (0 : ℝ), ∃ y' : ℝ → X, Good rp n b ρ w₀ (S + δ) y' := by
  let g := buildChart rp.fc n
  set d := d_red rp b ρ
  have hd_pos : 0 < d := d_red_pos rp hb hρ
  have hboot := good_bootstrap rp n hb hb_max hρ havg0 hQ0 hS0 (by linarith) hm
    (fun t ht => ⟨(hdom t ht).1, (hdom t ht).2.1, (hdom t ht).2.2.2.trans (by linarith)⟩)
  have hS_boot := hboot S ⟨hS0, le_rfl⟩
  have hproj_S : proj n (y S) = y S := (hm.2.2 S ⟨hS0, le_rfl⟩).1
  obtain ⟨δ, hδ_pos, y_loc, hm_loc, hloc_bd⟩ := local_step rp n hb hb_max hρ ⟨hS0, hS_le⟩
    hproj_S hS_boot.1 hS_boot.2.1 (hdom S ⟨hS0, le_rfl⟩).2.2.1
  let δ' := min δ (b / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (by linarith)
  have hm_loc' : mild p n 1 S (Icc S (S + δ')) (y S) (fun t => slow p n g (y_loc t)) y_loc :=
    mild_mono hm_loc (Icc_subset_Icc_right (by linarith [min_le_left δ (b / 2)]))
  let y' : ℝ → X := fun t => if t ≤ S then y t else y_loc t
  have hglue : mild p n 1 0 (Icc 0 (S + δ')) w₀ (fun t => slow p n g (y' t)) y' := by
    have h1 : mild p n 1 0 (Icc 0 S) w₀ (fun t => slow p n g (y' t)) y' := by
      refine ⟨by dsimp only [y']; rw [ite_eq_left hS0, hm.1], hm.2.1.congr fun t ht => by dsimp only [y']; rw [ite_eq_left ht.2], fun t ht => ?_⟩
      obtain ⟨hpr, hi, heq⟩ := hm.2.2 t ht
      obtain ⟨hi', hIeq⟩ := duhamel_congr (f₁ := fun r => slow p n g (y r)) (f₂ := fun r => slow p n g (y' r))
        ht.1 (fun r hr => congrArg (slow p n g) (by show y r = y' r; dsimp only [y']; rw [ite_eq_left (hr.2.trans ht.2)])) hi
      have hy't : y' t = y t := by dsimp only [y']; rw [ite_eq_left ht.2]
      exact ⟨by rw [hy't]; exact hpr, hi', by rw [hy't, heq, hIeq]⟩
    have h2 : mild p n 1 S (Icc S (S + δ')) (y' S) (fun t => slow p n g (y' t)) y' := by
      have hy'S : y' S = y S := by simp [y']
      have heq_on : ∀ t ∈ Icc S (S + δ'), y' t = y_loc t := fun t ht => by
        by_cases hts : t ≤ S
        · have : t = S := le_antisymm hts ht.1; subst this; rw [hy'S, hm_loc'.1]
        · simp [y', hts]
      refine ⟨rfl, hm_loc'.2.1.congr heq_on, fun t ht => ?_⟩
      obtain ⟨hpr, hi, heq⟩ := hm_loc'.2.2 t ht
      obtain ⟨hi', hIeq⟩ := duhamel_congr (f₁ := fun r => slow p n g (y_loc r)) (f₂ := fun r => slow p n g (y' r))
        ht.1 (fun r hr => congrArg (slow p n g) (heq_on r ⟨hr.1.le, hr.2.trans ht.2⟩).symm) hi
      exact ⟨by rw [heq_on t ht]; exact hpr, hi', by rw [heq_on t ht, hy'S, heq, hIeq]⟩
    exact mild_glue (by norm_num : (0 : ℝ) ≤ 1) hS0 (by linarith) h1 h2
  have hdom' : ∀ t ∈ Icc 0 (S + δ'), onLower p n g (y' t) ∧ |g.low (y' t)| < rp.A_red ∧
      0 < g.height (y' t) ∧ ‖Q (y' t)‖ ≤ 2 * d := fun t ht => by
    by_cases hts : t ≤ S
    · simp only [y', ite_eq_left hts]
      exact ⟨(hdom t ⟨ht.1, hts⟩).1, (hdom t ⟨ht.1, hts⟩).2.1, (hdom t ⟨ht.1, hts⟩).2.2.1,
        (hdom t ⟨ht.1, hts⟩).2.2.2.trans (by linarith)⟩
    · simp only [y', ite_eq_right hts]
      exact hloc_bd t ⟨le_of_not_ge hts, ht.2.trans (by linarith [min_le_left δ (b / 2)])⟩
  have hboot' := good_bootstrap rp n hb hb_max hρ havg0 hQ0 (by linarith)
    (by linarith [min_le_right δ (b / 2)]) hglue
    (fun t ht => ⟨(hdom' t ht).1, (hdom' t ht).2.1, (hdom' t ht).2.2.2⟩)
  exact ⟨δ', hδ'_pos, y', by linarith, hglue, fun t ht =>
    ⟨(hdom' t ht).1, (hdom' t ht).2.1, (hdom' t ht).2.2.1, (hboot' t ht).2.1, (hboot' t ht).2.2⟩⟩

/-! ### 3. Maximal contact path, endpoint velocity, transversality, and `simple` -/

private structure ContactSpec {p : Model} (rp : ReducedParams p) (B : Box) (n : ℕ) (w : X) (r : Contact) : Prop where
  hred : reduced p n (buildChart rp.fc n) r w
  hQ_path : ∀ t ∈ Icc 0 r.T, ‖Q (r.path t)‖ ≤ (3 / 2 : ℝ) * d_red rp B.b B.ρ
  hT_lo : (3 / 4 : ℝ) * B.b < r.T
  hT_hi : r.T < (5 / 4 : ℝ) * B.b
  havg_V : avg r.V = -1
  hQ_V : ‖Q r.V‖ ≤ (6 / B.b + (3 / 2 : ℝ) * rp.L_S) * d_red rp B.b B.ρ +
    8 * Real.sqrt (3 * rp.L_S * d_red rp B.b B.ρ * C_h0 rp B.b)
  htrans : fderiv ℝ (buildChart rp.fc n).height r.v r.V ≤ -(3 / 4 : ℝ)
  hnu : ν p n (buildChart rp.fc n) r ∈ Icc (1 / 4 : ℝ) (7 / 4)
  hkappa : κ p n (buildChart rp.fc n) r ∈ Icc (5 / 24 : ℝ) (33 / 8)

private lemma contact_endpoint_V {p : Model} (rp : ReducedParams p) (n : ℕ) {b ρ T : ℝ}
    {path : ℝ → X} {vStar : X}
    (hb0 : 0 < b) (hb_max : b < rp.b_max) (hρ : 0 < ρ)
    (hT_lo : (3 / 4 : ℝ) * b < T) (hT_hi : T < (5 / 4 : ℝ) * b)
    (hpT_eq : path T = vStar)
    (hm_half : mild p n 1 (T / 2) (Icc (T / 2) T) (path (T / 2)) (fun t => slow p n (buildChart rp.fc n) (path t)) path)
    (hslow_c : ContinuousOn (fun t => slow p n (buildChart rp.fc n) (path t)) (Icc (T / 2) T))
    (hpath_dom : ∀ t ∈ Icc (T / 2) T, onLower p n (buildChart rp.fc n) (path t) ∧
      |(buildChart rp.fc n).low (path t)| < rp.A_red ∧ ‖Q (path t)‖ ≤ (3 / 2 : ℝ) * d_red rp b ρ ∧ ‖path t‖ < rp.V_red)
    (hholder : ∀ r ∈ Icc (T / 2) T, ‖path r - vStar‖ ≤ C_y0 rp b * Real.sqrt (T - r)) :
    ∃ V : X, lap p vStar (V - slow p n (buildChart rp.fc n) vStar) ∧
      HasDerivWithinAt path V (Iic T) T ∧ avg V = -1 ∧
      ‖Q V‖ ≤ (6 / b + (3 / 2 : ℝ) * rp.L_S) * d_red rp b ρ +
        8 * Real.sqrt (3 * rp.L_S * d_red rp b ρ * C_h0 rp b) := by
  let g := buildChart rp.fc n
  set d := d_red rp b ρ
  have hd_pos : 0 < d := d_red_pos rp hb0 hρ
  obtain ⟨hdZ, _, _, _, _, _, _, _⟩ := d_red_bounds rp hb0 hb_max hρ
  have hT_pos : 0 < T := by linarith
  set C_h := Real.sqrt (3 * rp.L_S * d * C_h0 rp b)
  have hC_h_nn : 0 ≤ C_h := Real.sqrt_nonneg _
  have hslow_hold : ∀ r ∈ Icc (T / 2) T, ‖slow p n g (path r) - slow p n g (path T)‖ ≤ C_h * (T - r) ^ (1 / 8 : ℝ) := by
    intro r hr
    by_cases hrT : r = T
    · subst hrT; simp
    · have hd_r := hpath_dom r hr
      have hd_T := hpath_dom T ⟨by linarith, le_rfl⟩
      have hQrZ : ‖Q (path r)‖ < rp.Z_red := lt_of_le_of_lt hd_r.2.2.1 (by linarith [hdZ, hd_pos])
      have hQTZ : ‖Q (path T)‖ < rp.Z_red := lt_of_le_of_lt hd_T.2.2.1 (by linarith [hdZ, hd_pos])
      have hB : ‖slow p n g (path r) - slow p n g (path T)‖ ≤ C_h0 rp b * (T - r) ^ (1 / 4 : ℝ) := by
        have h1 := slow_holder_half rp n hd_r.1 hd_T.1 hd_r.2.2.2 hd_T.2.2.2 hQrZ hQTZ hd_r.2.1 hd_T.2.1
        have hpr_v := hholder r hr
        rw [hpT_eq] at h1 ⊢
        have hsq_eq : Real.sqrt (Real.sqrt (T - r)) = (T - r) ^ (1 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow (T - r), Real.sqrt_eq_rpow ((T - r) ^ (1 / 2 : ℝ)), ← Real.rpow_mul (sub_nonneg.mpr hr.2)]
          norm_num
        calc _ ≤ rp.C_slow_H * Real.sqrt (C_y0 rp b * Real.sqrt (T - r)) :=
              h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpr_v) (hC_slow_H_pos rp).le)
          _ = C_h0 rp b * (T - r) ^ (1 / 4 : ℝ) := by
              rw [Real.sqrt_mul (by unfold C_y0; positivity), hsq_eq]; unfold C_h0; ring
      have hA : ‖slow p n g (path r) - slow p n g (path T)‖ ≤ 3 * rp.L_S * d := by
        have hQ1 : ‖Q (slow p n g (path r))‖ ≤ rp.L_S * ‖Q (path r)‖ :=
          (norm_Q_slow_le rp n hd_r.2.2.2 hQrZ hd_r.2.1).1
        have hQ2 : ‖Q (slow p n g (path T))‖ ≤ rp.L_S * ‖Q (path T)‖ :=
          (norm_Q_slow_le rp n hd_T.2.2.2 hQTZ hd_T.2.1).1
        have heq_Q : slow p n g (path r) - slow p n g (path T) = Q (slow p n g (path r)) - Q (slow p n g (path T)) := by
          ext j; rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sub, Pi.sub_apply, Q_apply, Q_apply]
          by_cases hj : j = 0
          · subst hj; simp only [↓reduceIte, sub_self]
            have h1 : avg (slow p n g (path r)) = -1 := avg_G p n 0 (g.lower (path r)) (path r)
            have h2 : avg (slow p n g (path T)) = -1 := avg_G p n 0 (g.lower (path T)) (path T)
            change avg (slow p n g (path r)) - avg (slow p n g (path T)) = 0
            rw [h1, h2, sub_self]
          · simp [hj]
        rw [heq_Q]
        have hLS_nn : 0 ≤ rp.L_S := (hL_S_pos rp).le
        have hQ1' : ‖Q (slow p n g (path r))‖ ≤ rp.L_S * ((3 / 2 : ℝ) * d) :=
          hQ1.trans (mul_le_mul_of_nonneg_left hd_r.2.2.1 hLS_nn)
        have hQ2' : ‖Q (slow p n g (path T))‖ ≤ rp.L_S * ((3 / 2 : ℝ) * d) :=
          hQ2.trans (mul_le_mul_of_nonneg_left hd_T.2.2.1 hLS_nn)
        calc ‖Q (slow p n g (path r)) - Q (slow p n g (path T))‖
            ≤ ‖Q (slow p n g (path r))‖ + ‖Q (slow p n g (path T))‖ := norm_sub_le _ _
          _ ≤ rp.L_S * ((3 / 2 : ℝ) * d) + rp.L_S * ((3 / 2 : ℝ) * d) := add_le_add hQ1' hQ2'
          _ = 3 * rp.L_S * d := by ring
      have hgm := geom_mean_le (norm_nonneg _) hA hB
      have hpow_eq : Real.sqrt (3 * rp.L_S * d * (C_h0 rp b * (T - r) ^ (1 / 4 : ℝ))) =
          C_h * (T - r) ^ (1 / 8 : ℝ) := by
        have hnn : 0 ≤ 3 * rp.L_S * d * C_h0 rp b := by
          unfold C_h0 C_y0; have := hL_S_pos rp; have := hC_slow_H_pos rp; positivity
        rw [show 3 * rp.L_S * d * (C_h0 rp b * (T - r) ^ (1 / 4 : ℝ)) =
          (3 * rp.L_S * d * C_h0 rp b) * (T - r) ^ (1 / 4 : ℝ) by ring,
          Real.sqrt_mul hnn,
          show Real.sqrt (3 * rp.L_S * d * C_h0 rp b) = C_h from rfl,
          Real.sqrt_eq_rpow ((T - r) ^ (1 / 4 : ℝ)), ← Real.rpow_mul (sub_nonneg.mpr hr.2)]
        norm_num
      rwa [hpow_eq] at hgm
  let V : X := (1 : ℝ) • lapHeat p 1 (T - T / 2) (path (T / 2)) +
    (1 : ℝ) • (∫ r in (T / 2)..T, lapHeat p 1 (T - r) (slow p n g (path r) - slow p n g (path T))) +
    heat p (1 * (T - T / 2)) (slow p n g (path T))
  obtain ⟨hlap_ii, hlap_V, hderiv_V⟩ := mild_lap_and_deriv_of_holder (p := p) (n := n) (d := 1) (s := T / 2) (T := T)
    (α := 1 / 8) (C_h := C_h) one_pos (by linarith) (by norm_num) (by norm_num) hC_h_nn hm_half hslow_c hslow_hold
  have hlap_V' : lap p vStar (V - slow p n g vStar) := by
    intro j
    have hj := hlap_V j
    rw [hpT_eq, inv_one] at hj
    simpa [V, hpT_eq] using hj
  have havg_V : avg V = -1 := by
    have h0 := hlap_V' 0
    rw [mu_zero, neg_zero, zero_mul] at h0
    have hs0 : avg (slow p n g vStar) = -1 := avg_G p n 0 (g.lower vStar) vStar
    change V 0 - slow p n g vStar 0 = 0 at h0
    change slow p n g vStar 0 = -1 at hs0
    change V 0 = -1; linarith
  have hQV : ‖Q V‖ ≤ (6 / b + (3 / 2 : ℝ) * rp.L_S) * d + 8 * C_h := by
    have hQeq : Q V = lapHeat p 1 (T / 2) (Q (path (T / 2))) +
        Q (∫ r in (T / 2)..T, lapHeat p 1 (T - r) (slow p n g (path r) - slow p n g (path T))) +
        heat p (T / 2) (Q (slow p n g vStar)) := by
      dsimp only [V]
      rw [one_smul, one_smul, show T - T / 2 = T / 2 by ring, one_mul,
        ← QCLM_eq_Q, map_add, map_add, QCLM_eq_Q, QCLM_eq_Q, QCLM_eq_Q,
        Q_lapHeat_comm (by linarith), Q_heat_comm_nonneg p (by linarith), hpT_eq]
    rw [hQeq]
    have h1 : ‖lapHeat p 1 (T / 2) (Q (path (T / 2)))‖ ≤ (6 / b) * d := by
      have hm := (hpath_dom (T / 2) ⟨le_rfl, by linarith⟩).2.2.1
      have hinv : (1 * (T / 2))⁻¹ ≤ 4 / b := by
        rw [one_mul, inv_eq_one_div, div_le_div_iff₀ (by linarith) hb0]; linarith
      calc _ ≤ (1 * (T / 2))⁻¹ * ‖Q (path (T / 2))‖ := norm_lapHeat_apply_le (by linarith) _
        _ ≤ (4 / b) * ((3 / 2 : ℝ) * d) := mul_le_mul hinv hm (norm_nonneg _) (by positivity)
        _ = (6 / b) * d := by ring
    have h2 : ‖Q (∫ r in (T / 2)..T, lapHeat p 1 (T - r) (slow p n g (path r) - slow p n g (path T)))‖ ≤ 8 * C_h := by
      refine (norm_Q_le _).trans ((intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_)
      have hi_r : IntervalIntegrable (fun r => C_h * (T - r) ^ (-(7 / 8 : ℝ))) volume (T / 2) T := by
        have h := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := T - T / 2)
          (r := -(7 / 8 : ℝ)) (by norm_num)).comp_sub_left T
        rw [show T - 0 = T by ring, show T - (T - T / 2) = T / 2 by ring] at h
        exact h.symm.const_mul C_h
      have hmono : ∫ r in (T / 2)..T, ‖lapHeat p 1 (T - r) (slow p n g (path r) - slow p n g (path T))‖ ≤
          ∫ r in (T / 2)..T, C_h * (T - r) ^ (-(7 / 8 : ℝ)) := by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
        refine integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hlap_ii.norm)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hi_r) ?_
        rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
        have hae : ∀ᵐ r ∂volume, r ≠ T := MeasureTheory.ae_iff.mpr (by simp)
        filter_upwards [hae] with r hne hr
        have hlt : r < T := lt_of_le_of_ne hr.2 hne
        have hTr : 0 < T - r := sub_pos.mpr hlt
        calc _ ≤ (1 * (T - r))⁻¹ * ‖slow p n g (path r) - slow p n g (path T)‖ :=
              norm_lapHeat_apply_le (by linarith) _
          _ ≤ (T - r)⁻¹ * (C_h * (T - r) ^ (1 / 8 : ℝ)) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left (hslow_hold r ⟨hr.1.le, hr.2⟩) (inv_nonneg.mpr hTr.le)
          _ = C_h * (T - r) ^ (-(7 / 8 : ℝ)) := by
              rw [show (-(7 / 8 : ℝ)) = (1 / 8 : ℝ) - 1 by norm_num, Real.rpow_sub hTr, Real.rpow_one, div_eq_mul_inv]; ring
      have heval : ∫ r in (T / 2)..T, C_h * (T - r) ^ (-(7 / 8 : ℝ)) = 8 * C_h * (T / 2) ^ (1 / 8 : ℝ) := by
        rw [intervalIntegral.integral_const_mul]
        have hch := intervalIntegral.integral_comp_sub_left (fun u => u ^ (-(7 / 8 : ℝ))) T (a := T / 2) (b := T)
        rw [sub_self, show T - T / 2 = T / 2 by ring] at hch
        rw [hch, integral_rpow (Or.inl (by norm_num))]
        rw [show (-(7 / 8 : ℝ) + 1) = 1 / 8 by norm_num, Real.zero_rpow (by norm_num)]
        ring
      have hT_pow : (T / 2) ^ (1 / 8 : ℝ) ≤ 1 :=
        Real.rpow_le_one (by linarith) (by linarith [hb_max.le.trans rp.hb_max_one]) (by norm_num)
      calc _ ≤ ∫ r in (T / 2)..T, C_h * (T - r) ^ (-(7 / 8 : ℝ)) := hmono
        _ = 8 * C_h * (T / 2) ^ (1 / 8 : ℝ) := heval
        _ ≤ 8 * C_h * 1 := mul_le_mul_of_nonneg_left hT_pow (by positivity)
        _ = 8 * C_h := mul_one _
    have h3 : ‖heat p (T / 2) (Q (slow p n g vStar))‖ ≤ (3 / 2 : ℝ) * rp.L_S * d := by
      have hd_T := hpath_dom T ⟨by linarith, le_rfl⟩
      rw [hpT_eq] at hd_T
      have hQvZ : ‖Q vStar‖ < rp.Z_red := lt_of_le_of_lt hd_T.2.2.1 (by linarith [hdZ, hd_pos])
      have hQs := (norm_Q_slow_le rp n hd_T.2.2.2 hQvZ hd_T.2.1).1
      exact (norm_heat_le p (by linarith) _).trans
        (hQs.trans ((mul_le_mul_of_nonneg_left hd_T.2.2.1 (hL_S_pos rp).le).trans_eq (by ring)))
    calc _ ≤ ‖lapHeat p 1 (T / 2) (Q (path (T / 2)))‖ +
              ‖Q (∫ r in (T / 2)..T, lapHeat p 1 (T - r) (slow p n g (path r) - slow p n g (path T)))‖ +
              ‖heat p (T / 2) (Q (slow p n g vStar))‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (6 / b) * d + 8 * C_h + (3 / 2 : ℝ) * rp.L_S * d := by linarith only [h1, h2, h3]
      _ = (6 / b + (3 / 2 : ℝ) * rp.L_S) * d + 8 * C_h := by ring
  exact ⟨V, hlap_V', hderiv_V, havg_V, hQV⟩

private lemma contact_trans_nu_kappa {p : Model} (rp : ReducedParams p) {B : Box} (n : ℕ) (r : Contact)
    (hb : B.b ∈ Ioo 0 rp.b_max) (hρ : 0 < B.ρ) (hρA : max B.ρ (2 * Real.sqrt B.b) < rp.fc.A_c)
    (hon_v : onLower p n (buildChart rp.fc n) r.v) (hht_zero : (buildChart rp.fc n).height r.v = 0)
    (hnorm_v : ‖r.v‖ < rp.V_red) (hQv_Z : ‖Q r.v‖ < rp.Z_red) (havg_V : avg r.V = -1)
    (hQV : ‖Q r.V‖ ≤ (6 / B.b + (3 / 2 : ℝ) * rp.L_S) * d_red rp B.b B.ρ +
      8 * Real.sqrt (3 * rp.L_S * d_red rp B.b B.ρ * C_h0 rp B.b)) :
    fderiv ℝ (buildChart rp.fc n).height r.v r.V ≤ -(3 / 4 : ℝ) ∧
    ν p n (buildChart rp.fc n) r ∈ Icc (1 / 4 : ℝ) (7 / 4) ∧
    κ p n (buildChart rp.fc n) r ∈ Icc (5 / 24 : ℝ) (33 / 8) := by
  let g := buildChart rp.fc n
  obtain ⟨_, _, _, _, _, _, _, hdK⟩ := d_red_bounds rp hb.1 hb.2 hρ
  have hK_qv : (2 * rp.fc.fb.C_z + rp.C_Av) * ‖Q r.V‖ < 1 / 4 :=
    (mul_le_mul_of_nonneg_left hQV (by have := rp.fc.fb.hC_z_pos; have := hC_Av_pos rp; positivity)).trans_lt hdK
  have hCz_qv : 2 * rp.fc.fb.C_z * ‖Q r.V‖ < 1 / 4 := by
    have hnn : 0 ≤ rp.C_Av * ‖Q r.V‖ := mul_nonneg (hC_Av_pos rp).le (norm_nonneg _)
    linarith only [hK_qv, hnn]
  have hAv_qv : rp.C_Av * ‖Q r.V‖ < 1 / 4 := by
    have hnn : 0 ≤ 2 * rp.fc.fb.C_z * ‖Q r.V‖ := mul_nonneg (by have := rp.fc.fb.hC_z_pos; positivity) (norm_nonneg _)
    linarith only [hK_qv, hnn]
  have hdecomp : r.V = flat (-1) + Q r.V := by rw [← havg_V]; simp [Q]
  have htrans : fderiv ℝ g.height r.v r.V ≤ -(3 / 4 : ℝ) := by
    let mfn : X → ℝ := fun z => g.hgt (g.fold z) z
    have hQvZ_c : ‖Q r.v‖ < rp.fc.Z_c := lt_of_lt_of_le hQv_Z rp.hZ_red_le_Zc
    have hmin_cd : ContDiffAt ℝ 4 mfn (Q r.v) := hgt_min_contDiffAt rp.fc n hQvZ_c
    have hmin_hd : HasFDerivAt mfn (fderiv ℝ mfn (QCLM r.v)) (QCLM r.v) := by
      rw [QCLM_eq_Q]; exact (hmin_cd.differentiableAt (by norm_num)).hasFDerivAt
    have hh_hd : HasFDerivAt g.height (avgCLM - (fderiv ℝ mfn (Q r.v)).comp QCLM) r.v := by
      have heq_h : g.height = fun x => avgCLM x - mfn (QCLM x) := funext fun x => by
        change avg x - g.hgt (g.fold (Q x)) (Q x) = avgCLM x - mfn (QCLM x); rw [QCLM_eq_Q]; rfl
      rw [heq_h]
      have hmin_hd' : HasFDerivAt mfn (fderiv ℝ mfn (Q r.v)) (QCLM r.v) := by
        simpa only [QCLM_eq_Q] using hmin_hd
      exact avgCLM.hasFDerivAt.sub (hmin_hd'.comp r.v QCLM.hasFDerivAt)
    have hDh_eq : fderiv ℝ g.height r.v = avgCLM - (fderiv ℝ mfn (Q r.v)).comp QCLM := hh_hd.fderiv
    have hDh_flat : fderiv ℝ g.height r.v (flat (-1)) = -1 := by
      rw [hDh_eq, sub_apply, ContinuousLinearMap.comp_apply, QCLM_eq_Q]
      have hQfl : Q (flat (-1)) = 0 := by ext j; simp only [Q_apply, flat_apply]; by_cases hj : j = 0 <;> simp [hj]
      rw [hQfl, map_zero, sub_zero]; exact avg_flat (-1)
    have hmin_lip : ∀ᶠ z in 𝓝 (Q r.v), ‖mfn z - mfn (Q r.v)‖ ≤ 2 * rp.fc.fb.C_z * ‖z - Q r.v‖ := by
      filter_upwards [(continuous_norm.continuousAt (x := Q r.v)).eventually (gt_mem_nhds hQvZ_c)] with z hz
      rw [Real.norm_eq_abs]
      exact hgt_min_lipschitz rp.fc n hz hQvZ_c
    have hm_op : ‖fderiv ℝ mfn (Q r.v)‖ ≤ 2 * rp.fc.fb.C_z :=
      norm_fderiv_le_of_local_lip (by have := rp.fc.fb.hC_z_pos; positivity) (hmin_cd.differentiableAt (by norm_num)) hmin_lip
    have hDh_Q : |fderiv ℝ g.height r.v (Q r.V)| ≤ 2 * rp.fc.fb.C_z * ‖Q r.V‖ := by
      rw [hDh_eq, sub_apply, ContinuousLinearMap.comp_apply, QCLM_eq_Q]
      have ha0 : avgCLM (Q r.V) = 0 := avg_Q r.V
      rw [ha0, zero_sub, abs_neg, Q_idem]
      exact ((fderiv ℝ mfn (Q r.v)).le_opNorm (Q r.V)).trans (mul_le_mul_of_nonneg_right hm_op (norm_nonneg _))
    rw [hdecomp, map_add, hDh_flat]
    linarith only [(abs_le.mp hDh_Q).2, hCz_qv]
  have hnu : ν p n g r ∈ Icc (1 / 4 : ℝ) (7 / 4) := by
    have hAv1 := Av_intrinsic rp.fc n r hon_v.1 hht_zero
    have hcrit_A : |critical g r| < rp.A_red := by
      have h1 := chart_fold_norm_le rp.fc n (lt_of_lt_of_le hQv_Z rp.hZ_red_le_Zc)
      rw [← rp.hC_f_eq] at h1
      have h2 := mul_le_mul_of_nonneg_left hQv_Z.le (hC_f_pos rp).le
      change |(buildChart rp.fc n).fold (Q r.v)| < rp.A_red
      linarith only [h1, h2, rp.hZ_red_fold, rp.hA_red_pos]
    have hAv_op := norm_Av_le rp n hcrit_A hnorm_v hQv_Z
    have hAv_Q : |Av p n g r (Q r.V)| ≤ rp.C_Av * ‖Q r.V‖ :=
      ((Av p n g r).le_opNorm (Q r.V)).trans (mul_le_mul_of_nonneg_right hAv_op (norm_nonneg _))
    have hν_eq : ν p n g r = -Av p n g r (flat 1) + Av p n g r (Q r.V) := by
      change Av p n g r r.V = _
      conv_lhs => rw [hdecomp]
      rw [map_add, show flat (-1) = (-1 : ℝ) • flat 1 by ext j; simp [flat_apply]; by_cases hj : j = 0 <;> simp [hj],
        map_smul, smul_eq_mul]; ring
    rw [hν_eq]; constructor
    · linarith only [hAv1.2, (abs_le.mp hAv_Q).1, hAv_qv]
    · linarith only [hAv1.1, (abs_le.mp hAv_Q).2, hAv_qv]
  have hkappa : κ p n g r ∈ Icc (5 / 24 : ℝ) (33 / 8) :=
    kappa_intrinsic rp.fc n r hρA (by linarith [hb.2, rp.hb_max_Vc, rp.fc.hV_pos]) hon_v.1 hht_zero
  exact ⟨htrans, hnu, hkappa⟩

private lemma exists_contact_spec {p : Model} (rp : ReducedParams p) {B : Box} (n : ℕ)
    (hb : B.b ∈ Ioo 0 rp.b_max) (hρ : 0 < B.ρ) (hρA : max B.ρ (2 * Real.sqrt B.b) < rp.fc.A_c)
    {w : X} (havg : avg w = B.b) (hw : ‖w - flat B.b‖ < d_red rp B.b B.ρ) :
    ∃ r : Contact, ContactSpec rp B n w r := by
  let g := buildChart rp.fc n
  set b := B.b
  set ρ := B.ρ
  set d := d_red rp b ρ
  set w₀ := proj n w
  have hb0 : 0 < b := hb.1
  have hb_max : b < rp.b_max := hb.2
  have hd_pos : 0 < d := d_red_pos rp hb0 hρ
  obtain ⟨hdZ, hdV, hdCz, hdLS, hdb, hd1, hdCf, hdK⟩ := d_red_bounds rp hb0 hb_max hρ
  have hproj0 : proj n w₀ = w₀ := proj_idem n w
  have havg0 : avg w₀ = b := by
    change (proj n w) 0 = b; rw [proj_apply, ite_eq_left (by omega)]; exact havg
  have hQ0 : ‖Q w₀‖ < d := by
    have hQw : Q w = w - flat b := by
      ext j; rw [Q_apply, lp.coeFn_sub, Pi.sub_apply, flat_apply]
      by_cases hj : j = 0
      · subst hj; simp; change (0 : ℝ) = avg w - b; linarith
      · simp [hj]
    rw [show w₀ = proj n w from rfl, Q_proj_comm]
    exact (norm_proj_le n _).trans_lt (by rwa [hQw])
  have hnorm0 : ‖w₀‖ < rp.V_red := by
    calc ‖w₀‖ = ‖flat (avg w₀) + Q w₀‖ := by simp [Q]
      _ ≤ |avg w₀| + ‖Q w₀‖ := (norm_add_le _ _).trans_eq (by rw [norm_flat])
      _ ≤ b + d := by rw [havg0, abs_of_pos hb0]; linarith
      _ < rp.V_red := by linarith
  have hht0 : 0 < g.height w₀ := by
    have hmin := hgt_min_abs_le rp n (lt_of_lt_of_le hQ0 (by linarith))
    change 0 < avg w₀ - g.hgt (g.fold (Q w₀)) (Q w₀)
    have h1 := mul_le_mul_of_nonneg_left hQ0.le (by have := rp.fc.fb.hC_z_pos; positivity : 0 ≤ 2 * rp.fc.fb.C_z)
    rw [havg0]; linarith [(abs_le.mp hmin).2]
  have ⟨hon0, hal0⟩ := onLower_of_height_nonneg rp n hproj0 hnorm0 (lt_of_lt_of_le hQ0 (by linarith)) hht0.le
  let Ω : Set ℝ := {S : ℝ | ∃ y, Good rp n b ρ w₀ S y}
  have hΩ_ne : Ω.Nonempty := by
    have hm0 : mild p n 1 0 (Icc 0 0) w₀ (fun _ => slow p n g w₀) (fun _ => w₀) :=
      ⟨rfl, continuousOn_const, fun t ht => by
        have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0
        exact ⟨hproj0, IntervalIntegrable.refl, by simp [heat_zero]⟩⟩
    obtain ⟨δ, hδ, y', hg'⟩ := good_extend rp n hb0 hb_max hρ hproj0 havg0 hQ0 le_rfl (by linarith) hm0
      (fun _ _ => ⟨hon0, hal0, hht0, by linarith⟩)
    exact ⟨0 + δ, y', hg'⟩
  have hΩ_bd : ∀ S ∈ Ω, S < (5 / 4 : ℝ) * b := fun S ⟨y, hy⟩ => by
    have havg_S : avg (y S) = b - S := by
      have h := avg_mild (by norm_num : (0 : ℝ) ≤ 1) hy.1.le (show S ∈ Icc 0 S from ⟨hy.1.le, le_rfl⟩) hy.2.1
      rw [havg0] at h
      have hi : ∫ r in (0 : ℝ)..S, avg (slow p n g (y r)) = -S := by
        have heq : ∫ r in (0 : ℝ)..S, avg (slow p n g (y r)) = ∫ _r in (0 : ℝ)..S, (-1 : ℝ) :=
          intervalIntegral.integral_congr fun r _ => avg_G p n 0 (g.lower (y r)) (y r)
        rw [heq, intervalIntegral.integral_const, smul_eq_mul]; ring
      linarith
    have hQS := (hy.2.2 S ⟨hy.1.le, le_rfl⟩).2.2.2.1
    have hmin := hgt_min_abs_le rp n (lt_of_le_of_lt hQS (by linarith))
    have hht := (hy.2.2 S ⟨hy.1.le, le_rfl⟩).2.2.1
    change 0 < avg (y S) - g.hgt (g.fold (Q (y S))) (Q (y S)) at hht
    have h1 := mul_le_mul_of_nonneg_left hQS (by have := rp.fc.fb.hC_z_pos; positivity : 0 ≤ 2 * rp.fc.fb.C_z)
    linarith [(abs_le.mp hmin).1]
  have hΩ_bdd : BddAbove Ω := ⟨(5 / 4 : ℝ) * b, fun S hS => (hΩ_bd S hS).le⟩
  set T := sSup Ω
  have hT_pos : 0 < T := by obtain ⟨S, y, hy⟩ := hΩ_ne; exact lt_of_lt_of_le hy.1 (le_csSup hΩ_bdd ⟨y, hy⟩)
  have hT_le : T ≤ (5 / 4 : ℝ) * b := csSup_le hΩ_ne fun S hS => (hΩ_bd S hS).le
  have hpick : ∀ t : ℝ, t < T → ∃ S ∈ Ω, t < S := fun t ht => exists_lt_of_lt_csSup hΩ_ne ht
  let y_open : ℝ → X := fun t => if h : t < T then (Classical.choose (hpick t h).choose_spec.1) t else w₀
  have hagree : ∀ {S : ℝ} {y : ℝ → X}, Good rp n b ρ w₀ S y → ∀ t ∈ Icc 0 S, t < T → y_open t = y t :=
    fun {S y} hy t ht htT => by
      have hch := Classical.choose_spec (hpick t htT).choose_spec.1
      simp only [y_open, dite_eq_left htT]
      rcases le_total (hpick t htT).choose S with hle | hle
      · exact good_unique rp n hb0 hb_max hρ hch hy hle t ⟨ht.1, (hpick t htT).choose_spec.2.le⟩
      · exact (good_unique rp n hb0 hb_max hρ hy hch hle t ht).symm
  have hopen_dom : ∀ t ∈ Ico 0 T, onLower p n g (y_open t) ∧ |g.low (y_open t)| < rp.A_red ∧
      0 < g.height (y_open t) ∧ ‖Q (y_open t)‖ ≤ (3 / 2 : ℝ) * d ∧ ‖y_open t‖ < rp.V_red ∧
      ‖slow p n g (y_open t)‖ ≤ 2 := fun t ht => by
    obtain ⟨S, hSΩ, htS⟩ := hpick t ht.2
    obtain ⟨y, hy⟩ := hSΩ
    have heq := hagree hy t ⟨ht.1, htS.le⟩ ht.2
    rw [heq]
    have hd := hy.2.2 t ⟨ht.1, htS.le⟩
    have hs := (norm_Q_slow_le rp n hd.2.2.2.2 (lt_of_le_of_lt hd.2.2.2.1 (by linarith)) hd.2.1).2
    have hmul := mul_le_mul_of_nonneg_left hd.2.2.2.1 (hL_S_pos rp).le
    exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2, by linarith⟩
  have hopen_mild : mild p n 1 0 (Ico 0 T) w₀ (fun t => slow p n g (y_open t)) y_open := by
    refine ⟨?_, ?_, fun t ht => ?_⟩
    · obtain ⟨S, hSΩ, h0S⟩ := hpick 0 hT_pos
      obtain ⟨y, hy⟩ := hSΩ
      rw [hagree hy 0 ⟨le_rfl, h0S.le⟩ hT_pos, hy.2.1.1]
    · intro t ht
      obtain ⟨S, hSΩ, htS⟩ := hpick t ht.2
      obtain ⟨y, hy⟩ := hSΩ
      have hmem_I : Icc 0 S ∈ 𝓝[Ico 0 T] t := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htS), self_mem_nhdsWithin] with r hr1 hr2
        exact ⟨hr2.1, hr1.le⟩
      have hev : y_open =ᶠ[𝓝[Ico 0 T] t] y := by
        filter_upwards [hmem_I, self_mem_nhdsWithin] with r hr1 hr2
        exact hagree hy r hr1 hr2.2
      have hc := (hy.2.1.2.1 t ⟨ht.1, htS.le⟩).mono_of_mem_nhdsWithin hmem_I
      exact hc.congr_of_eventuallyEq hev (hagree hy t ⟨ht.1, htS.le⟩ ht.2)
    · obtain ⟨S, hSΩ, htS⟩ := hpick t ht.2
      obtain ⟨y, hy⟩ := hSΩ
      obtain ⟨hpr, hi, heq⟩ := hy.2.1.2.2 t ⟨ht.1, htS.le⟩
      have hyt := hagree hy t ⟨ht.1, htS.le⟩ ht.2
      have hpt : ∀ r ∈ Icc 0 t, y r = y_open r := fun r hr => (hagree hy r ⟨hr.1, hr.2.trans htS.le⟩ (lt_of_le_of_lt hr.2 ht.2)).symm
      obtain ⟨hi', hIeq⟩ := duhamel_congr ht.1 (fun r hr => congrArg (slow p n g) (hpt r ⟨hr.1.le, hr.2⟩)) hi
      exact ⟨by rw [hyt]; exact hpr, hi', by rw [hyt, heq, hIeq]⟩
  have hopen_hold := mild_holder_half_explicit (p := p) (n := n) (d := 1) (s := 0) (s₁ := T / 2) (T := T) (M := 2)
    one_pos (by linarith) (by linarith) (by norm_num) hopen_mild
    (slow_continuousOn_of_good rp n hopen_mild.2.1 fun t ht =>
      let h := hopen_dom t ht; ⟨h.1, h.2.1, h.2.2.2.2.1, lt_of_le_of_lt h.2.2.2.1 (by linarith)⟩)
    (fun t ht => (hopen_dom t ht).2.2.2.2.2)
  set Cy := (Real.sqrt (T / 2 - 0))⁻¹ * ‖w₀‖ + 3 * 2 * Real.sqrt (T - 0) + 1
  have hCy_pos : 0 < Cy := by dsimp only [Cy]; positivity
  have hcauchy : Cauchy (Filter.map y_open (𝓝[<] T)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    let δ := min (T / 2) ((ε / Cy) ^ 2)
    have hδ : 0 < δ := lt_min (by linarith) (by positivity)
    refine ⟨y_open '' Ioo (T - δ) T, image_mem_map (Ioo_mem_nhdsLT (by linarith)), ?_⟩
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    have hm1 : t₁ ∈ Ico (T / 2) T := ⟨by linarith [ht₁.1, min_le_left (T / 2) ((ε / Cy) ^ 2)], ht₁.2⟩
    have hm2 : t₂ ∈ Ico (T / 2) T := ⟨by linarith [ht₂.1, min_le_left (T / 2) ((ε / Cy) ^ 2)], ht₂.2⟩
    have hstep : ∀ {a c : ℝ}, a ∈ Ico (T / 2) T → c ∈ Ico (T / 2) T → a ≤ c → c - a < δ →
        dist (y_open c) (y_open a) < ε := fun {a c} ha hc hac hca => by
      rw [dist_eq_norm]
      have h1 := hopen_hold a ha c hc hac
      have hrt : Real.sqrt (c - a) < ε / Cy :=
        (Real.sqrt_lt_sqrt (sub_nonneg.mpr hac) (lt_of_lt_of_le hca (min_le_right _ _))).trans_eq
          (Real.sqrt_sq (by positivity))
      exact h1.trans_lt (by calc Cy * Real.sqrt (c - a) < Cy * (ε / Cy) := mul_lt_mul_of_pos_left hrt hCy_pos
        _ = ε := mul_div_cancel₀ ε hCy_pos.ne')
    rcases le_total t₁ t₂ with hle | hle
    · rw [dist_comm]; exact hstep hm1 hm2 hle (by linarith [ht₁.1, ht₂.2])
    · exact hstep hm2 hm1 hle (by linarith [ht₂.1, ht₁.2])
  obtain ⟨vStar, hvStar⟩ := cauchy_map_iff_exists_tendsto.mp hcauchy
  let path : ℝ → X := fun t => if t < T then y_open t else vStar
  have hpath_cont : ContinuousOn path (Icc 0 T) := fun t ht => by
    by_cases htT : t < T
    · have hmem : Ico 0 T ∈ 𝓝[Icc 0 T] t := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htT), self_mem_nhdsWithin] with r hr1 hr2
        exact ⟨hr2.1, hr1⟩
      exact ((hopen_mild.2.1 t ⟨ht.1, htT⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
        (by filter_upwards [hmem] with r hr; simp [path, hr.2]) (by simp [path, htT])
    · have heqT : t = T := le_antisymm ht.2 (le_of_not_gt htT); subst heqT
      rw [ContinuousWithinAt, show path T = vStar by simp [path]]
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hbd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hvStar ε hε
      refine ⟨δ, hδ, fun r hr hdr => ?_⟩
      by_cases hrT : r < T
      · simp only [path, ite_eq_left hrT]; exact hbd hrT hdr
      · have : r = T := le_antisymm hr.2 (le_of_not_gt hrT); subst this; simp [path, hε]
  have hproj_v : proj n vStar = vStar := by
    have ht1 : Tendsto (fun t => proj n (y_open t)) (𝓝[<] T) (𝓝 (proj n vStar)) := by
      simpa only [Function.comp_def, projCLM_eq_proj] using (projCLM n).continuous.continuousAt.tendsto.comp hvStar
    have ht2 : Tendsto y_open (𝓝[<] T) (𝓝 vStar) := hvStar
    have hev : (fun t => proj n (y_open t)) =ᶠ[𝓝[<] T] y_open := by
      filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht
      exact (hopen_mild.2.2 t ⟨ht.1.le, ht.2⟩).1
    exact tendsto_nhds_unique (ht1.congr' hev) ht2
  have havg_v : avg vStar = b - T := by
    have ht1 : Tendsto (fun t => avgCLM (y_open t)) (𝓝[<] T) (𝓝 (avg vStar)) :=
      avgCLM.continuous.continuousAt.tendsto.comp hvStar
    have hev : (fun t => avgCLM (y_open t)) =ᶠ[𝓝[<] T] fun t => b - t := by
      filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht
      have h := avg_mild (by norm_num : (0 : ℝ) ≤ 1) ht.1.le (show t ∈ Ico 0 T from ⟨ht.1.le, ht.2⟩) hopen_mild
      rw [havg0] at h
      have hi : ∫ r in (0 : ℝ)..t, avg (slow p n g (y_open r)) = -t := by
        have heq : ∫ r in (0 : ℝ)..t, avg (slow p n g (y_open r)) = ∫ _r in (0 : ℝ)..t, (-1 : ℝ) :=
          intervalIntegral.integral_congr fun r _ => avg_G p n 0 (g.lower (y_open r)) (y_open r)
        rw [heq, intervalIntegral.integral_const, smul_eq_mul]; ring
      change avg (y_open t) = b - t; linarith
    have ht2 : Tendsto (fun t : ℝ => b - t) (𝓝[<] T) (𝓝 (b - T)) :=
      (continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (ht1.congr' hev) ht2
  have hQ_v : ‖Q vStar‖ ≤ (3 / 2 : ℝ) * d := by
    have ht1 : Tendsto (fun t => ‖Q (y_open t)‖) (𝓝[<] T) (𝓝 ‖Q vStar‖) := by
      simpa only [Function.comp_def, QCLM_eq_Q] using
        (continuous_norm.continuousAt.tendsto.comp (QCLM.continuous.continuousAt.tendsto.comp hvStar))
    exact le_of_tendsto ht1 (Filter.eventually_of_mem (Ioo_mem_nhdsLT hT_pos) fun t ht =>
      (hopen_dom t ⟨ht.1.le, ht.2⟩).2.2.2.1)
  have hnorm_v : ‖vStar‖ < rp.V_red := by
    have habs_T : |b - T| ≤ b := abs_le.mpr ⟨by linarith [hT_pos, hT_le], by linarith [hT_pos]⟩
    calc ‖vStar‖ = ‖flat (avg vStar) + Q vStar‖ := by simp [Q]
      _ ≤ |avg vStar| + ‖Q vStar‖ := (norm_add_le _ _).trans_eq (by rw [norm_flat])
      _ ≤ b + 2 * d := by rw [havg_v]; linarith [habs_T, hQ_v]
      _ < rp.V_red := hdV
  have hQv_Z : ‖Q vStar‖ < rp.Z_red := lt_of_le_of_lt hQ_v (by linarith)
  have hht_nn : 0 ≤ g.height vStar := by
    have hpath_Q : ∀ t ∈ Icc 0 T, ‖Q (path t)‖ < rp.Z_red := fun t ht => by
      by_cases htT : t < T
      · simp only [path, ite_eq_left htT]; exact lt_of_le_of_lt (hopen_dom t ⟨ht.1, htT⟩).2.2.2.1 (by linarith)
      · have : t = T := le_antisymm ht.2 (le_of_not_gt htT); subst this; simpa [path] using hQv_Z
    have hc := height_continuousOn_of_mild rp n hpath_cont hpath_Q T ⟨hT_pos.le, le_rfl⟩
    have hsub_nhd : Tendsto id (𝓝[<] T) (𝓝[Icc 0 T] T) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_id.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht; exact ⟨ht.1.le, ht.2.le⟩)
    have ht1 : Tendsto (fun t => g.height (y_open t)) (𝓝[<] T) (𝓝 (g.height vStar)) := by
      have hc' : Tendsto (fun t => g.height (path t)) (𝓝[<] T) (𝓝 (g.height vStar)) := by
        simpa [path] using hc.tendsto.comp hsub_nhd
      exact hc'.congr' (by filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht; simp [path, ht.2])
    exact ge_of_tendsto ht1 (Filter.eventually_of_mem (Ioo_mem_nhdsLT hT_pos) fun t ht => (hopen_dom t ⟨ht.1.le, ht.2⟩).2.2.1.le)
  have ⟨hon_v, hal_v⟩ := onLower_of_height_nonneg rp n hproj_v hnorm_v hQv_Z hht_nn
  have hpath_dom : ∀ t ∈ Icc 0 T, onLower p n g (path t) ∧ |g.low (path t)| < rp.A_red ∧
      ‖Q (path t)‖ ≤ (3 / 2 : ℝ) * d ∧ ‖path t‖ < rp.V_red := fun t ht => by
    by_cases htT : t < T
    · simp only [path, ite_eq_left htT]
      have h := hopen_dom t ⟨ht.1, htT⟩; exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
    · have : t = T := le_antisymm ht.2 (le_of_not_gt htT); subst this
      simp only [path, lt_irrefl, ↓reduceIte]; exact ⟨hon_v, hal_v, hQ_v, hnorm_v⟩
  have hslow_c : ContinuousOn (fun t => slow p n g (path t)) (Icc 0 T) :=
    slow_continuousOn_of_good rp n hpath_cont fun t ht =>
      let h := hpath_dom t ht; ⟨h.1, h.2.1, h.2.2.2, lt_of_le_of_lt h.2.2.1 (by linarith)⟩
  have hpath_mild : mild p n 1 0 (Icc 0 T) w₀ (fun t => slow p n g (path t)) path := by
    refine ⟨by simp [path, hT_pos, hopen_mild.1], hpath_cont, fun t ht => ?_⟩
    by_cases htT : t < T
    · obtain ⟨hpr, hi, heq⟩ := hopen_mild.2.2 t ⟨ht.1, htT⟩
      have hpt : ∀ r ∈ Ioc 0 t, slow p n g (y_open r) = slow p n g (path r) :=
        fun r hr => congrArg (slow p n g) (by simp [path, lt_of_le_of_lt hr.2 htT])
      obtain ⟨hi', hIeq⟩ := duhamel_congr ht.1 hpt hi
      exact ⟨by simp [path, htT, hpr], hi', by simp only [path, ite_eq_left htT]; rw [heq, hIeq]⟩
    · have heqT : t = T := le_antisymm ht.2 (le_of_not_gt htT); subst heqT
      have hdu_c := continuousOn_duhamel p (d := 1) (s := 0) (T := T) zero_le_one hT_pos.le hslow_c
      have hht_c : ContinuousOn (fun s => heat p (1 * (s - 0)) w₀) (Icc 0 T) :=
        continuousOn_heat_apply_pair p (s := fun s => 1 * (s - 0)) (u := fun _ => w₀) (A := Icc 0 T)
          (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
          (fun s hs => by linarith [hs.1]) continuousOn_const
      have hsub_nhd : Tendsto id (𝓝[<] T) (𝓝[Icc 0 T] T) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_id.mono_left nhdsWithin_le_nhds)
          (by filter_upwards [Ioo_mem_nhdsLT hT_pos] with s hs; exact ⟨hs.1.le, hs.2.le⟩)
      have hL : Tendsto path (𝓝[<] T) (𝓝 vStar) :=
        hvStar.congr' (by filter_upwards [Ioo_mem_nhdsLT hT_pos] with s hs; simp [path, hs.2])
      have hR : Tendsto (fun s => heat p (1 * (s - 0)) w₀ + ∫ r in (0 : ℝ)..s, heat p (1 * (s - r)) (slow p n g (path r)))
          (𝓝[<] T) (𝓝 (heat p (1 * (T - 0)) w₀ + ∫ r in (0 : ℝ)..T, heat p (1 * (T - r)) (slow p n g (path r)))) :=
        ((hht_c T ⟨hT_pos.le, le_rfl⟩).tendsto.comp hsub_nhd).add
          ((hdu_c T ⟨hT_pos.le, le_rfl⟩).tendsto.comp hsub_nhd)
      have hev : path =ᶠ[𝓝[<] T] fun s => heat p (1 * (s - 0)) w₀ + ∫ r in (0 : ℝ)..s, heat p (1 * (s - r)) (slow p n g (path r)) := by
        filter_upwards [Ioo_mem_nhdsLT hT_pos] with s hs
        obtain ⟨_, hi, heq⟩ := hopen_mild.2.2 s ⟨hs.1.le, hs.2⟩
        obtain ⟨_, hIeq⟩ := duhamel_congr (f₁ := fun r => slow p n g (y_open r)) (f₂ := fun r => slow p n g (path r))
          hs.1.le (fun r hr => congrArg (slow p n g) (by show y_open r = path r; dsimp only [path]; rw [ite_eq_left (lt_of_le_of_lt hr.2 hs.2)])) hi
        have hps : path s = y_open s := by dsimp only [path]; rw [ite_eq_left hs.2]
        rw [hps, heq, hIeq]
      have hiT : IntervalIntegrable (fun r => heat p (1 * (T - r)) (slow p n g (path r))) volume 0 T :=
        (continuousOn_heat_apply_pair p (s := fun r => 1 * (T - r)) (u := fun r => slow p n g (path r)) (A := Icc 0 T)
          (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
          (fun r hr => by linarith [hr.2]) hslow_c).intervalIntegrable_of_Icc hT_pos.le
      exact ⟨by simp [path, hproj_v], hiT, by simpa [path] using tendsto_nhds_unique (hL.congr' hev) hR⟩
  have hht_zero : g.height vStar = 0 := by
    by_contra hne
    have hpos : 0 < g.height vStar := lt_of_le_of_ne hht_nn (Ne.symm hne)
    have hdom_all : ∀ t ∈ Icc 0 T, onLower p n g (path t) ∧ |g.low (path t)| < rp.A_red ∧
        0 < g.height (path t) ∧ ‖Q (path t)‖ ≤ (3 / 2 : ℝ) * d := fun t ht => by
      by_cases htT : t < T
      · simp only [path, ite_eq_left htT]; have h := hopen_dom t ⟨ht.1, htT⟩; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      · have : t = T := le_antisymm ht.2 (le_of_not_gt htT); subst this
        simp only [path, lt_irrefl, ↓reduceIte]; exact ⟨hon_v, hal_v, hpos, hQ_v⟩
    obtain ⟨δ, hδ_pos, y', hgy'⟩ := good_extend rp n hb0 hb_max hρ hproj0 havg0 hQ0 hT_pos.le hT_le hpath_mild hdom_all
    have hle := le_csSup hΩ_bdd ⟨y', hgy'⟩
    linarith
  have hT_bounds : (3 / 4 : ℝ) * b < T ∧ T < (5 / 4 : ℝ) * b := by
    have hmin := hgt_min_abs_le rp n hQv_Z
    have h1 := mul_le_mul_of_nonneg_left hQ_v (by have := rp.fc.fb.hC_z_pos; positivity : 0 ≤ 2 * rp.fc.fb.C_z)
    change avg vStar - g.hgt (g.fold (Q vStar)) (Q vStar) = 0 at hht_zero
    rw [havg_v] at hht_zero
    constructor <;> linarith [(abs_le.mp hmin).1, (abs_le.mp hmin).2]
  have hlow_c : ContinuousOn (fun t => g.low (path t)) (Icc 0 T) := fun t ht => by
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    let C := Real.sqrt ((12 / 5 : ℝ) * (1 + 2 * rp.fc.fb.C_z))
    have hC : 0 < C := by have := rp.fc.fb.hC_z_pos; positivity
    obtain ⟨δ, hδ, hbd⟩ := Metric.continuousWithinAt_iff.mp (hpath_cont t ht) ((ε / C) ^ 2) (by positivity)
    refine ⟨δ, hδ, fun s hs hds => ?_⟩
    rw [Real.dist_eq]
    have h1 := low_holder_half rp.fc n (hpath_dom s hs).1 (hpath_dom t ht).1
    have h2 := hbd hs hds; rw [dist_eq_norm] at h2
    have hrt : Real.sqrt ‖path s - path t‖ < ε / C :=
      (Real.sqrt_lt_sqrt (norm_nonneg _) h2).trans_eq (Real.sqrt_sq (by positivity))
    calc _ ≤ C * Real.sqrt ‖path s - path t‖ := h1
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hrt hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  -- Endpoint velocity `V` via `mild_lap_and_deriv_of_holder` with `α = 1 / 8`:
  have hCy_le : Cy ≤ C_y0 rp b := by
    have hnw : ‖w₀‖ ≤ b + 1 := by
      calc ‖w₀‖ = ‖flat (avg w₀) + Q w₀‖ := by simp [Q]
        _ ≤ |avg w₀| + ‖Q w₀‖ := (norm_add_le _ _).trans_eq (by rw [norm_flat])
        _ ≤ b + 1 := by rw [havg0, abs_of_pos hb0]; linarith
    have h1 : (Real.sqrt (T / 2 - 0))⁻¹ * ‖w₀‖ ≤ (Real.sqrt (b / 4))⁻¹ * (b + 1) := by
      rw [sub_zero]
      exact mul_le_mul (inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt (by linarith [hT_bounds.1])))
        hnw (norm_nonneg _) (by positivity)
    have h2 : 3 * 2 * Real.sqrt (T - 0) ≤ 6 * Real.sqrt (2 * b) := by
      rw [sub_zero]; linarith [Real.sqrt_le_sqrt (by linarith [hT_bounds.2] : T ≤ 2 * b)]
    unfold C_y0; linarith
  have hholder : ∀ r ∈ Icc (T / 2) T, ‖path r - vStar‖ ≤ C_y0 rp b * Real.sqrt (T - r) := by
    intro r hr
    by_cases hrT : r = T
    · subst hrT; rw [show path T = vStar by dsimp only [path]; simp]; simp
    · have hlt : r < T := lt_of_le_of_ne hr.2 hrT
      have ht1 : Tendsto (fun t => ‖y_open t - path r‖) (𝓝[<] T) (𝓝 ‖path r - vStar‖) := by
        rw [norm_sub_rev]
        exact (continuous_norm.continuousAt (x := vStar - path r)).tendsto.comp
          (hvStar.sub (tendsto_const_nhds (x := path r)))
      have ht2 : Tendsto (fun t => C_y0 rp b * Real.sqrt (t - r)) (𝓝[<] T) (𝓝 (C_y0 rp b * Real.sqrt (T - r))) :=
        ((continuous_const.mul (Real.continuous_sqrt.comp (continuous_id.sub continuous_const))).continuousAt (x := T)).tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto_of_tendsto ht1 ht2 ?_
      filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
      have hpr_eq : path r = y_open r := by dsimp only [path]; rw [ite_eq_left hlt]
      rw [hpr_eq]
      have h := hopen_hold r ⟨hr.1, hlt⟩ t ⟨by linarith [hr.1, ht.1], ht.2⟩ ht.1.le
      exact h.trans (mul_le_mul_of_nonneg_right hCy_le (Real.sqrt_nonneg _))
  have hm_half := mild_restrict_right (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (0 : ℝ) ≤ T / 2)
    (by linarith : T / 2 ≤ T) hpath_mild
  have hpT_eq : path T = vStar := by dsimp only [path]; simp
  obtain ⟨V, hlap_V', hderiv_V, havg_V, hQV⟩ := contact_endpoint_V rp n hb0 hb_max hρ
    hT_bounds.1 hT_bounds.2 hpT_eq hm_half (hslow_c.mono (Icc_subset_Icc_left (by linarith)))
    (fun t ht => hpath_dom t ⟨by linarith [ht.1], ht.2⟩) hholder
  let r : Contact := ⟨path, T, V⟩
  have hrv : r.v = vStar := hpT_eq
  obtain ⟨htrans, hnu, hkappa⟩ := contact_trans_nu_kappa rp n r hb hρ hρA
    (hrv ▸ hon_v) (hrv ▸ hht_zero) (hrv ▸ hnorm_v) (hrv ▸ hQv_Z) havg_V hQV
  refine ⟨r, ⟨⟨hT_pos, hpath_mild, fun t ht => (hpath_dom t ht).1, hlow_c,
    fun t ht => (hopen_dom t ht).2.2.1 |> fun h => by simpa [r, path, ht.2] using h,
    hrv ▸ hht_zero, hrv ▸ hlap_V', hderiv_V⟩,
    fun t ht => (hpath_dom t ht).2.2.1, hT_bounds.1, hT_bounds.2, havg_V, hQV, htrans, hnu, hkappa⟩⟩

@[no_expose] def buildContact {p : Model} (rp : ReducedParams p) (B : Box) (n : ℕ) (w : X) : Contact :=
  if h : ∃ r : Contact, ContactSpec rp B n w r then Classical.choose h else ⟨fun _ => 0, 0, 0⟩

private lemma buildContact_spec {p : Model} (rp : ReducedParams p) {B : Box} (n : ℕ)
    (hb : B.b ∈ Ioo 0 rp.b_max) (hρ : 0 < B.ρ) (hρA : max B.ρ (2 * Real.sqrt B.b) < rp.fc.A_c)
    {w : X} (havg : avg w = B.b) (hw : ‖w - flat B.b‖ < d_red rp B.b B.ρ) :
    ContactSpec rp B n w (buildContact rp B n w) := by
  have hex := exists_contact_spec rp n hb hρ hρA havg hw
  simp only [buildContact, dite_eq_left hex]
  exact Classical.choose_spec hex

theorem reduced_buildContact {p : Model} (rp : ReducedParams p) {B : Box} (n : ℕ)
    (hb : B.b ∈ Ioo 0 rp.b_max) (hρ : 0 < B.ρ) (hρA : max B.ρ (2 * Real.sqrt B.b) < rp.fc.A_c)
    {w : X} (havg : avg w = B.b) (hw : ‖w - flat B.b‖ < d_red rp B.b B.ρ) :
    reduced p n (buildChart rp.fc n) (buildContact rp B n w) w :=
  (buildContact_spec rp n hb hρ hρA havg hw).hred

theorem simple_buildContact {p : Model} (rp : ReducedParams p) {B : Box} (n : ℕ)
    (hb : B.b ∈ Ioo 0 rp.b_max) (hρ : 0 < B.ρ) (hρA : max B.ρ (2 * Real.sqrt B.b) < rp.fc.A_c)
    {w : X} (havg : avg w = B.b) (hw : ‖w - flat B.b‖ < d_red rp B.b B.ρ) :
    simple p n (buildChart rp.fc n) (buildContact rp B n w) B (μ p 1 / 2) := by
  let g := buildChart rp.fc n
  let r := buildContact rp B n w
  have hs := buildContact_spec rp n hb hρ hρA havg hw
  have hbV : B.b < rp.fc.V_c := by linarith [hb.2.trans_le rp.hb_max_Vc, rp.fc.hV_pos]
  have hv_in : inside n g r.v := (hs.hred.2.2.1 r.T ⟨hs.hred.1.le, le_rfl⟩).1
  have hh0 : g.height r.v = 0 := hs.hred.2.2.2.2.2.1
  have hQ_r : ‖Q r.v‖ ≤ (3 / 2 : ℝ) * d_red rp B.b B.ρ := hs.hQ_path r.T ⟨hs.hred.1.le, le_rfl⟩
  have hcrit_lt : critical g r < B.ρ := by
    have h1 := chart_fold_norm_le rp.fc n hv_in.2.2
    rw [← rp.hC_f_eq] at h1
    have h2 := mul_le_mul_of_nonneg_left hQ_r (hC_f_pos rp).le
    have ⟨_, _, _, _, _, _, hdCf, _⟩ := d_red_bounds rp hb.1 hb.2 hρ
    exact lt_of_le_of_lt ((le_abs_self _).trans (h1.trans h2)) hdCf
  refine ⟨by linarith [hs.hT_lo, hb.1], by linarith [hs.hT_hi, hb.1], hcrit_lt,
    deriv_speed_critical_eq_zero rp.fc n r hρA hbV hv_in hh0,
    by linarith [hs.htrans],
    avg_phi_eq_one rp.fc n r hv_in hh0,
    eigen_zero_phi rp.fc n r hρA hbV hv_in hh0,
    eigen_zero_simple rp.fc n r hρA hbV hv_in hh0,
    eigen_spectral_gap rp.fc n r hρA hbV hv_in hh0,
    speed_pos_Ioc rp.fc n r hρA hbV hv_in hh0⟩

theorem nu_buildContact {p : Model} (rp : ReducedParams p) {B : Box} (n : ℕ)
    (hb : B.b ∈ Ioo 0 rp.b_max) (hρ : 0 < B.ρ) (hρA : max B.ρ (2 * Real.sqrt B.b) < rp.fc.A_c)
    {w : X} (havg : avg w = B.b) (hw : ‖w - flat B.b‖ < d_red rp B.b B.ρ) :
    ν p n (buildChart rp.fc n) (buildContact rp B n w) ∈ Icc (1 / 4 : ℝ) (7 / 4) :=
  (buildContact_spec rp n hb hρ hρA havg hw).hnu

theorem kappa_buildContact {p : Model} (rp : ReducedParams p) {B : Box} (n : ℕ)
    (hb : B.b ∈ Ioo 0 rp.b_max) (hρ : 0 < B.ρ) (hρA : max B.ρ (2 * Real.sqrt B.b) < rp.fc.A_c)
    {w : X} (havg : avg w = B.b) (hw : ‖w - flat B.b‖ < d_red rp B.b B.ρ) :
    κ p n (buildChart rp.fc n) (buildContact rp B n w) ∈ Icc (5 / 24 : ℝ) (33 / 8) :=
  (buildContact_spec rp n hb hρ hρA havg hw).hkappa

theorem norm_Q_buildContact_le {p : Model} (rp : ReducedParams p) {B : Box} (n : ℕ)
    (hb : B.b ∈ Ioo 0 rp.b_max) (hρ : 0 < B.ρ) (hρA : max B.ρ (2 * Real.sqrt B.b) < rp.fc.A_c)
    {w : X} (havg : avg w = B.b) (hw : ‖w - flat B.b‖ < d_red rp B.b B.ρ) :
    ∀ t ∈ Icc 0 (buildContact rp B n w).T,
      ‖Q ((buildContact rp B n w).path t)‖ ≤ (3 / 2 : ℝ) * d_red rp B.b B.ρ :=
  (buildContact_spec rp n hb hρ hρA havg hw).hQ_path

end FoldExit.Geometry

