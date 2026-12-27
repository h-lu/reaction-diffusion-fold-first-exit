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
public import Solution.Geometry.Reduced
public import Solution.Incoming.Elliptic
public import Solution.Incoming.LinearLower
public import Solution.Incoming.CoupledPDE
import all Mathlib.Basic.Real.Basic

public section

/-! # Coupled Mild Flow, Fluctuation Bounds (4.1), and Strong Velocity

Rank-uniform (`n : ℕ`, including PDE `n = 0`):
- `coupled_picard_exist`
- `fluct_bounds` (eq. 4.1, zero `sorry`)
- `hasDerivWithinAt_right_of_lap`
- `coupled_v_strong_deriv` (two-sided `HasDerivAt` on `Ioo 0 T` + `‖invQCLM p (V_slow t)‖ ≤ ‖v t‖ + ‖G^ε‖`)
-/

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical ContDiff NNReal

namespace FoldExit.Incoming

open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

/-! ### 1. Coupled local Picard-Lindelöf in `X × X` -/

theorem coupled_picard_exist {p : Model} {n : ℕ} {d₁ d₂ s δ R Lip M : ℝ} {u₀ v₀ : X}
    {N₁ N₂ : X × X → X}
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hδ : 0 < δ) (hR : 0 < R) (hLip : 0 ≤ Lip) (hM : 0 ≤ M)
    (hu₀ : proj n u₀ = u₀) (hv₀ : proj n v₀ = v₀)
    (hp₁ : ∀ q, proj n (N₁ q) = N₁ q) (hp₂ : ∀ q, proj n (N₂ q) = N₂ q)
    (hlip₁ : ∀ q₁ q₂, ‖q₁ - (u₀, v₀)‖ ≤ R → ‖q₂ - (u₀, v₀)‖ ≤ R → ‖N₁ q₁ - N₁ q₂‖ ≤ Lip * ‖q₁ - q₂‖)
    (hlip₂ : ∀ q₁ q₂, ‖q₁ - (u₀, v₀)‖ ≤ R → ‖q₂ - (u₀, v₀)‖ ≤ R → ‖N₂ q₁ - N₂ q₂‖ ≤ Lip * ‖q₁ - q₂‖)
    (hbd₁ : ∀ q, ‖q - (u₀, v₀)‖ ≤ R → ‖N₁ q‖ ≤ M)
    (hbd₂ : ∀ q, ‖q - (u₀, v₀)‖ ≤ R → ‖N₂ q‖ ≤ M)
    (hsmall₁ : ∀ t ∈ Icc s (s + δ), ‖heat p (d₁ * (t - s)) u₀ - u₀‖ + δ * M ≤ R)
    (hsmall₂ : ∀ t ∈ Icc s (s + δ), ‖heat p (d₂ * (t - s)) v₀ - v₀‖ + δ * M ≤ R)
    (hsmall_K : δ * Lip ≤ 1 / 2) :
    ∃ u v : ℝ → X,
      mild p n d₁ s (Icc s (s + δ)) u₀ (fun t => N₁ (u t, v t)) u ∧
      mild p n d₂ s (Icc s (s + δ)) v₀ (fun t => N₂ (u t, v t)) v ∧
      ∀ t ∈ Icc s (s + δ), ‖(u t, v t) - (u₀, v₀)‖ ≤ R := by
  have : Nonempty (Icc s (s + δ)) := ⟨⟨s, le_rfl, by linarith⟩⟩
  have : CompactSpace (Icc s (s + δ)) := isCompact_iff_compactSpace.mp isCompact_Icc
  let clamp : ℝ → Icc s (s + δ) := Set.projIcc s (s + δ) (by linarith)
  let B := Metric.closedBall (ContinuousMap.const (Icc s (s + δ)) (u₀, v₀)) R
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  have hmem : ∀ (f : C(Icc s (s + δ), X × X)), f ∈ B → ∀ t : Icc s (s + δ), ‖f t - (u₀, v₀)‖ ≤ R :=
    fun f hf t => by
      rw [Metric.mem_closedBall, ContinuousMap.dist_le hR.le] at hf
      simpa [dist_eq_norm] using hf t
  have hcontN : ∀ {N : X × X → X},
      (∀ q₁ q₂, ‖q₁ - (u₀, v₀)‖ ≤ R → ‖q₂ - (u₀, v₀)‖ ≤ R → ‖N q₁ - N q₂‖ ≤ Lip * ‖q₁ - q₂‖) →
      ∀ (f : C(Icc s (s + δ), X × X)), (∀ t, ‖f t - (u₀, v₀)‖ ≤ R) →
      ContinuousOn (fun r => N (f (clamp r))) (Icc s (s + δ)) := fun {N} hl f hf r _ => by
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    obtain ⟨η, hη, hbd⟩ := Metric.continuousAt_iff.mp
      ((f.continuous.comp continuous_projIcc).continuousAt (x := r)) (ε / (Lip + 1)) (div_pos hε (by linarith))
    refine ⟨η, hη, fun r' _ hr' => ?_⟩
    rw [dist_eq_norm]
    have h1 := hl (f (clamp r')) (f (clamp r)) (hf _) (hf _)
    have h2 := hbd hr'; rw [dist_eq_norm] at h2
    calc _ ≤ Lip * ‖f (clamp r') - f (clamp r)‖ := h1
      _ ≤ (Lip + 1) * ‖f (clamp r') - f (clamp r)‖ := by nlinarith [norm_nonneg (f (clamp r') - f (clamp r))]
      _ < (Lip + 1) * (ε / (Lip + 1)) := mul_lt_mul_of_pos_left h2 (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  let stepOne (d : ℝ) (hd : 0 ≤ d) (y₀ : X) (N : X × X → X) (f : C(Icc s (s + δ), X × X))
      (hfc : ContinuousOn (fun r => N (f (clamp r))) (Icc s (s + δ))) : C(Icc s (s + δ), X) :=
    ⟨fun t => heat p (d * (t.val - s)) y₀ + ∫ r in s..t.val, heat p (d * (t.val - r)) (N (f (clamp r))),
      continuousOn_iff_continuous_domRestrict.mp
        ((continuousOn_heat_apply_pair p (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
          (fun t (ht : t ∈ Icc s (s + δ)) => mul_nonneg hd (sub_nonneg.mpr ht.1))
          continuousOn_const).add (continuousOn_duhamel p hd (by linarith) hfc))⟩
  let Φ : B → B := fun f =>
    let g₁ := stepOne d₁ hd₁ u₀ N₁ f.val (hcontN hlip₁ f.val (hmem f.val f.property))
    let g₂ := stepOne d₂ hd₂ v₀ N₂ f.val (hcontN hlip₂ f.val (hmem f.val f.property))
    ⟨ContinuousMap.prodMk g₁ g₂, by
      rw [Metric.mem_closedBall, ContinuousMap.dist_le hR.le]; intro t
      rw [dist_eq_norm, Prod.norm_def]
      have hsub_bd : ∀ {d : ℝ} (hd : 0 ≤ d) {y₀ : X} {N : X × X → X}
          (hbN : ∀ q, ‖q - (u₀, v₀)‖ ≤ R → ‖N q‖ ≤ M)
          (hsm : ∀ t ∈ Icc s (s + δ), ‖heat p (d * (t - s)) y₀ - y₀‖ + δ * M ≤ R)
          (hfc : ContinuousOn (fun r => N (f.val (clamp r))) (Icc s (s + δ))),
          ‖(heat p (d * (t.val - s)) y₀ + ∫ r in s..t.val, heat p (d * (t.val - r)) (N (f.val (clamp r)))) - y₀‖ ≤ R :=
        fun {d} hd {y₀ N} hbN hsm hfc => by
          have hi : IntervalIntegrable (fun r => heat p (d * (t.val - r)) (N (f.val (clamp r)))) volume s t.val :=
            (continuousOn_heat_apply_pair p (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
              (fun r (hr : r ∈ Icc s t.val) => mul_nonneg hd (sub_nonneg.mpr hr.2))
              (hfc.mono (Icc_subset_Icc_right t.property.2))).intervalIntegrable_of_Icc t.property.1
          have hI : ‖∫ r in s..t.val, heat p (d * (t.val - r)) (N (f.val (clamp r)))‖ ≤ δ * M :=
            (intervalIntegral.norm_integral_le_integral_norm t.property.1).trans (by
              calc _ ≤ ∫ _r in s..t.val, M :=
                    intervalIntegral.integral_mono_on t.property.1 hi.norm intervalIntegrable_const fun r hr =>
                      (norm_heat_le p (mul_nonneg hd (sub_nonneg.mpr hr.2)) _).trans (hbN _ (hmem f.val f.property _))
                _ = (t.val - s) * M := by rw [intervalIntegral.integral_const, smul_eq_mul]
                _ ≤ δ * M := mul_le_mul_of_nonneg_right (by linarith [t.property.2]) hM)
          have htri : ‖(heat p (d * (t.val - s)) y₀ - y₀) +
              ∫ r in s..t.val, heat p (d * (t.val - r)) (N (f.val (clamp r)))‖ ≤
              ‖heat p (d * (t.val - s)) y₀ - y₀‖ + δ * M :=
            (norm_add_le _ _).trans (add_le_add le_rfl hI)
          rw [show heat p (d * (t.val - s)) y₀ +
              (∫ r in s..t.val, heat p (d * (t.val - r)) (N (f.val (clamp r)))) - y₀ =
              (heat p (d * (t.val - s)) y₀ - y₀) +
              ∫ r in s..t.val, heat p (d * (t.val - r)) (N (f.val (clamp r))) by abel]
          exact htri.trans (hsm t.val t.property)
      exact max_le (hsub_bd hd₁ hbd₁ hsmall₁ (hcontN hlip₁ f.val (hmem f.val f.property)))
        (hsub_bd hd₂ hbd₂ hsmall₂ (hcontN hlip₂ f.val (hmem f.val f.property)))⟩
  have hcontr : ContractingWith (1 / 2 : NNReal) Φ :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f₁ f₂ => by
      rw [Subtype.dist_eq, Subtype.dist_eq, ContinuousMap.dist_le (by positivity)]
      intro t; rw [dist_eq_norm, Prod.norm_def]
      have hcoord : ∀ {d : ℝ} (hd : 0 ≤ d) {y₀ : X} {N : X × X → X}
          (hlN : ∀ q₁ q₂, ‖q₁ - (u₀, v₀)‖ ≤ R → ‖q₂ - (u₀, v₀)‖ ≤ R → ‖N q₁ - N q₂‖ ≤ Lip * ‖q₁ - q₂‖)
          (hfc₁ : ContinuousOn (fun r => N (f₁.val (clamp r))) (Icc s (s + δ)))
          (hfc₂ : ContinuousOn (fun r => N (f₂.val (clamp r))) (Icc s (s + δ))),
          ‖(heat p (d * (t.val - s)) y₀ + ∫ r in s..t.val, heat p (d * (t.val - r)) (N (f₁.val (clamp r)))) -
            (heat p (d * (t.val - s)) y₀ + ∫ r in s..t.val, heat p (d * (t.val - r)) (N (f₂.val (clamp r))))‖ ≤
            (1 / 2 : ℝ) * dist f₁.val f₂.val := fun {d} hd {y₀ N} hlN hfc₁ hfc₂ => by
        have hi₁ : IntervalIntegrable (fun r => heat p (d * (t.val - r)) (N (f₁.val (clamp r)))) volume s t.val :=
          (continuousOn_heat_apply_pair p (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
            (fun r (hr : r ∈ Icc s t.val) => mul_nonneg hd (sub_nonneg.mpr hr.2))
            (hfc₁.mono (Icc_subset_Icc_right t.property.2))).intervalIntegrable_of_Icc t.property.1
        have hi₂ : IntervalIntegrable (fun r => heat p (d * (t.val - r)) (N (f₂.val (clamp r)))) volume s t.val :=
          (continuousOn_heat_apply_pair p (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
            (fun r (hr : r ∈ Icc s t.val) => mul_nonneg hd (sub_nonneg.mpr hr.2))
            (hfc₂.mono (Icc_subset_Icc_right t.property.2))).intervalIntegrable_of_Icc t.property.1
        rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi₁ hi₂]
        refine (intervalIntegral.norm_integral_le_integral_norm t.property.1).trans ?_
        calc _ ≤ ∫ _r in s..t.val, Lip * dist f₁.val f₂.val :=
              intervalIntegral.integral_mono_on t.property.1 (hi₁.sub hi₂).norm intervalIntegrable_const fun r hr => by
                have hnn := mul_nonneg hd (sub_nonneg.mpr hr.2)
                rw [← heatCLM_eq_heat p _ hnn, ← heatCLM_eq_heat p _ hnn, ← map_sub, heatCLM_eq_heat]
                exact (norm_heat_le p hnn _).trans ((hlN _ _ (hmem f₁.val f₁.property _) (hmem f₂.val f₂.property _)).trans
                  (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist (clamp r)) hLip))
          _ = (t.val - s) * (Lip * dist f₁.val f₂.val) := by rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ (1 / 2 : ℝ) * dist f₁.val f₂.val := by
            have h1 : (t.val - s) * (Lip * dist f₁.val f₂.val) ≤ δ * (Lip * dist f₁.val f₂.val) :=
              mul_le_mul_of_nonneg_right (by linarith [t.property.2]) (mul_nonneg hLip dist_nonneg)
            have h2 : δ * (Lip * dist f₁.val f₂.val) = (δ * Lip) * dist f₁.val f₂.val := by ring
            exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_right hsmall_K dist_nonneg))
      exact max_le (hcoord hd₁ hlip₁ (hcontN hlip₁ f₁.val (hmem f₁.val f₁.property)) (hcontN hlip₁ f₂.val (hmem f₂.val f₂.property)))
        (hcoord hd₂ hlip₂ (hcontN hlip₂ f₁.val (hmem f₁.val f₁.property)) (hcontN hlip₂ f₂.val (hmem f₂.val f₂.property)))⟩
  let f₀ : B := ⟨ContinuousMap.const (Icc s (s + δ)) (u₀, v₀), Metric.mem_closedBall_self hR.le⟩
  obtain ⟨fstar, hfix, _, _⟩ := hcontr.exists_fixedPoint f₀ (edist_ne_top _ _)
  let u : ℝ → X := fun t => (fstar.val (clamp t)).1
  let v : ℝ → X := fun t => (fstar.val (clamp t)).2
  have hcu : ContinuousOn u (Icc s (s + δ)) := (continuous_fst.comp (fstar.val.continuous.comp continuous_projIcc)).continuousOn
  have hcv : ContinuousOn v (Icc s (s + δ)) := (continuous_snd.comp (fstar.val.continuous.comp continuous_projIcc)).continuousOn
  have hstep_s : (Φ fstar).val ⟨s, le_rfl, by linarith⟩ = (u₀, v₀) :=
    Prod.ext (by change heat p (d₁ * (s - s)) u₀ + _ = u₀; simp [heat_zero])
             (by change heat p (d₂ * (s - s)) v₀ + _ = v₀; simp [heat_zero])
  have hm₁ : mild p n d₁ s (Icc s (s + δ)) u₀ (fun t => N₁ (u t, v t)) u := by
    refine ⟨?_, hcu, fun t ht => ?_⟩
    · have h := congrArg (fun g : B => (g.val ⟨s, le_rfl, by linarith⟩).1) hfix
      have hcl : clamp s = ⟨s, le_rfl, by linarith⟩ := Set.projIcc_of_mem (by linarith) ⟨le_rfl, by linarith⟩
      dsimp only [u]; rw [hcl, ← h, hstep_s]
    · have h := congrArg (fun g : B => (g.val ⟨t, ht⟩).1) hfix
      have hcl : clamp t = ⟨t, ht⟩ := Set.projIcc_of_mem (by linarith) ht
      have hy : u t = heat p (d₁ * (t - s)) u₀ + ∫ r in s..t, heat p (d₁ * (t - r)) (N₁ (u r, v r)) := by
        dsimp only [u]; rw [hcl, ← h]; rfl
      have hi : IntervalIntegrable (fun r => heat p (d₁ * (t - r)) (N₁ (u r, v r))) volume s t :=
        (continuousOn_heat_apply_pair p (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
          (fun r (hr : r ∈ Icc s t) => mul_nonneg hd₁ (sub_nonneg.mpr hr.2))
          ((hcontN hlip₁ fstar.val (hmem fstar.val fstar.property)).mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
      refine ⟨?_, hi, hy⟩
      rw [hy, ← projCLM_eq_proj, map_add, projCLM_eq_proj,
        ← heat_proj_comm p n (mul_nonneg hd₁ (sub_nonneg.mpr ht.1)), hu₀,
        ← (projCLM n).intervalIntegral_comp_comm hi]
      congr 1; refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => ?_)
      rw [uIoc_of_le ht.1] at hr
      rw [projCLM_eq_proj, ← heat_proj_comm p n (mul_nonneg hd₁ (sub_nonneg.mpr hr.2)), hp₁]
  have hm₂ : mild p n d₂ s (Icc s (s + δ)) v₀ (fun t => N₂ (u t, v t)) v := by
    refine ⟨?_, hcv, fun t ht => ?_⟩
    · have h := congrArg (fun g : B => (g.val ⟨s, le_rfl, by linarith⟩).2) hfix
      have hcl : clamp s = ⟨s, le_rfl, by linarith⟩ := Set.projIcc_of_mem (by linarith) ⟨le_rfl, by linarith⟩
      dsimp only [v]; rw [hcl, ← h, hstep_s]
    · have h := congrArg (fun g : B => (g.val ⟨t, ht⟩).2) hfix
      have hcl : clamp t = ⟨t, ht⟩ := Set.projIcc_of_mem (by linarith) ht
      have hy : v t = heat p (d₂ * (t - s)) v₀ + ∫ r in s..t, heat p (d₂ * (t - r)) (N₂ (u r, v r)) := by
        dsimp only [v]; rw [hcl, ← h]; rfl
      have hi : IntervalIntegrable (fun r => heat p (d₂ * (t - r)) (N₂ (u r, v r))) volume s t :=
        (continuousOn_heat_apply_pair p (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
          (fun r (hr : r ∈ Icc s t) => mul_nonneg hd₂ (sub_nonneg.mpr hr.2))
          ((hcontN hlip₂ fstar.val (hmem fstar.val fstar.property)).mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
      refine ⟨?_, hi, hy⟩
      rw [hy, ← projCLM_eq_proj, map_add, projCLM_eq_proj,
        ← heat_proj_comm p n (mul_nonneg hd₂ (sub_nonneg.mpr ht.1)), hv₀,
        ← (projCLM n).intervalIntegral_comp_comm hi]
      congr 1; refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => ?_)
      rw [uIoc_of_le ht.1] at hr
      rw [projCLM_eq_proj, ← heat_proj_comm p n (mul_nonneg hd₂ (sub_nonneg.mpr hr.2)), hp₂]
  exact ⟨u, v, hm₁, hm₂, fun t _ => hmem fstar.val fstar.property (clamp t)⟩

/-! ### 2. Small helpers & Equation (4.1) fluctuation bounds -/

private lemma Q_heat_comm' (p : Model) {s : ℝ} (hs : 0 ≤ s) (w : X) :
    Q (heat p s w) = heat p s (Q w) := by
  ext j; simp only [Q_apply, heat_apply p s hs]; by_cases hj : j = 0 <;> simp [hj]

private lemma Q_sub' (x y : X) : Q (x - y) = Q x - Q y := by
  rw [← QCLM_eq_Q (x - y), map_sub, QCLM_eq_Q, QCLM_eq_Q]

private lemma Q_add' (x y : X) : Q (x + y) = Q x + Q y := by
  rw [← QCLM_eq_Q (x + y), map_add, QCLM_eq_Q, QCLM_eq_Q]

private lemma Q_smul' (c : ℝ) (x : X) : Q (c • x) = c • Q x := by
  rw [← QCLM_eq_Q (c • x), map_smul, QCLM_eq_Q]

private lemma continuousOn_of_lip2 {I : Set ℝ} {u v : ℝ → X} {f : X → X → X} {K : ℝ}
    (hK : 0 < K) (hu : ContinuousOn u I) (hv : ContinuousOn v I)
    (hlip : ∀ r ∈ I, ∀ s ∈ I, ‖f (u r) (v r) - f (u s) (v s)‖ ≤ K * max ‖u r - u s‖ ‖v r - v s‖) :
    ContinuousOn (fun r => f (u r) (v r)) I := fun s hs => by
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hu s hs) (ε / K) (div_pos hε hK)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hv s hs) (ε / K) (div_pos hε hK)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r hr hd => ?_⟩
  rw [dist_eq_norm]
  have hd1 := hb₁ hr (lt_of_lt_of_le hd (min_le_left _ _))
  have hd2 := hb₂ hr (lt_of_lt_of_le hd (min_le_right _ _))
  rw [dist_eq_norm] at hd1 hd2
  exact (hlip r hr s hs).trans_lt ((mul_lt_mul_of_pos_left (max_lt hd1 hd2) hK).trans_eq (mul_div_cancel₀ _ hK.ne'))

private lemma fluct_u_bound {p : Model} (ip : IncomingParams p) (n : ℕ) {e T : ℝ}
    (he : e ∈ Icc 0 ip.e_safe) (hT : 0 ≤ T) {u₀ v₀ : X} {u v : ℝ → X}
    (hmu : mild p n 1 0 (Icc 0 T) u₀ (fun t => F p n e (u t) (v t)) u)
    (hmv : mild p n e 0 (Icc 0 T) v₀ (fun t => e • G p n e (u t) (v t)) v)
    (hub : ∀ t ∈ Icc 0 T, ‖u t‖ < ip.R_inc)
    (hvb : ∀ t ∈ Icc 0 T, ‖v t‖ < ip.R_inc) :
    let γ := μ p 1 / 2
    ∀ t ∈ Icc 0 T, ‖Q (u t)‖ ≤ Real.exp (-γ * t) * ‖Q u₀‖ +
      ip.L_F_e * ∫ s in (0 : ℝ)..t, Real.exp (-γ * (t - s)) * ‖Q (v s)‖ := by
  intro γ
  have hL : 0 < p.L := ip.rp.fc.fb.hL
  have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
  have hLF_pos : 0 < ip.L_F_e := lt_of_lt_of_le one_pos ip.hL_F_e_ge
  have hQu_c : ContinuousOn (fun s => ‖Q (u s)‖) (Icc 0 T) :=
    ((QCLM.continuous.comp_continuousOn hmu.2.1).norm).congr fun s _ => by simp [QCLM_eq_Q]
  have hQv_c : ContinuousOn (fun s => ‖Q (v s)‖) (Icc 0 T) :=
    ((QCLM.continuous.comp_continuousOn hmv.2.1).norm).congr fun s _ => by simp [QCLM_eq_Q]
  have hF_c : ContinuousOn (fun s => Q (F p n e (u s) (v s))) (Icc 0 T) :=
    continuousOn_of_lip2 (f := fun a b => Q (F p n e a b)) hLF_pos hmu.2.1 hmv.2.1 fun r hr s hs => by
      rw [← Q_sub']; exact (norm_Q_le _).trans (ip.hF_lip n e he _ _ _ _ (hub r hr) (hvb r hr) (hub s hs) (hvb s hs))
  have hQF : ∀ s ∈ Icc 0 T, ‖Q (F p n e (u s) (v s))‖ ≤
      (μ p 1 / 4) * ‖Q (u s)‖ + ip.L_F_e * ‖Q (v s)‖ := fun s hs => by
    have hfl_u : ‖flat (avg (u s))‖ < ip.R_inc := by
      rw [Spectral.norm_flat]; exact lt_of_le_of_lt (lp.norm_apply_le_norm (by simp) _ 0) (hub s hs)
    have hfl_v : ‖flat (avg (v s))‖ < ip.R_inc := by
      rw [Spectral.norm_flat]; exact lt_of_le_of_lt (lp.norm_apply_le_norm (by simp) _ 0) (hvb s hs)
    have h1 := ip.hQ_F_u_lip n e he (u s) (flat (avg (u s))) (v s) (hub s hs) hfl_u (hvb s hs) (avg_flat _).symm
    have hQ0 : Q (flat (avg (u s))) = 0 := by ext j; simp [Q_apply, flat_apply]; by_cases hj : j = 0 <;> simp [hj]
    rw [hQ0, sub_zero] at h1
    have h2 : ‖Q (F p n e (flat (avg (u s))) (v s) - F p n e (flat (avg (u s))) (flat (avg (v s))))‖ ≤
        ip.L_F_e * ‖Q (v s)‖ :=
      (norm_Q_le _).trans ((ip.hF_lip n e he _ (v s) _ (flat (avg (v s))) hfl_u (hvb s hs) hfl_u hfl_v).trans_eq
        (by rw [sub_self, norm_zero, max_eq_right (norm_nonneg _)]; rfl))
    have h0 := Q_F_flat_eq_zero_e hL n e (avg (u s)) (avg (v s))
    have halg : F p n e (u s) (v s) - F p n e (flat (avg (u s))) (flat (avg (v s))) =
        (F p n e (u s) (v s) - F p n e (flat (avg (u s))) (v s)) +
        (F p n e (flat (avg (u s))) (v s) - F p n e (flat (avg (u s))) (flat (avg (v s)))) := by abel
    have hsplit_q : Q (F p n e (u s) (v s)) =
        Q (F p n e (u s) (v s) - F p n e (flat (avg (u s))) (v s)) +
        Q (F p n e (flat (avg (u s))) (v s) - F p n e (flat (avg (u s))) (flat (avg (v s)))) := by
      rw [← Q_add', ← halg, Q_sub', h0, sub_zero]
    rw [hsplit_q]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hraw : ∀ t ∈ Icc 0 T, ‖Q (u t)‖ ≤ Real.exp (-μ p 1 * t) * ‖Q u₀‖ +
      ∫ s in (0 : ℝ)..t, Real.exp (-μ p 1 * (t - s)) * ((μ p 1 / 4) * ‖Q (u s)‖ + ip.L_F_e * ‖Q (v s)‖) :=
    fun t ht => by
      obtain ⟨_, hint, heq⟩ := hmu.2.2 t ht
      have hQeq : Q (u t) = heat p (1 * (t - 0)) (Q u₀) +
          ∫ s in (0 : ℝ)..t, heat p (1 * (t - s)) (Q (F p n e (u s) (v s))) := by
        rw [← QCLM_eq_Q (u t), heq, map_add, QCLM_eq_Q, ← QCLM.intervalIntegral_comp_comm hint]
        congr 1
        · exact Q_heat_comm' p (by linarith [ht.1]) u₀
        · refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
          rw [uIoc_of_le ht.1] at hs; rw [QCLM_eq_Q]
          exact Q_heat_comm' p (mul_nonneg zero_le_one (sub_nonneg.mpr hs.2)) _
      rw [hQeq]
      have hi_Q : IntervalIntegrable (fun s => heat p (1 * (t - s)) (Q (F p n e (u s) (v s)))) volume 0 t :=
        (continuousOn_heat_apply_pair p (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
          (fun s (hs : s ∈ Icc 0 t) => mul_nonneg zero_le_one (sub_nonneg.mpr hs.2))
          (hF_c.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
      have hi_R : IntervalIntegrable (fun s => Real.exp (-μ p 1 * (t - s)) *
          ((μ p 1 / 4) * ‖Q (u s)‖ + ip.L_F_e * ‖Q (v s)‖)) volume 0 t :=
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
          ((continuousOn_const.mul (hQu_c.mono (Icc_subset_Icc_right ht.2))).add
            (continuousOn_const.mul (hQv_c.mono (Icc_subset_Icc_right ht.2))))).intervalIntegrable_of_Icc ht.1
      refine (norm_add_le _ _).trans (add_le_add ?_ ((intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_))
      · simpa using norm_heat_Q_le p (sub_nonneg.mpr ht.1) u₀
      · exact intervalIntegral.integral_mono_on ht.1 hi_Q.norm hi_R fun s hs => by
          simpa only [one_mul] using (norm_heat_Q_le p (sub_nonneg.mpr hs.2) _).trans
            (mul_le_mul_of_nonneg_left (hQF s ⟨hs.1, hs.2.trans ht.2⟩) (Real.exp_pos _).le)
  let φ : ℝ → ℝ := fun t => Real.exp (μ p 1 * t) * ‖Q (u t)‖
  let g : ℝ → ℝ := fun t => Real.exp (μ p 1 * t) * (ip.L_F_e * ‖Q (v t)‖)
  have hφ_c : ContinuousOn φ (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hQu_c
  have hg_c : ContinuousOn g (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul (continuousOn_const.mul hQv_c)
  have hgr := gronwall_forcing_exp (A := ‖Q u₀‖) hT (by positivity : 0 < μ p 1 / 4) hφ_c hg_c fun t ht => by
    have hm := mul_le_mul_of_nonneg_left (hraw t ht) (Real.exp_pos (μ p 1 * t)).le
    have h0 : Real.exp (μ p 1 * t) * (Real.exp (-μ p 1 * t) * ‖Q u₀‖) = ‖Q u₀‖ := by
      rw [← mul_assoc, ← Real.exp_add, show μ p 1 * t + -μ p 1 * t = 0 by ring, Real.exp_zero, one_mul]
    have hI : Real.exp (μ p 1 * t) * ∫ s in (0 : ℝ)..t,
        Real.exp (-μ p 1 * (t - s)) * ((μ p 1 / 4) * ‖Q (u s)‖ + ip.L_F_e * ‖Q (v s)‖) =
        (∫ s in (0 : ℝ)..t, g s) + (μ p 1 / 4) * ∫ s in (0 : ℝ)..t, φ s := by
      rw [← intervalIntegral.integral_const_mul]
      have hrw : (fun s => Real.exp (μ p 1 * t) * (Real.exp (-μ p 1 * (t - s)) *
          ((μ p 1 / 4) * ‖Q (u s)‖ + ip.L_F_e * ‖Q (v s)‖))) =
          fun s => g s + (μ p 1 / 4) * φ s := funext fun s => by
        dsimp only [g, φ]
        have he : Real.exp (μ p 1 * t) * Real.exp (-μ p 1 * (t - s)) = Real.exp (μ p 1 * s) := by
          rw [← Real.exp_add]; congr 1; ring
        calc _ = (Real.exp (μ p 1 * t) * Real.exp (-μ p 1 * (t - s))) *
              ((μ p 1 / 4) * ‖Q (u s)‖ + ip.L_F_e * ‖Q (v s)‖) := by ring
          _ = _ := by rw [he]; ring
      rw [hrw, intervalIntegral.integral_add (f := g) (g := fun s => (μ p 1 / 4) * φ s)
        ((hg_c.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
        ((continuousOn_const.mul (hφ_c.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1),
        intervalIntegral.integral_const_mul]
    rw [mul_add, h0, hI] at hm; linarith
  intro t ht
  have hm := mul_le_mul_of_nonneg_left (hgr t ht) (Real.exp_pos (-μ p 1 * t)).le
  have hL1 : Real.exp (-μ p 1 * t) * φ t = ‖Q (u t)‖ := by
    dsimp only [φ]; rw [← mul_assoc, ← Real.exp_add, show -μ p 1 * t + μ p 1 * t = 0 by ring, Real.exp_zero, one_mul]
  rw [hL1, mul_add, sub_zero, ← mul_assoc, ← Real.exp_add,
    show -μ p 1 * t + μ p 1 / 4 * t = -(3 * μ p 1 / 4) * t by ring,
    ← intervalIntegral.integral_const_mul] at hm
  refine hm.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by dsimp only [γ]; nlinarith [ht.1])) (norm_nonneg _)
  · rw [← intervalIntegral.integral_const_mul]
    have hiL : IntervalIntegrable (fun s => Real.exp (-μ p 1 * t) * (Real.exp (μ p 1 / 4 * (t - s)) * g s)) volume 0 t :=
      (continuousOn_const.mul ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).continuousOn.mul
        (hg_c.mono (Icc_subset_Icc_right ht.2)))).intervalIntegrable_of_Icc ht.1
    have hiR : IntervalIntegrable (fun s => ip.L_F_e * (Real.exp (-γ * (t - s)) * ‖Q (v s)‖)) volume 0 t :=
      (continuousOn_const.mul ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).continuousOn.mul
        (hQv_c.mono (Icc_subset_Icc_right ht.2)))).intervalIntegrable_of_Icc ht.1
    refine intervalIntegral.integral_mono_on ht.1 hiL hiR fun s hs => ?_
    dsimp only [g, γ]
    have he : Real.exp (-μ p 1 * t) * Real.exp (μ p 1 / 4 * (t - s)) * Real.exp (μ p 1 * s) =
        Real.exp (-(3 * μ p 1 / 4) * (t - s)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hle : Real.exp (-(3 * μ p 1 / 4) * (t - s)) ≤ Real.exp (-(μ p 1 / 2) * (t - s)) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.2])
    calc _ = (Real.exp (-μ p 1 * t) * Real.exp (μ p 1 / 4 * (t - s)) * Real.exp (μ p 1 * s)) *
          (ip.L_F_e * ‖Q (v s)‖) := by ring
      _ ≤ Real.exp (-(μ p 1 / 2) * (t - s)) * (ip.L_F_e * ‖Q (v s)‖) :=
          mul_le_mul_of_nonneg_right (he.le.trans hle) (by positivity)
      _ = ip.L_F_e * (Real.exp (-(μ p 1 / 2) * (t - s)) * ‖Q (v s)‖) := by ring

private lemma fluct_v_conv_le {p : Model} (ip : IncomingParams p) (n : ℕ) {e T t : ℝ}
    (he : e ∈ Icc 0 ip.e_safe) (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) {u₀ v₀ : X} {u v : ℝ → X}
    (hmu : mild p n 1 0 (Icc 0 T) u₀ (fun t => F p n e (u t) (v t)) u)
    (hmv : mild p n e 0 (Icc 0 T) v₀ (fun t => e • G p n e (u t) (v t)) v)
    (hub : ∀ t ∈ Icc 0 T, ‖u t‖ < ip.R_inc)
    (hvb : ∀ t ∈ Icc 0 T, ‖v t‖ < ip.R_inc) :
    let γ := μ p 1 / 2
    ∫ s in (0 : ℝ)..t, ‖Q (u s)‖ ≤
      ‖Q u₀‖ / γ + (ip.L_F_e / γ) * ∫ s in (0 : ℝ)..t, ‖Q (v s)‖ := by
  intro γ
  have hL : 0 < p.L := ip.rp.fc.fb.hL
  have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
  have hγ : 0 < γ := by positivity
  have hLF_pos : 0 < ip.L_F_e := lt_of_lt_of_le one_pos ip.hL_F_e_ge
  have hQ_u_bd := fluct_u_bound ip n he hT hmu hmv hub hvb
  have hQu_c : ContinuousOn (fun s => ‖Q (u s)‖) (Icc 0 T) :=
    ((QCLM.continuous.comp_continuousOn hmu.2.1).norm).congr fun s _ => by simp [QCLM_eq_Q]
  have hQv_c : ContinuousOn (fun s => ‖Q (v s)‖) (Icc 0 T) :=
    ((QCLM.continuous.comp_continuousOn hmv.2.1).norm).congr fun s _ => by simp [QCLM_eq_Q]
  have hconv_c : ContinuousOn (fun s => ∫ r in (0 : ℝ)..s, Real.exp (-γ * (s - r)) * ‖Q (v r)‖) (Icc 0 T) := by
    have hrew : (fun s => ∫ r in (0 : ℝ)..s, Real.exp (-γ * (s - r)) * ‖Q (v r)‖) =
        fun s => Real.exp (-γ * s) * ∫ r in (0 : ℝ)..s, Real.exp (γ * r) * ‖Q (v r)‖ :=
      funext fun s => by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun r _ => by
          rw [← mul_assoc, ← Real.exp_add, show -γ * s + γ * r = -γ * (s - r) by ring]
    rw [hrew]
    have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (show IntegrableOn (fun r => Real.exp (γ * r) * ‖Q (v r)‖) (uIcc 0 T) volume by
        rw [uIcc_of_le hT]
        exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hQv_c).integrableOn_Icc)
    rw [uIcc_of_le hT] at hc
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hc
  have hiL : IntervalIntegrable (fun s => ‖Q (u s)‖) volume 0 t :=
    (hQu_c.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hiE : IntervalIntegrable (fun s => Real.exp (-γ * s) * ‖Q u₀‖) volume 0 t :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc ht.1
  have hiC : IntervalIntegrable (fun s => ip.L_F_e * ∫ r in (0 : ℝ)..s, Real.exp (-γ * (s - r)) * ‖Q (v r)‖) volume 0 t :=
    (continuousOn_const.mul (hconv_c.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  have hmono := intervalIntegral.integral_mono_on ht.1 hiL (hiE.add hiC) fun s hs => hQ_u_bd s ⟨hs.1, hs.2.trans ht.2⟩
  rw [intervalIntegral.integral_add hiE hiC, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul] at hmono
  have hE_int : ∫ s in (0 : ℝ)..t, Real.exp (-γ * s) ≤ 1 / γ := by
    have hhd : ∀ x : ℝ, HasDerivAt (fun s : ℝ => -Real.exp (-γ * s) / γ) (Real.exp (-γ * x)) x := fun x =>
      (((Real.hasDerivAt_exp (-γ * x)).comp x ((hasDerivAt_id x).const_mul (-γ))).neg.div_const γ).congr_deriv
        (by field_simp [hγ.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hhd x)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp only [mul_zero, Real.exp_zero]
    have : 0 ≤ Real.exp (-γ * t) / γ := by positivity
    rw [show -Real.exp (-γ * t) / γ - -1 / γ = 1 / γ - Real.exp (-γ * t) / γ by ring]; linarith
  have hC_div : ∫ s in (0 : ℝ)..t, (∫ r in (0 : ℝ)..s, Real.exp (-γ * (s - r)) * ‖Q (v r)‖) ≤
      (1 / γ) * ∫ s in (0 : ℝ)..t, ‖Q (v s)‖ := by
    rw [one_div_mul_eq_div, le_div_iff₀' hγ]
    exact integral_exp_conv_le hT hQv_c (fun _ _ => norm_nonneg _) t ht
  have h1 : (∫ s in (0 : ℝ)..t, Real.exp (-γ * s)) * ‖Q u₀‖ ≤ ‖Q u₀‖ / γ :=
    (mul_le_mul_of_nonneg_right hE_int (norm_nonneg (Q u₀))).trans_eq (by ring)
  have h2 : ip.L_F_e * ∫ s in (0 : ℝ)..t, (∫ r in (0 : ℝ)..s, Real.exp (-γ * (s - r)) * ‖Q (v r)‖) ≤
      (ip.L_F_e / γ) * ∫ s in (0 : ℝ)..t, ‖Q (v s)‖ :=
    (mul_le_mul_of_nonneg_left hC_div hLF_pos.le).trans_eq (by ring)
  linarith only [hmono, h1, h2]

private lemma fluct_v_raw {p : Model} (ip : IncomingParams p) (n : ℕ) {e T t : ℝ}
    (he : e ∈ Icc 0 ip.e_safe) (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) {u₀ v₀ : X} {u v : ℝ → X}
    (hmu : mild p n 1 0 (Icc 0 T) u₀ (fun t => F p n e (u t) (v t)) u)
    (hmv : mild p n e 0 (Icc 0 T) v₀ (fun t => e • G p n e (u t) (v t)) v)
    (hub : ∀ t ∈ Icc 0 T, ‖u t‖ < ip.R_inc)
    (hvb : ∀ t ∈ Icc 0 T, ‖v t‖ < ip.R_inc) :
    let γ := μ p 1 / 2
    let K_v := ip.L_G_e + ip.L_G_e * ip.L_F_e / γ
    ‖Q (v t)‖ ≤ (‖Q v₀‖ + (ip.L_G_e / γ) * e * ‖Q u₀‖) +
      (e * K_v) * ∫ s in (0 : ℝ)..t, ‖Q (v s)‖ := by
  intro γ K_v
  have hL : 0 < p.L := ip.rp.fc.fb.hL
  have hLG_pos : 0 < ip.L_G_e := lt_of_lt_of_le one_pos ip.hL_G_e_ge
  have hQu_c : ContinuousOn (fun s => ‖Q (u s)‖) (Icc 0 T) :=
    ((QCLM.continuous.comp_continuousOn hmu.2.1).norm).congr fun s _ => by simp [QCLM_eq_Q]
  have hQv_c : ContinuousOn (fun s => ‖Q (v s)‖) (Icc 0 T) :=
    ((QCLM.continuous.comp_continuousOn hmv.2.1).norm).congr fun s _ => by simp [QCLM_eq_Q]
  have hG_c : ContinuousOn (fun s => e • Q (G p n e (u s) (v s))) (Icc 0 T) :=
    (continuous_const_smul e).comp_continuousOn (continuousOn_of_lip2 (f := fun a b => Q (G p n e a b)) hLG_pos hmu.2.1 hmv.2.1 fun r hr s hs => by
      rw [← Q_sub']; exact (norm_Q_le _).trans (ip.hG_lip n e he _ _ _ _ (hub r hr) (hvb r hr) (hub s hs) (hvb s hs)))
  obtain ⟨_, hint, heq⟩ := hmv.2.2 t ht
  have hQeq : Q (v t) = heat p (e * (t - 0)) (Q v₀) +
      ∫ s in (0 : ℝ)..t, heat p (e * (t - s)) (e • Q (G p n e (u s) (v s))) := by
    rw [← QCLM_eq_Q (v t), heq, map_add, QCLM_eq_Q, ← QCLM.intervalIntegral_comp_comm hint]
    congr 1
    · exact Q_heat_comm' p (mul_nonneg he.1 (sub_nonneg.mpr ht.1)) v₀
    · refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
      rw [uIoc_of_le ht.1] at hs
      rw [QCLM_eq_Q, Q_heat_comm' p (mul_nonneg he.1 (sub_nonneg.mpr hs.2)), Q_smul']
  rw [hQeq]
  have hQG : ∀ s ∈ Icc 0 T, ‖Q (G p n e (u s) (v s))‖ ≤
      ip.L_G_e * (‖Q (u s)‖ + ‖Q (v s)‖) := fun s hs => by
    have hfl_u : ‖flat (avg (u s))‖ < ip.R_inc := by
      rw [Spectral.norm_flat]; exact lt_of_le_of_lt (lp.norm_apply_le_norm (by simp) _ 0) (hub s hs)
    have hfl_v : ‖flat (avg (v s))‖ < ip.R_inc := by
      rw [Spectral.norm_flat]; exact lt_of_le_of_lt (lp.norm_apply_le_norm (by simp) _ 0) (hvb s hs)
    have h0 := Q_G_flat_eq_zero_e hL n e (avg (u s)) (avg (v s))
    have hQeq_s : Q (G p n e (u s) (v s)) = Q (G p n e (u s) (v s) - G p n e (flat (avg (u s))) (flat (avg (v s)))) := by
      rw [Q_sub', h0, sub_zero]
    rw [hQeq_s]
    refine (norm_Q_le _).trans ((ip.hG_lip n e he _ _ _ _ (hub s hs) (hvb s hs) hfl_u hfl_v).trans ?_)
    have hdu : u s - flat (avg (u s)) = Q (u s) := rfl
    have hdv : v s - flat (avg (v s)) = Q (v s) := rfl
    rw [hdu, hdv]
    exact mul_le_mul_of_nonneg_left
      (max_le (by linarith [norm_nonneg (Q (v s))]) (by linarith [norm_nonneg (Q (u s))])) hLG_pos.le
  have hi1 : IntervalIntegrable (fun s => heat p (e * (t - s)) (e • Q (G p n e (u s) (v s)))) volume 0 t :=
    (continuousOn_heat_apply_pair p (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      (fun s (hs : s ∈ Icc 0 t) => mul_nonneg he.1 (sub_nonneg.mpr hs.2))
      (hG_c.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  have hi2 : IntervalIntegrable (fun s => e * ip.L_G_e * (‖Q (u s)‖ + ‖Q (v s)‖)) volume 0 t :=
    (continuousOn_const.mul ((hQu_c.add hQv_c).mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  have hI_le : ‖∫ s in (0 : ℝ)..t, heat p (e * (t - s)) (e • Q (G p n e (u s) (v s)))‖ ≤
      e * ip.L_G_e * ∫ s in (0 : ℝ)..t, (‖Q (u s)‖ + ‖Q (v s)‖) := by
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht.1 hi1.norm hi2 fun s hs => by
      refine (norm_heat_le p (mul_nonneg he.1 (sub_nonneg.mpr hs.2)) _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg he.1]
      exact (mul_le_mul_of_nonneg_left (hQG s ⟨hs.1, hs.2.trans ht.2⟩) he.1).trans_eq (by ring)
  have hconv_le := fluct_v_conv_le ip n he hT ht hmu hmv hub hvb
  have hsplit_sum := intervalIntegral.integral_add
    (show IntervalIntegrable (fun s => ‖Q (u s)‖) volume 0 t from
      (hQu_c.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    (show IntervalIntegrable (fun s => ‖Q (v s)‖) volume 0 t from
      (hQv_c.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
  have h0 := norm_heat_le p (mul_nonneg he.1 (sub_nonneg.mpr ht.1)) (Q v₀)
  have htri := (norm_add_le _ _).trans (add_le_add h0 hI_le)
  rw [hsplit_sum] at htri
  have hmul_c := mul_le_mul_of_nonneg_left hconv_le (mul_nonneg he.1 hLG_pos.le)
  have halg : e * ip.L_G_e * ((‖Q u₀‖ / γ + ip.L_F_e / γ * ∫ s in (0 : ℝ)..t, ‖Q (v s)‖) + ∫ s in (0 : ℝ)..t, ‖Q (v s)‖) =
      (ip.L_G_e / γ) * e * ‖Q u₀‖ + e * K_v * ∫ s in (0 : ℝ)..t, ‖Q (v s)‖ := by
    have hK_eq : K_v = ip.L_G_e + ip.L_G_e * ip.L_F_e / γ := rfl
    rw [hK_eq]; ring
  have hmul_c' : e * ip.L_G_e * ((∫ s in (0 : ℝ)..t, ‖Q (u s)‖) + ∫ s in (0 : ℝ)..t, ‖Q (v s)‖) ≤
      e * ip.L_G_e * ((‖Q u₀‖ / γ + ip.L_F_e / γ * ∫ s in (0 : ℝ)..t, ‖Q (v s)‖) + ∫ s in (0 : ℝ)..t, ‖Q (v s)‖) := by
    rw [mul_add (e * ip.L_G_e), mul_add (e * ip.L_G_e)]
    exact add_le_add hmul_c le_rfl
  calc ‖heat p (e * (t - 0)) (Q v₀) + ∫ s in (0 : ℝ)..t, heat p (e * (t - s)) (e • Q (G p n e (u s) (v s)))‖
      ≤ ‖Q v₀‖ + e * ip.L_G_e * ((∫ s in (0 : ℝ)..t, ‖Q (u s)‖) + ∫ s in (0 : ℝ)..t, ‖Q (v s)‖) := htri
    _ ≤ ‖Q v₀‖ + e * ip.L_G_e * ((‖Q u₀‖ / γ + ip.L_F_e / γ * ∫ s in (0 : ℝ)..t, ‖Q (v s)‖) + ∫ s in (0 : ℝ)..t, ‖Q (v s)‖) :=
        add_le_add le_rfl hmul_c'
    _ = ‖Q v₀‖ + ((ip.L_G_e / γ) * e * ‖Q u₀‖ + e * K_v * ∫ s in (0 : ℝ)..t, ‖Q (v s)‖) := by rw [halg]
    _ = (‖Q v₀‖ + (ip.L_G_e / γ) * e * ‖Q u₀‖) + e * K_v * ∫ s in (0 : ℝ)..t, ‖Q (v s)‖ := by ring

/-- Equation (4.1): rank-uniform fluctuation bounds for coupled mild solutions. -/
theorem fluct_bounds {p : Model} (ip : IncomingParams p) (n : ℕ) {e T : ℝ}
    (he : e ∈ Icc 0 ip.e_safe) (hT : 0 ≤ T) (hTe : e * T ≤ 2 * ip.rp.b_max)
    {u₀ v₀ : X} {u v : ℝ → X}
    (hmu : mild p n 1 0 (Icc 0 T) u₀ (fun t => F p n e (u t) (v t)) u)
    (hmv : mild p n e 0 (Icc 0 T) v₀ (fun t => e • G p n e (u t) (v t)) v)
    (hub : ∀ t ∈ Icc 0 T, ‖u t‖ < ip.R_inc)
    (hvb : ∀ t ∈ Icc 0 T, ‖v t‖ < ip.R_inc) :
    let γ := μ p 1 / 2
    let K_v := ip.L_G_e + ip.L_G_e * ip.L_F_e / γ
    ∀ t ∈ Icc 0 T,
      ‖Q (u t)‖ ≤ Real.exp (-γ * t) * ‖Q u₀‖ +
        ip.L_F_e * ∫ s in (0 : ℝ)..t, Real.exp (-γ * (t - s)) * ‖Q (v s)‖ ∧
      ‖Q (v t)‖ ≤ Real.exp (K_v * (2 * ip.rp.b_max)) *
        (‖Q v₀‖ + (ip.L_G_e / γ) * e * ‖Q u₀‖) := by
  intro γ K_v
  have hL : 0 < p.L := ip.rp.fc.fb.hL
  have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
  have hγ : 0 < γ := by positivity
  have hLG_pos : 0 < ip.L_G_e := lt_of_lt_of_le one_pos ip.hL_G_e_ge
  have hLF_pos : 0 < ip.L_F_e := lt_of_lt_of_le one_pos ip.hL_F_e_ge
  have hKv_pos : 0 < K_v := by dsimp only [K_v]; positivity
  have hQv_c : ContinuousOn (fun s => ‖Q (v s)‖) (Icc 0 T) :=
    ((QCLM.continuous.comp_continuousOn hmv.2.1).norm).congr fun s _ => by simp [QCLM_eq_Q]
  intro t ht
  refine ⟨fluct_u_bound ip n he hT hmu hmv hub hvb t ht, ?_⟩
  by_cases he0 : e = 0
  · subst he0
    have h0 := fluct_v_raw ip n he hT ht hmu hmv hub hvb
    simp only [zero_mul, mul_zero, add_zero] at h0 ⊢
    exact h0.trans (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by have := ip.rp.hb_max_pos; positivity)))
  · have hep : 0 < e := lt_of_le_of_ne he.1 (Ne.symm he0)
    have hgr := gronwall_forcing_exp (u := fun s => ‖Q (v s)‖) (g := fun _ => (0 : ℝ))
      (A := ‖Q v₀‖ + (ip.L_G_e / γ) * e * ‖Q u₀‖) (K := e * K_v)
      hT (mul_pos hep hKv_pos) hQv_c continuousOn_const
      fun s hs => by
        simpa only [intervalIntegral.integral_zero, add_zero] using fluct_v_raw ip n he hT hs hmu hmv hub hvb
    have hv_t := hgr t ht
    simp only [mul_zero, intervalIntegral.integral_zero, add_zero, sub_zero] at hv_t
    exact hv_t.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by
        have h1 : e * (t - 0) ≤ 2 * ip.rp.b_max := by rw [sub_zero]; exact (mul_le_mul_of_nonneg_left ht.2 he.1).trans hTe
        have h2 := mul_le_mul_of_nonneg_left h1 hKv_pos.le
        linarith)) (by positivity))

/-! ### 3. Right derivative from Laplacian & two-sided strong velocity `V_slow` -/

private lemma tendsto_exp_slope (a : ℝ) :
    Tendsto (fun h : ℝ => h⁻¹ * (Real.exp (a * h) - 1)) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  have hhd : HasDerivAt (fun h : ℝ => Real.exp (a * h)) a 0 := by
    have hlin : HasDerivAt (fun h : ℝ => a * h) a 0 := by
      simpa [mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul a
    exact ((Real.hasDerivAt_exp (a * 0)).comp (0 : ℝ) hlin).congr_deriv (by simp)
  have hs := hasDerivAt_iff_tendsto_slope_zero.mp hhd
  have hs' : Tendsto (fun h : ℝ => h⁻¹ * (Real.exp (a * h) - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 a) :=
    hs.congr fun h => by simp [smul_eq_mul]
  exact hs'.mono_left (nhdsWithin_mono (0 : ℝ) fun _ (h : 0 < _) => ne_of_gt h)

private lemma heat_right_deriv_of_lap {p : Model} {d : ℝ} {y d_t : X}
    (hd : 0 < d) (hlap : lap p y d_t) :
    Tendsto (fun h : ℝ => h⁻¹ • (heat p (d * h) y - y)) (𝓝[>] 0) (𝓝 (d • d_t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdom : ∀ h : ℝ, 0 < h → ∀ j : ℕ,
      (h⁻¹ * (Real.exp (-μ p j * (d * h)) - 1) * y j - d * d_t j) ^ 2 ≤ (2 * d) ^ 2 * (d_t j) ^ 2 :=
    fun h hh j => by
      have hx_nn : 0 ≤ μ p j * (d * h) := mul_nonneg (mu_nonneg p j) (mul_pos hd hh).le
      have hlo : 1 - μ p j * (d * h) ≤ Real.exp (-μ p j * (d * h)) := by
        have := Real.add_one_le_exp (-μ p j * (d * h)); linarith
      have hhi : Real.exp (-μ p j * (d * h)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hfrac : h⁻¹ * (1 - Real.exp (-μ p j * (d * h))) ≤ μ p j * d := by
        have := mul_le_mul_of_nonneg_left (show 1 - Real.exp (-μ p j * (d * h)) ≤ μ p j * (d * h) by linarith)
          (inv_nonneg.mpr hh.le)
        rwa [show h⁻¹ * (μ p j * (d * h)) = μ p j * d by field_simp [hh.ne']] at this
      have hdt : μ p j * |y j| = |d_t j| := by
        have := congrArg abs (hlap j); rw [abs_mul, abs_neg, abs_of_nonneg (mu_nonneg p j)] at this; exact this.symm
      have h1 : |h⁻¹ * (Real.exp (-μ p j * (d * h)) - 1) * y j| ≤ d * |d_t j| := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hh), abs_of_nonpos (sub_nonpos.mpr hhi), neg_sub]
        calc h⁻¹ * (1 - Real.exp (-μ p j * (d * h))) * |y j|
            ≤ (μ p j * d) * |y j| := mul_le_mul_of_nonneg_right hfrac (abs_nonneg _)
          _ = d * (μ p j * |y j|) := by ring
          _ = d * |d_t j| := by rw [hdt]
      have htri : |h⁻¹ * (Real.exp (-μ p j * (d * h)) - 1) * y j - d * d_t j| ≤ 2 * d * |d_t j| := by
        calc _ ≤ |h⁻¹ * (Real.exp (-μ p j * (d * h)) - 1) * y j| + |d * d_t j| := abs_sub _ _
          _ ≤ d * |d_t j| + d * |d_t j| := add_le_add h1 (by rw [abs_mul, abs_of_pos hd])
          _ = 2 * d * |d_t j| := by ring
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) htri 2).trans_eq (by rw [mul_pow, sq_abs])
  have hterm_t : ∀ j : ℕ, Tendsto (fun h : ℝ =>
      (h⁻¹ * (Real.exp (-μ p j * (d * h)) - 1) * y j - d * d_t j) ^ 2) (𝓝[>] 0) (𝓝 0) := fun j => by
    have hslope : Tendsto (fun h : ℝ => h⁻¹ * (Real.exp (-μ p j * (d * h)) - 1)) (𝓝[>] 0) (𝓝 (-μ p j * d)) :=
      (tendsto_exp_slope (-μ p j * d)).congr fun h => by ring_nf
    have hlim : -μ p j * d * y j - d * d_t j = 0 := by rw [hlap j]; ring
    have hsq := ((hslope.mul_const (y j)).sub (tendsto_const_nhds (x := d * d_t j))).pow 2
    rwa [hlim, zero_pow two_ne_zero] at hsq
  have hsq : Tendsto (fun h : ℝ => ‖h⁻¹ • (heat p (d * h) y - y) - d • d_t‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have heq : ∀ᶠ h : ℝ in 𝓝[>] 0,
        ∑' j : ℕ, (h⁻¹ * (Real.exp (-μ p j * (d * h)) - 1) * y j - d * d_t j) ^ 2 =
        ‖h⁻¹ • (heat p (d * h) y - y) - d • d_t‖ ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      rw [norm_sq_eq_tsum]; refine tsum_congr fun j => ?_
      rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lp.coeFn_sub, Pi.sub_apply, heat_apply p (d * h) (mul_pos hd hh).le,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
    refine (Filter.tendsto_congr' (heq.mono fun _ h => h.symm)).mpr ?_
    have hsumm_g : Summable (fun j : ℕ => (2 * d) ^ 2 * (d_t j) ^ 2) := (summable_sq d_t).mul_left ((2 * d) ^ 2)
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_sum_nat_add (fun j : ℕ => (2 * d) ^ 2 * (d_t j) ^ 2)) (ε / 2) (half_pos hε)
    have htail : ∑' j : ℕ, (2 * d) ^ 2 * (d_t (j + N)) ^ 2 < ε / 2 := by
      have := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => by positivity)] at this; exact this
    have hfin_all : ∀ M : ℕ, Tendsto (fun h : ℝ => ∑ j ∈ Finset.range M,
        (h⁻¹ * (Real.exp (-μ p j * (d * h)) - 1) * y j - d * d_t j) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      intro M; induction M with
      | zero => simp
      | succ k ih =>
        have h := ih.add (hterm_t k); rw [add_zero] at h
        exact h.congr fun h0 => (Finset.sum_range_succ _ k).symm
    have hfin_t := hfin_all N
    obtain ⟨δ, hδ, hδb⟩ := Metric.tendsto_nhdsWithin_nhds.mp hfin_t (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun h (hh : 0 < h) hdist => ?_⟩
    have hsumm_f : Summable (fun j : ℕ => (h⁻¹ * (Real.exp (-μ p j * (d * h)) - 1) * y j - d * d_t j) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (hdom h hh) hsumm_g
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => sq_nonneg _), ← hsumm_f.sum_add_tsum_nat_add N]
    have h1 := hδb hh hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
    have h2 : ∑' j : ℕ, (h⁻¹ * (Real.exp (-μ p (j + N) * (d * h)) - 1) * y (j + N) - d * d_t (j + N)) ^ 2 ≤
        ∑' j : ℕ, (2 * d) ^ 2 * (d_t (j + N)) ^ 2 :=
      ((summable_nat_add_iff N).mpr hsumm_f).tsum_le_tsum (fun j => hdom h hh (j + N)) ((summable_nat_add_iff N).mpr hsumm_g)
    linarith
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt

private lemma duhamel_right_deriv {p : Model} {d s T t : ℝ} {b : ℝ → X}
    (hd : 0 < d) (ht : t ∈ Ico s T) (hb_c : ContinuousOn b (Icc s T)) :
    Tendsto (fun h : ℝ => h⁻¹ • ∫ r in t..(t + h), heat p (d * (t + h - r)) (b r))
      (𝓝[>] 0) (𝓝 (b t)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hb_c t ⟨ht.1, ht.2.le⟩) (ε / 4) (by positivity)
  have hcs : ContinuousWithinAt (fun τ : ℝ => heat p τ (b t)) (Ici 0) 0 :=
    continuousOn_heat_apply_pair p continuousOn_id (fun _ h => h) continuousOn_const 0 self_mem_Ici
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp hcs (ε / 4) (by positivity)
  refine ⟨min (T - t) (min δ₁ (δ₂ / d)), lt_min (sub_pos.mpr ht.2) (lt_min hδ₁ (div_pos hδ₂ hd)),
    fun h (hh : 0 < h) hdist => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hh] at hdist
  have hth : t + h ≤ T := by linarith [lt_of_lt_of_le hdist (min_le_left _ _)]
  have hhi : IntervalIntegrable (fun r => heat p (d * (t + h - r)) (b r)) volume t (t + h) :=
    (continuousOn_heat_apply_pair p (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      (fun r (hr : r ∈ Icc t (t + h)) => mul_nonneg hd.le (sub_nonneg.mpr hr.2))
      (hb_c.mono (Icc_subset_Icc ht.1 hth))).intervalIntegrable_of_Icc (by linarith)
  rw [dist_eq_norm, show h⁻¹ • (∫ r in t..(t + h), heat p (d * (t + h - r)) (b r)) - b t =
      h⁻¹ • ∫ r in t..(t + h), (heat p (d * (t + h - r)) (b r) - b t) by
    rw [intervalIntegral.integral_sub hhi intervalIntegrable_const, intervalIntegral.integral_const,
      show t + h - t = h by ring, smul_sub, smul_smul, inv_mul_cancel₀ hh.ne', one_smul],
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
  have hpt : ∀ r ∈ Icc t (t + h), ‖heat p (d * (t + h - r)) (b r) - b t‖ ≤ ε / 2 := fun r hr => by
    have hnn : 0 ≤ d * (t + h - r) := mul_nonneg hd.le (sub_nonneg.mpr hr.2)
    have h1 : ‖heat p (d * (t + h - r)) (b r) - heat p (d * (t + h - r)) (b t)‖ ≤ ε / 4 := by
      rw [← heatCLM_eq_heat p _ hnn, ← heatCLM_eq_heat p _ hnn, ← map_sub, heatCLM_eq_heat]
      refine (norm_heat_le p hnn _).trans ?_
      have hd1 := hb₁ ⟨ht.1.trans hr.1, hr.2.trans hth⟩ (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
        linarith [hr.2, lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _))])
      rw [dist_eq_norm] at hd1; exact hd1.le
    have h2 : ‖heat p (d * (t + h - r)) (b t) - b t‖ ≤ ε / 4 := by
      have hd2 := hb₂ hnn (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
        have hlt : h < δ₂ / d := lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _))
        calc d * (t + h - r) ≤ d * h := mul_le_mul_of_nonneg_left (by linarith [hr.1]) hd.le
          _ < d * (δ₂ / d) := mul_lt_mul_of_pos_left hlt hd
          _ = δ₂ := mul_div_cancel₀ _ hd.ne')
      rw [heat_zero, dist_eq_norm] at hd2; exact hd2.le
    have htri := norm_add_le (heat p (d * (t + h - r)) (b r) - heat p (d * (t + h - r)) (b t))
      (heat p (d * (t + h - r)) (b t) - b t)
    rw [sub_add_sub_cancel] at htri; linarith
  have hint_bd : ‖∫ r in t..(t + h), (heat p (d * (t + h - r)) (b r) - b t)‖ ≤ h * (ε / 2) :=
    (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans
      ((intervalIntegral.integral_mono_on (by linarith) (hhi.sub intervalIntegrable_const).norm
        intervalIntegrable_const hpt).trans_eq
        (by rw [intervalIntegral.integral_const, show t + h - t = h by ring, smul_eq_mul]))
  calc h⁻¹ * ‖∫ r in t..(t + h), (heat p (d * (t + h - r)) (b r) - b t)‖
      ≤ h⁻¹ * (h * (ε / 2)) := mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr hh.le)
    _ = ε / 2 := by field_simp [hh.ne']
    _ < ε := by linarith

lemma hasDerivWithinAt_right_of_lap {p : Model} {n : ℕ} {d s T t : ℝ} {y₀ : X} {b y : ℝ → X} {d_t : X}
    (hd : 0 < d) (ht : t ∈ Ico s T)
    (hm : mild p n d s (Icc s T) y₀ b y)
    (hlap : lap p (y t) d_t)
    (hb_c : ContinuousOn b (Icc s T)) :
    HasDerivWithinAt y (d • d_t + b t) (Ici t) t := by
  have hsum : Tendsto (fun h : ℝ => h⁻¹ • (heat p (d * h) (y t) - y t) + h⁻¹ • ∫ r in t..(t + h), heat p (d * (t + h - r)) (b r)) (𝓝[>] 0) (𝓝 (d • d_t + b t)) :=
    (heat_right_deriv_of_lap hd hlap).add (duhamel_right_deriv hd ht hb_c)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have heq_sl : ∀ᶠ h : ℝ in 𝓝[>] 0,
      slope y t (t + h) = h⁻¹ • (heat p (d * h) (y t) - y t) +
        h⁻¹ • ∫ r in t..(t + h), heat p (d * (t + h - r)) (b r) := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr ht.2)), self_mem_nhdsWithin]
      with h (hh_lt : h < T - t) (_hh_pos : 0 < h)
    have hr := (mild_restrict_right hd.le ht.1 ht.2.le hm).2.2 (t + h) ⟨by linarith, by linarith⟩
    rw [slope_def_module, add_sub_cancel_left, hr.2.2, show t + h - t = h by ring,
      show heat p (d * h) (y t) + (∫ r in t..(t + h), heat p (d * (t + h - r)) (b r)) - y t =
        (heat p (d * h) (y t) - y t) + ∫ r in t..(t + h), heat p (d * (t + h - r)) (b r) by abel,
      smul_add]
  have hsub : Tendsto (fun r : ℝ => r - t) (𝓝[>] t) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        have hc : Tendsto (fun r : ℝ => r - t) (𝓝 t) (𝓝 (t - t)) :=
          (continuous_id.sub (continuous_const (y := t))).continuousAt.tendsto
        rw [sub_self] at hc; exact hc.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with r (hr : t < r); exact sub_pos.mpr hr)
  rw [show Ici t \ {t} = Ioi t by ext r; simp [lt_iff_le_and_ne]]
  exact ((hsum.congr' (heq_sl.mono fun _ h => h.symm)).comp hsub).congr fun r => by simp [add_sub_cancel]

private lemma holder_extend_right {y : ℝ → X} {T s t C : ℝ}
    (_hs : 0 < s) (ht : t ∈ Ioc 0 T) (hyc : ContinuousOn y (Icc 0 T))
    (hbd : ∀ t₁ ∈ Ico s t, ∀ t₂ ∈ Ico s t, t₁ ≤ t₂ → ‖y t₂ - y t₁‖ ≤ C * Real.sqrt (t₂ - t₁)) :
    ∀ r ∈ Icc s t, ‖y r - y t‖ ≤ C * Real.sqrt (t - r) := fun r hr => by
  by_cases hrt : r = t
  · subst hrt; simp
  · have hlt : r < t := lt_of_le_of_ne hr.2 hrt
    have hmem : Icc 0 T ∈ 𝓝[<] t := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht.1), self_mem_nhdsWithin] with q hq1 hq2
      exact ⟨hq1.le, hq2.le.trans ht.2⟩
    have hyt : Tendsto y (𝓝[<] t) (𝓝 (y t)) :=
      (hyc t ⟨ht.1.le, ht.2⟩).tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem))
    have ht1 : Tendsto (fun q => ‖y q - y r‖) (𝓝[<] t) (𝓝 ‖y r - y t‖) := by
      rw [norm_sub_rev]
      exact continuous_norm.continuousAt.tendsto.comp (hyt.sub tendsto_const_nhds)
    have ht2 : Tendsto (fun q => C * Real.sqrt (q - r)) (𝓝[<] t) (𝓝 (C * Real.sqrt (t - r))) :=
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_id.sub (continuous_const (y := r))))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto ht1 ht2 ?_
    filter_upwards [Ioo_mem_nhdsLT hlt] with q hq
    exact hbd r ⟨hr.1, hlt⟩ q ⟨by linarith [hr.1, hq.1], hq.2⟩ hq.1.le

private lemma coupled_v_strong_finish {p : Model} {n : ℕ} {e T t : ℝ} {v₀ V_full : X} {u v : ℝ → X}
    (he : 0 < e) (ht : t ∈ Ioc 0 T)
    (hmv : mild p n e 0 (Icc 0 T) v₀ (fun r => e • G p n e (u r) (v r)) v)
    (hG_c_I : ContinuousOn (fun r => e • G p n e (u r) (v r)) (Icc 0 T))
    (hlap_full : lap p (v t) (e⁻¹ • (V_full - e • G p n e (u t) (v t))))
    (hleft_full : HasDerivWithinAt v V_full (Iic t) t) :
    ∃ V_slow : X,
      proj n V_slow = V_slow ∧
      lap p (v t) (V_slow - G p n e (u t) (v t)) ∧
      ‖invQCLM p V_slow‖ ≤ ‖v t‖ + ‖G p n e (u t) (v t)‖ ∧
      HasDerivWithinAt v (e • V_slow) (Iic t) t ∧
      (t < T → HasDerivAt v (e • V_slow) t) := by
  set V_slow := e⁻¹ • V_full
  have hlap_v : lap p (v t) (V_slow - G p n e (u t) (v t)) := fun j => by
    have h := hlap_full j
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_sub, Pi.sub_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [← h]; field_simp [he.ne']
  have hV_p : proj n V_slow = V_slow := by
    have hGp : proj n (G p n e (u t) (v t)) = G p n e (u t) (v t) := by
      ext j; simp only [G, proj_apply, lp.coeFn_add, Pi.add_apply, flat_apply, Q_apply]
      by_cases h : n = 0 ∨ j < n
      · simp [h]
      · have hj0 : j ≠ 0 := by rintro rfl; exact h (Or.inr (Nat.pos_of_ne_zero fun hn => h (Or.inl hn)))
        simp [h, hj0]
    have hvp : proj n (v t) = v t := (hmv.2.2 t ⟨ht.1.le, ht.2⟩).1
    ext j; simp only [proj_apply]
    by_cases h : n = 0 ∨ j < n
    · simp [h]
    · simp only [h, ↓reduceIte]
      have hG0 : G p n e (u t) (v t) j = 0 := by rw [← hGp, proj_apply, ite_eq_right h]
      have hv0 : v t j = 0 := by rw [← hvp, proj_apply, ite_eq_right h]
      have hl := hlap_v j; rw [lp.coeFn_sub, Pi.sub_apply, hG0, sub_zero, hv0, mul_zero] at hl
      exact hl.symm
  have hinv_bd : ‖invQCLM p V_slow‖ ≤ ‖v t‖ + ‖G p n e (u t) (v t)‖ := by
    have heq : invQCLM p V_slow = lapToNeg1 p (v t) + invQCLM p (G p n e (u t) (v t)) := by
      rw [← invQCLM_of_lap hlap_v, ← map_add, sub_add_cancel]
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (norm_lapToNeg1_le p _) (norm_invQCLM_le p _))
  have hleft : HasDerivWithinAt v (e • V_slow) (Iic t) t := by
    have : e • V_slow = V_full := by dsimp only [V_slow]; rw [smul_smul, mul_inv_cancel₀ he.ne', one_smul]
    rw [this]; exact hleft_full
  refine ⟨V_slow, hV_p, hlap_v, hinv_bd, hleft, fun hlt => ?_⟩
  have hright := hasDerivWithinAt_right_of_lap he ⟨ht.1.le, hlt⟩ hmv hlap_v hG_c_I
  have hrew : e • (V_slow - G p n e (u t) (v t)) + e • G p n e (u t) (v t) = e • V_slow := by
    rw [← smul_add, sub_add_cancel]
  rw [hrew] at hright
  have hu := hleft.union hright
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu

private lemma coupled_G_holder_half {p : Model} (ip : IncomingParams p) (n : ℕ) {e T t : ℝ}
    (he : 0 < e) (he_le : e ≤ ip.e_safe) (ht : t ∈ Ioc 0 T)
    {u₀ v₀ : X} {u v : ℝ → X}
    (hmu : mild p n 1 0 (Icc 0 T) u₀ (fun r => F p n e (u r) (v r)) u)
    (hmv : mild p n e 0 (Icc 0 T) v₀ (fun r => e • G p n e (u r) (v r)) v)
    (hub : ∀ r ∈ Icc 0 T, ‖u r‖ < ip.R_inc)
    (hvb : ∀ r ∈ Icc 0 T, ‖v r‖ < ip.R_inc)
    (hF_c_I : ContinuousOn (fun r => F p n e (u r) (v r)) (Icc 0 T))
    (hG0_c_I : ContinuousOn (fun r => G p n e (u r) (v r)) (Icc 0 T))
    (hG_c_I : ContinuousOn (fun r => e • G p n e (u r) (v r)) (Icc 0 T)) :
    ∃ C_b ≥ (0 : ℝ), ∀ r ∈ Icc (t / 2) t,
      ‖e • G p n e (u r) (v r) - e • G p n e (u t) (v t)‖ ≤ C_b * (t - r) ^ (1 / 2 : ℝ) := by
  have he_m : e ∈ Icc 0 ip.e_safe := ⟨he.le, he_le⟩
  have hLG_pos : 0 < ip.L_G_e := lt_of_lt_of_le one_pos ip.hL_G_e_ge
  obtain ⟨rG₀, _, hGmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, ht.1.le.trans ht.2⟩ hG0_c_I.norm
  obtain ⟨rF₀, _, hFmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, ht.1.le.trans ht.2⟩ hF_c_I.norm
  have hs_pos : 0 < t / 2 := by linarith [ht.1]
  have hst : t / 2 < t := by linarith [ht.1]
  have hsub_co : Ico 0 t ⊆ Icc 0 T := fun _ h => ⟨h.1, h.2.le.trans ht.2⟩
  obtain ⟨C_hu, hC_hu, hhu_bd⟩ := mild_holder_half one_pos hs_pos hst.le (norm_nonneg _)
    (mild_mono hmu hsub_co) (hF_c_I.mono hsub_co) (fun r hr => hFmax (hsub_co hr))
  have hG_bd_co : ∀ r ∈ Ico 0 t, ‖e • G p n e (u r) (v r)‖ ≤ e * ‖G p n e (u rG₀) (v rG₀)‖ := fun r hr => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos he]
    exact mul_le_mul_of_nonneg_left (hGmax (hsub_co hr)) he.le
  obtain ⟨C_hv, _, hhv_bd⟩ := mild_holder_half (M := e * ‖G p n e (u rG₀) (v rG₀)‖)
    he hs_pos hst.le (mul_nonneg he.le (norm_nonneg _))
    (mild_mono hmv hsub_co) (hG_c_I.mono hsub_co) hG_bd_co
  have hhu_t := holder_extend_right hs_pos ht hmu.2.1 hhu_bd
  have hhv_t := holder_extend_right hs_pos ht hmv.2.1 hhv_bd
  refine ⟨e * ip.L_G_e * max C_hu C_hv,
    mul_nonneg (mul_nonneg he.le hLG_pos.le) (le_trans hC_hu.le (le_max_left _ _)), fun r hr => ?_⟩
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos he, ← Real.sqrt_eq_rpow]
  have h1 := ip.hG_lip n e he_m _ _ _ _ (hub r ⟨by linarith [hr.1], hr.2.trans ht.2⟩)
    (hvb r ⟨by linarith [hr.1], hr.2.trans ht.2⟩) (hub t ⟨ht.1.le, ht.2⟩) (hvb t ⟨ht.1.le, ht.2⟩)
  have hm : max ‖u r - u t‖ ‖v r - v t‖ ≤ max C_hu C_hv * Real.sqrt (t - r) :=
    max_le ((hhu_t r hr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))
      ((hhv_t r hr).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))
  exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hm hLG_pos.le)) he.le).trans_eq (by ring)

/-- Strong velocity `V_slow t` for the slow component `v` of a coupled mild solution on `(0, T]`,
with `lap p (v t) (V_slow t - G^ε)` and uniform `‖invQCLM p (V_slow t)‖ ≤ ‖v t‖ + ‖G^ε‖`. -/
theorem coupled_v_strong_deriv {p : Model} (ip : IncomingParams p) (n : ℕ) {e T t : ℝ}
    (he : 0 < e) (he_le : e ≤ ip.e_safe) (ht : t ∈ Ioc 0 T)
    {u₀ v₀ : X} {u v : ℝ → X}
    (hmu : mild p n 1 0 (Icc 0 T) u₀ (fun r => F p n e (u r) (v r)) u)
    (hmv : mild p n e 0 (Icc 0 T) v₀ (fun r => e • G p n e (u r) (v r)) v)
    (hub : ∀ r ∈ Icc 0 T, ‖u r‖ < ip.R_inc)
    (hvb : ∀ r ∈ Icc 0 T, ‖v r‖ < ip.R_inc) :
    ∃ V_slow : X,
      proj n V_slow = V_slow ∧
      lap p (v t) (V_slow - G p n e (u t) (v t)) ∧
      ‖invQCLM p V_slow‖ ≤ ‖v t‖ + ‖G p n e (u t) (v t)‖ ∧
      HasDerivWithinAt v (e • V_slow) (Iic t) t ∧
      (t < T → HasDerivAt v (e • V_slow) t) := by
  have he_m : e ∈ Icc 0 ip.e_safe := ⟨he.le, he_le⟩
  have hLF_pos : 0 < ip.L_F_e := lt_of_lt_of_le one_pos ip.hL_F_e_ge
  have hLG_pos : 0 < ip.L_G_e := lt_of_lt_of_le one_pos ip.hL_G_e_ge
  have hF_c_I : ContinuousOn (fun r => F p n e (u r) (v r)) (Icc 0 T) :=
    continuousOn_of_lip2 (f := fun a b => F p n e a b) hLF_pos hmu.2.1 hmv.2.1 fun r hr s hs =>
      ip.hF_lip n e he_m _ _ _ _ (hub r hr) (hvb r hr) (hub s hs) (hvb s hs)
  have hG0_c_I : ContinuousOn (fun r => G p n e (u r) (v r)) (Icc 0 T) :=
    continuousOn_of_lip2 (f := fun a b => G p n e a b) hLG_pos hmu.2.1 hmv.2.1 fun r hr s hs =>
      ip.hG_lip n e he_m _ _ _ _ (hub r hr) (hvb r hr) (hub s hs) (hvb s hs)
  have hG_c_I : ContinuousOn (fun r => e • G p n e (u r) (v r)) (Icc 0 T) :=
    (continuous_const_smul e).comp_continuousOn hG0_c_I
  obtain ⟨C_b, hC_b, hG_h⟩ := coupled_G_holder_half ip n he he_le ht hmu hmv hub hvb hF_c_I hG0_c_I hG_c_I
  have hm_sub := mild_restrict_right he.le (by linarith [ht.1] : (0 : ℝ) ≤ t / 2)
    (by linarith [ht.1] : t / 2 ≤ t) (mild_mono hmv (Icc_subset_Icc_right ht.2))
  have hstrong : ∃ V_full : X,
      lap p (v t) (e⁻¹ • (V_full - e • G p n e (u t) (v t))) ∧
      HasDerivWithinAt v V_full (Iic t) t := by
    have h := mild_lap_and_deriv_of_holder (α := (1 / 2 : ℝ)) (C_h := C_b)
      he (by linarith [ht.1] : t / 2 < t) (by norm_num) (by norm_num) hC_b hm_sub
      (hG_c_I.mono (Icc_subset_Icc (by linarith [ht.1]) ht.2)) hG_h
    exact ⟨_, h.2.1, h.2.2⟩
  obtain ⟨V_full, hlap_s, hleft_s⟩ := hstrong
  exact coupled_v_strong_finish he ht hmv hG_c_I hlap_s hleft_s

end FoldExit.Incoming
