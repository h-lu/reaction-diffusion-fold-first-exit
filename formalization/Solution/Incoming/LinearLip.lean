module

public import Statement
public import Solution.Spectral.Scale
public import Solution.Spectral.Bridge
public import Solution.Geometry.BanachScale
public import Solution.Geometry.Graph
public import Solution.Geometry.FoldBounds
public import Solution.Geometry.FoldChart
public import Solution.Geometry.Fold
public import Solution.Geometry.Reduced
public import Solution.Incoming.Elliptic
public import Solution.Incoming.LinearLower
import all Mathlib.Basic.Real.Basic

public section

/-! # Lipschitz Bounds for Elliptic Solvers and Slow Derivatives

Companion to `Solution.Incoming.LinearLower`:
- `linFix_sub_le`
- `opNorm_transOp_sub_le`
- `solveStableNeg1_lip`
- `duNeg1_lip_aux`
- `fderiv_low_lip`
- `norm_taylor_rem_of_fderiv_lip` (eq. 4.24)
-/

noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical ContDiff NNReal

namespace FoldExit.Incoming

open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

/-! ### 1. Operator Lipschitz bounds via `linFix_sub_le` -/

lemma linFix_sub_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A₁ A₂ : E →L[ℝ] E} (h₁ : ‖A₁‖ ≤ 1 / 2) (h₂ : ‖A₂‖ ≤ 1 / 2) (b₁ b₂ : E) :
    ‖linFix A₁ h₁ b₁ - linFix A₂ h₂ b₂‖ ≤
      2 * (‖A₁ - A₂‖ * (2 * ‖b₂‖) + ‖b₁ - b₂‖) := by
  set x₁ := linFix A₁ h₁ b₁
  set x₂ := linFix A₂ h₂ b₂
  have hres : (x₁ - x₂) - A₁ (x₁ - x₂) = (A₁ - A₂) x₂ + (b₁ - b₂) := by
    have e1 : x₁ = A₁ x₁ + b₁ := linFix_eq A₁ h₁ b₁
    have e2 : x₂ = A₂ x₂ + b₂ := linFix_eq A₂ h₂ b₂
    have ha : A₁ (x₁ - x₂) = A₁ x₁ - A₁ x₂ := map_sub A₁ x₁ x₂
    have hs : (A₁ - A₂) x₂ = A₁ x₂ - A₂ x₂ := rfl
    rw [ha, hs]
    calc x₁ - x₂ - (A₁ x₁ - A₁ x₂)
        = (A₁ x₁ + b₁) - (A₂ x₂ + b₂) - (A₁ x₁ - A₁ x₂) := by rw [← e1, ← e2]
      _ = A₁ x₂ - A₂ x₂ + (b₁ - b₂) := by abel
  refine (norm_le_two_mul_of_sub_le h₁ hres).trans ?_
  gcongr
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact ((A₁ - A₂).le_opNorm x₂).trans
    (mul_le_mul_of_nonneg_left (norm_linFix_le A₂ h₂ b₂) (norm_nonneg _))

lemma opNorm_transOp_sub_le {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {a₁ a₂ : ℝ} {v₁ v₂ : X} :
    ‖transOp p hL gp n a₁ v₁ - transOp p hL gp n a₂ v₂‖ ≤
      ‖deriv (fun b => graphU p hL gp n b v₁) a₁ -
        deriv (fun b => graphU p hL gp n b v₂) a₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  have heq : (transOp p hL gp n a₁ v₁ - transOp p hL gp n a₂ v₂) y =
      -(avg y) • (deriv (fun b => graphU p hL gp n b v₁) a₁ -
        deriv (fun b => graphU p hL gp n b v₂) a₂) := by
    simp only [transOp, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply]
    have havg : avgCLM y = avg y := rfl
    rw [havg]; module
  rw [heq, norm_smul, Real.norm_eq_abs, abs_neg]
  have h1 : |avg y| ≤ ‖y‖ := lp.norm_apply_le_norm (by simp) y 0
  calc |avg y| * ‖deriv (fun b => graphU p hL gp n b v₁) a₁ -
          deriv (fun b => graphU p hL gp n b v₂) a₂‖
      ≤ ‖y‖ * ‖deriv (fun b => graphU p hL gp n b v₁) a₁ -
          deriv (fun b => graphU p hL gp n b v₂) a₂‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖deriv (fun b => graphU p hL gp n b v₁) a₁ -
          deriv (fun b => graphU p hL gp n b v₂) a₂‖ * ‖y‖ := mul_comm _ _

lemma solveStableNeg1_lip {p : Model} (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    {a₁ a₂ : ℝ} {v₁ v₂ ξ₁ ξ₂ : X}
    (ha₁ : |a₁| < gp.A_g) (hv₁ : ‖v₁‖ < gp.V_g)
    (ha₂ : |a₂| < gp.A_g) (hv₂ : ‖v₂‖ < gp.V_g) :
    let Fu₁ := fderiv ℝ (fun u' => F p n 0 u' v₁) (graphU p hL gp n a₁ v₁)
    let Fu₂ := fderiv ℝ (fun u' => F p n 0 u' v₂) (graphU p hL gp n a₂ v₂)
    let Ua₁ := deriv (fun b => graphU p hL gp n b v₁) a₁
    let Ua₂ := deriv (fun b => graphU p hL gp n b v₂) a₂
    let C_s := 2 * (1 + (9 / 4) * (μ p 1)⁻¹)
    ‖solveStableNeg1 hL gp n a₁ v₁ ξ₁ - solveStableNeg1 hL gp n a₂ v₂ ξ₂‖ ≤
      2 * (μ p 1)⁻¹ * ((9 / 4) * ‖Fu₁ - Fu₂‖ + (gp.C₁ * gp.R_g) * ‖Ua₁ - Ua₂‖) * (C_s * ‖ξ₂‖) +
      2 * (1 + (9 / 4) * (μ p 1)⁻¹) * ‖ξ₁ - ξ₂‖ +
      2 * (μ p 1)⁻¹ * ‖ξ₂‖ * ‖Ua₁ - Ua₂‖ := by
  intro Fu₁ Fu₂ Ua₁ Ua₂ C_s
  have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
  have hv₁R : ‖v₁‖ < gp.R_g := lt_of_lt_of_le hv₁ gp.hV_le_R
  have hv₂R : ‖v₂‖ < gp.R_g := lt_of_lt_of_le hv₂ gp.hV_le_R
  let T₁ := transOp p hL gp n a₁ v₁
  let T₂ := transOp p hL gp n a₂ v₂
  let A₁ := -((negLapInv p hL).comp (T₁.comp Fu₁))
  let A₂ := -((negLapInv p hL).comp (T₂.comp Fu₂))
  let rhs₁ := -negLapInvNeg1 p hL (proj n ξ₁) + (inner ℝ ξ₁ (flat 1)) • negLapInv p hL Ua₁
  let rhs₂ := -negLapInvNeg1 p hL (proj n ξ₂) + (inner ℝ ξ₂ (flat 1)) • negLapInv p hL Ua₂
  have hA₁ : ‖A₁‖ ≤ 1 / 2 := by dsimp only [A₁]; rw [norm_neg]; exact norm_stableContr_le hL gp n ha₁ hv₁
  have hA₂ : ‖A₂‖ ≤ 1 / 2 := by dsimp only [A₂]; rw [norm_neg]; exact norm_stableContr_le hL gp n ha₂ hv₂
  have hT₁_le : ‖T₁‖ ≤ 9 / 4 := norm_transOp_le hL gp n a₁ hv₁R
  have hFu₂_le : ‖Fu₂‖ ≤ gp.C₁ * gp.R_g := norm_fderiv_F_u_le_graph hL gp n ha₂ hv₂
  have hs₁ : solveStableNeg1 hL gp n a₁ v₁ ξ₁ = linFix A₁ hA₁ rhs₁ := by
    change (if h : ‖A₁‖ ≤ 1 / 2 then linFix A₁ h rhs₁ else 0) = linFix A₁ hA₁ rhs₁
    rw [dite_eq_left hA₁]
  have hs₂ : solveStableNeg1 hL gp n a₂ v₂ ξ₂ = linFix A₂ hA₂ rhs₂ := by
    change (if h : ‖A₂‖ ≤ 1 / 2 then linFix A₂ h rhs₂ else 0) = linFix A₂ hA₂ rhs₂
    rw [dite_eq_left hA₂]
  rw [hs₁, hs₂]
  have hrhs₂_bd : 2 * ‖rhs₂‖ ≤ C_s * ‖ξ₂‖ := by
    have hdU := norm_deriv_graphU_a_le hL gp n a₂ hv₂R
    have h1 : ‖-negLapInvNeg1 p hL (proj n ξ₂)‖ ≤ (1 + (μ p 1)⁻¹) * ‖ξ₂‖ := by
      rw [norm_neg]
      exact ((negLapInvNeg1 p hL).le_opNorm _).trans
        (mul_le_mul (norm_negLapInvNeg1_le hL) (norm_proj_le n ξ₂) (norm_nonneg _) (by positivity))
    have h2 : ‖(inner ℝ ξ₂ (flat 1)) • negLapInv p hL Ua₂‖ ≤ (5 / 4) * (μ p 1)⁻¹ * ‖ξ₂‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hi : |inner ℝ ξ₂ (flat 1)| ≤ ‖ξ₂‖ :=
        (abs_real_inner_le_norm _ _).trans_eq (by rw [Spectral.norm_flat, abs_one, mul_one])
      have hnl : ‖negLapInv p hL Ua₂‖ ≤ (μ p 1)⁻¹ * (5 / 4) :=
        ((negLapInv p hL).le_opNorm _).trans
          (mul_le_mul (norm_negLapInv_le hL) hdU (norm_nonneg _) (by positivity))
      exact (mul_le_mul hi hnl (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
    have hsum := (norm_add_le _ _).trans (add_le_add h1 h2)
    dsimp only [C_s]; linarith
  have hA_sub : ‖A₁ - A₂‖ ≤ (μ p 1)⁻¹ * ((9 / 4) * ‖Fu₁ - Fu₂‖ + (gp.C₁ * gp.R_g) * ‖Ua₁ - Ua₂‖) := by
    have hrew : A₁ - A₂ = -((negLapInv p hL).comp (T₁.comp (Fu₁ - Fu₂) + (T₁ - T₂).comp Fu₂)) := by
      refine ContinuousLinearMap.ext fun y => ?_
      change -(negLapInv p hL (T₁ (Fu₁ y))) - -(negLapInv p hL (T₂ (Fu₂ y))) =
        -(negLapInv p hL (T₁ (Fu₁ y - Fu₂ y) + (T₁ - T₂) (Fu₂ y)))
      have harg : T₁ (Fu₁ y) - T₂ (Fu₂ y) = T₁ (Fu₁ y - Fu₂ y) + (T₁ - T₂) (Fu₂ y) := by
        rw [map_sub, sub_apply]; abel
      rw [← harg, map_sub]; abel
    rw [hrew, norm_neg]
    calc ‖(negLapInv p hL).comp (T₁.comp (Fu₁ - Fu₂) + (T₁ - T₂).comp Fu₂)‖
        ≤ ‖negLapInv p hL‖ * ‖T₁.comp (Fu₁ - Fu₂) + (T₁ - T₂).comp Fu₂‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (μ p 1)⁻¹ * (‖T₁‖ * ‖Fu₁ - Fu₂‖ + ‖T₁ - T₂‖ * ‖Fu₂‖) :=
          mul_le_mul (norm_negLapInv_le hL)
            ((norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
              (ContinuousLinearMap.opNorm_comp_le _ _)))
            (norm_nonneg _) (by positivity)
      _ ≤ (μ p 1)⁻¹ * ((9 / 4) * ‖Fu₁ - Fu₂‖ + ‖Ua₁ - Ua₂‖ * (gp.C₁ * gp.R_g)) := by
          gcongr; exact opNorm_transOp_sub_le hL gp n
      _ = _ := by ring
  have hrhs_sub : ‖rhs₁ - rhs₂‖ ≤ (1 + (9 / 4) * (μ p 1)⁻¹) * ‖ξ₁ - ξ₂‖ +
      (μ p 1)⁻¹ * ‖ξ₂‖ * ‖Ua₁ - Ua₂‖ := by
    have hrew : rhs₁ - rhs₂ =
        -negLapInvNeg1 p hL (proj n (ξ₁ - ξ₂)) +
        (inner ℝ (ξ₁ - ξ₂) (flat 1)) • negLapInv p hL Ua₁ +
        (inner ℝ ξ₂ (flat 1)) • negLapInv p hL (Ua₁ - Ua₂) := by
      dsimp only [rhs₁, rhs₂]
      have hp : proj n (ξ₁ - ξ₂) = proj n ξ₁ - proj n ξ₂ := by
        rw [← projCLM_eq_proj, map_sub, projCLM_eq_proj, projCLM_eq_proj]
      rw [hp, map_sub, inner_sub_left, sub_smul, map_sub, smul_sub]
      abel
    rw [hrew]
    have h1 : ‖-negLapInvNeg1 p hL (proj n (ξ₁ - ξ₂))‖ ≤ (1 + (μ p 1)⁻¹) * ‖ξ₁ - ξ₂‖ := by
      rw [norm_neg]
      exact ((negLapInvNeg1 p hL).le_opNorm _).trans
        (mul_le_mul (norm_negLapInvNeg1_le hL) (norm_proj_le n _) (norm_nonneg _) (by positivity))
    have h2 : ‖(inner ℝ (ξ₁ - ξ₂) (flat 1)) • negLapInv p hL Ua₁‖ ≤
        (5 / 4) * (μ p 1)⁻¹ * ‖ξ₁ - ξ₂‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hi : |inner ℝ (ξ₁ - ξ₂) (flat 1)| ≤ ‖ξ₁ - ξ₂‖ :=
        (abs_real_inner_le_norm _ _).trans_eq (by rw [Spectral.norm_flat, abs_one, mul_one])
      have hnl : ‖negLapInv p hL Ua₁‖ ≤ (μ p 1)⁻¹ * (5 / 4) :=
        ((negLapInv p hL).le_opNorm _).trans
          (mul_le_mul (norm_negLapInv_le hL) (norm_deriv_graphU_a_le hL gp n a₁ hv₁R) (norm_nonneg _) (by positivity))
      exact (mul_le_mul hi hnl (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
    have h3 : ‖(inner ℝ ξ₂ (flat 1)) • negLapInv p hL (Ua₁ - Ua₂)‖ ≤
        (μ p 1)⁻¹ * ‖ξ₂‖ * ‖Ua₁ - Ua₂‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hi : |inner ℝ ξ₂ (flat 1)| ≤ ‖ξ₂‖ :=
        (abs_real_inner_le_norm _ _).trans_eq (by rw [Spectral.norm_flat, abs_one, mul_one])
      have hnl : ‖negLapInv p hL (Ua₁ - Ua₂)‖ ≤ (μ p 1)⁻¹ * ‖Ua₁ - Ua₂‖ :=
        ((negLapInv p hL).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (norm_negLapInv_le hL) (norm_nonneg _))
      exact (mul_le_mul hi hnl (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
  have hmain := linFix_sub_le hA₁ hA₂ rhs₁ rhs₂
  calc ‖linFix A₁ hA₁ rhs₁ - linFix A₂ hA₂ rhs₂‖
      ≤ 2 * (‖A₁ - A₂‖ * (2 * ‖rhs₂‖) + ‖rhs₁ - rhs₂‖) := hmain
    _ ≤ 2 * (((μ p 1)⁻¹ * ((9 / 4) * ‖Fu₁ - Fu₂‖ + (gp.C₁ * gp.R_g) * ‖Ua₁ - Ua₂‖)) * (C_s * ‖ξ₂‖) +
        ((1 + (9 / 4) * (μ p 1)⁻¹) * ‖ξ₁ - ξ₂‖ + (μ p 1)⁻¹ * ‖ξ₂‖ * ‖Ua₁ - Ua₂‖)) := by
        have hC₁R_nn : 0 ≤ gp.C₁ * gp.R_g := mul_nonneg gp.hC₁_pos.le gp.hR_pos.le
        gcongr
    _ = _ := by ring

lemma duNeg1_lip_aux {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {v₁ v₂ : X} {M_fv : ℝ}
    (h₁ : onLower p n (buildChart fc n) v₁) (h₂ : onLower p n (buildChart fc n) v₂)
    (hh₁ : 0 < (buildChart fc n).height v₁) (hh₂ : 0 < (buildChart fc n).height v₂)
    (hM_fv : 0 ≤ M_fv)
    (hFv₁ : ‖graphFv p fc.fb.hL fc.fb.gp n ((buildChart fc n).low v₁) v₁‖ ≤ M_fv)
    (hFv₂ : ‖graphFv p fc.fb.hL fc.fb.gp n ((buildChart fc n).low v₂) v₂‖ ≤ M_fv) :
    let hL := fc.fb.hL
    let gp := fc.fb.gp
    let g := buildChart fc n
    let a₁ := g.low v₁; let a₂ := g.low v₂
    let Ua₁ := deriv (fun b => g.U b v₁) a₁; let Ua₂ := deriv (fun b => g.U b v₂) a₂
    let Aa₁ := deriv (fun b => speed p n g b v₁) a₁; let Aa₂ := deriv (fun b => speed p n g b v₂) a₂
    let Fu₁ := fderiv ℝ (fun u' => F p n 0 u' v₁) (g.U a₁ v₁)
    let Fu₂ := fderiv ℝ (fun u' => F p n 0 u' v₂) (g.U a₂ v₂)
    let fv₁ := graphFv p hL gp n a₁ v₁; let fv₂ := graphFv p hL gp n a₂ v₂
    let C_s := 2 * (1 + (9 / 4) * (μ p 1)⁻¹)
    let C_m := ‖mulXCLM p hL‖
    let c_A := (5 / 12 : ℝ) * Real.sqrt (4 / 11)
    let h_lo := min (g.height v₁) (g.height v₂)
    ‖duNeg1 fc n v₁ - duNeg1 fc n v₂‖ ≤
      ((5 / 4 : ℝ) * ((gp.C₁ * gp.R_g * C_s + 1) * C_m * M_fv) / (c_A ^ 2 * h_lo)) * |Aa₁ - Aa₂| +
      ((gp.C₁ * gp.R_g * C_s + 1) * C_m * M_fv / (c_A * Real.sqrt h_lo)) * ‖Ua₁ - Ua₂‖ +
      (5 / 4 / (c_A * Real.sqrt h_lo) * (gp.C₁ * gp.R_g) + 1) *
        (2 * (μ p 1)⁻¹ * ((9 / 4) * ‖Fu₁ - Fu₂‖ + (gp.C₁ * gp.R_g) * ‖Ua₁ - Ua₂‖) * (C_s * C_m * M_fv) +
         2 * (1 + (9 / 4) * (μ p 1)⁻¹) * C_m * ‖fv₁ - fv₂‖ +
         2 * (μ p 1)⁻¹ * C_m * M_fv * ‖Ua₁ - Ua₂‖) +
      (5 / 4 / (c_A * Real.sqrt h_lo)) * (‖Fu₁ - Fu₂‖ * (C_s * C_m * M_fv) + C_m * ‖fv₁ - fv₂‖) := by
  intro hL gp g a₁ a₂ Ua₁ Ua₂ Aa₁ Aa₂ Fu₁ Fu₂ fv₁ fv₂ C_s C_m c_A h_lo
  have hμ1 : 0 < μ p 1 := mu_pos hL one_pos
  have h1_a : |a₁| < fc.A_c := h₁.2.1
  have h2_a : |a₂| < fc.A_c := h₂.2.1
  have h1_v : ‖v₁‖ < fc.V_c := h₁.1.2.1
  have h2_v : ‖v₂‖ < fc.V_c := h₂.1.2.1
  have ha₁_0 : |a₁| < fc.fb.A₀ := by linarith [h1_a, fc.hA_eq, fc.fb.hA₀_pos]
  have ha₂_0 : |a₂| < fc.fb.A₀ := by linarith [h2_a, fc.hA_eq, fc.fb.hA₀_pos]
  have hv₁_0 : ‖v₁‖ < fc.fb.V₀ := by linarith [h1_v, fc.hV_eq, fc.fb.hV₀_pos]
  have hv₂_0 : ‖v₂‖ < fc.fb.V₀ := by linarith [h2_v, fc.hV_eq, fc.fb.hV₀_pos]
  have ha₁_gp : |a₁| < gp.A_g := lt_of_lt_of_le ha₁_0 fc.fb.hA₀_le
  have ha₂_gp : |a₂| < gp.A_g := lt_of_lt_of_le ha₂_0 fc.fb.hA₀_le
  have hv₁_gp : ‖v₁‖ < gp.V_g := lt_of_lt_of_le hv₁_0 fc.fb.hV₀_le
  have hv₂_gp : ‖v₂‖ < gp.V_g := lt_of_lt_of_le hv₂_0 fc.fb.hV₀_le
  have hv₁_R : ‖v₁‖ < gp.R_g := lt_of_lt_of_le hv₁_gp gp.hV_le_R
  have hv₂_R : ‖v₂‖ < gp.R_g := lt_of_lt_of_le hv₂_gp gp.hV_le_R
  have hh_lo_pos : 0 < h_lo := lt_min hh₁ hh₂
  have hsq_lo : 0 < Real.sqrt h_lo := Real.sqrt_pos.mpr hh_lo_pos
  have hcA_pos : 0 < c_A := by positivity
  have hAa₁_lo : c_A * Real.sqrt h_lo ≤ -Aa₁ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left _ _)) hcA_pos.le).trans
      (speed_deriv_a_lower_bounds fc n h₁).1
  have hAa₂_lo : c_A * Real.sqrt h_lo ≤ -Aa₂ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_right _ _)) hcA_pos.le).trans
      (speed_deriv_a_lower_bounds fc n h₂).1
  have hAa₁_pos : 0 < -Aa₁ := lt_of_lt_of_le (mul_pos hcA_pos hsq_lo) hAa₁_lo
  have hAa₂_pos : 0 < -Aa₂ := lt_of_lt_of_le (mul_pos hcA_pos hsq_lo) hAa₂_lo
  have hC_s_pos : 0 < C_s := by positivity
  have hC_m_nn : 0 ≤ C_m := norm_nonneg (mulXCLM p hL)
  have hC₁R_nn : 0 ≤ gp.C₁ * gp.R_g := mul_nonneg gp.hC₁_pos.le gp.hR_pos.le
  have hFu₁_bd : ‖Fu₁‖ ≤ gp.C₁ * gp.R_g := norm_fderiv_F_u_le_graph hL gp n ha₁_gp hv₁_gp
  have hUa₁_bd : ‖Ua₁‖ ≤ 5 / 4 := norm_deriv_graphU_a_le hL gp n a₁ hv₁_R
  have hinv_diff : |(-Aa₁⁻¹) - (-Aa₂⁻¹)| ≤ |Aa₁ - Aa₂| / (c_A ^ 2 * h_lo) := by
    have heq : (-Aa₁⁻¹) - (-Aa₂⁻¹) = (Aa₁ - Aa₂) / ((-Aa₁) * (-Aa₂)) := by
      have hne1 : Aa₁ ≠ 0 := by linarith
      have hne2 : Aa₂ ≠ 0 := by linarith
      field_simp [hne1, hne2]; ring
    rw [heq, abs_div, abs_of_pos (mul_pos hAa₁_pos hAa₂_pos)]
    have hden : c_A ^ 2 * h_lo ≤ (-Aa₁) * (-Aa₂) := by
      have hsq_eq : (c_A * Real.sqrt h_lo) * (c_A * Real.sqrt h_lo) = c_A ^ 2 * h_lo := by
        calc _ = c_A ^ 2 * (Real.sqrt h_lo * Real.sqrt h_lo) := by ring
          _ = c_A ^ 2 * h_lo := by rw [Real.mul_self_sqrt hh_lo_pos.le]
      rw [← hsq_eq]; exact mul_le_mul hAa₁_lo hAa₂_lo (by positivity) hAa₁_pos.le
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
  have hMfv_diff : ‖mulXNeg1CLM p hL n fv₁ - mulXNeg1CLM p hL n fv₂‖ ≤ C_m * ‖fv₁ - fv₂‖ := by
    have hsub : mulXNeg1CLM p hL n fv₁ - mulXNeg1CLM p hL n fv₂ = mulXNeg1CLM p hL n (fv₁ - fv₂) := by
      refine ContinuousLinearMap.ext fun ξ => ext_inner_right ℝ fun φ => ?_
      simp only [sub_apply, inner_sub_left, inner_sub_right, mulXNeg1CLM,
        ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply, map_sub]
    rw [hsub]; exact norm_mulXNeg1CLM_le p hL n (fv₁ - fv₂)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ?_
  set Mξ₁ := mulXNeg1CLM p hL n fv₁ ξ
  set Mξ₂ := mulXNeg1CLM p hL n fv₂ ξ
  set z₁ := solveStableNeg1CLM hL gp n a₁ v₁ Mξ₁
  set z₂ := solveStableNeg1CLM hL gp n a₂ v₂ Mξ₂
  set σ₁ := -Aa₁⁻¹ * (avg (Fu₁ z₁) + inner ℝ (flat 1) Mξ₁)
  set σ₂ := -Aa₂⁻¹ * (avg (Fu₂ z₂) + inner ℝ (flat 1) Mξ₂)
  have hMξ₂_bd : ‖Mξ₂‖ ≤ C_m * M_fv * ‖ξ‖ :=
    ((mulXNeg1CLM p hL n fv₂).le_opNorm ξ).trans
      (mul_le_mul_of_nonneg_right ((norm_mulXNeg1CLM_le p hL n fv₂).trans
        (mul_le_mul_of_nonneg_left hFv₂ hC_m_nn)) (norm_nonneg ξ))
  have hMξ_sub : ‖Mξ₁ - Mξ₂‖ ≤ C_m * ‖fv₁ - fv₂‖ * ‖ξ‖ :=
    ((mulXNeg1CLM p hL n fv₁ - mulXNeg1CLM p hL n fv₂).le_opNorm ξ).trans
      (mul_le_mul_of_nonneg_right hMfv_diff (norm_nonneg ξ))
  have hz₂_bd : ‖z₂‖ ≤ C_s * C_m * M_fv * ‖ξ‖ :=
    ((solveStableNeg1CLM hL gp n a₂ v₂).le_opNorm Mξ₂).trans
      ((mul_le_mul (norm_solveStableNeg1CLM_le hL gp n ha₂_gp hv₂_gp) hMξ₂_bd
        (norm_nonneg _) hC_s_pos.le).trans_eq (by ring))
  have hz_sub : ‖z₁ - z₂‖ ≤
      (2 * (μ p 1)⁻¹ * ((9 / 4) * ‖Fu₁ - Fu₂‖ + (gp.C₁ * gp.R_g) * ‖Ua₁ - Ua₂‖) * (C_s * C_m * M_fv) +
       2 * (1 + (9 / 4) * (μ p 1)⁻¹) * C_m * ‖fv₁ - fv₂‖ +
       2 * (μ p 1)⁻¹ * C_m * M_fv * ‖Ua₁ - Ua₂‖) * ‖ξ‖ := by
    dsimp only [z₁, z₂]
    rw [solveStableNeg1CLM_apply, solveStableNeg1CLM_apply]
    have h := solveStableNeg1_lip hL gp n ha₁_gp hv₁_gp ha₂_gp hv₂_gp (ξ₁ := Mξ₁) (ξ₂ := Mξ₂)
    dsimp only at h
    change ‖solveStableNeg1 hL gp n a₁ v₁ Mξ₁ - solveStableNeg1 hL gp n a₂ v₂ Mξ₂‖ ≤
      2 * (μ p 1)⁻¹ * ((9 / 4) * ‖Fu₁ - Fu₂‖ + (gp.C₁ * gp.R_g) * ‖Ua₁ - Ua₂‖) * (C_s * ‖Mξ₂‖) +
      2 * (1 + (9 / 4) * (μ p 1)⁻¹) * ‖Mξ₁ - Mξ₂‖ +
      2 * (μ p 1)⁻¹ * ‖Mξ₂‖ * ‖Ua₁ - Ua₂‖ at h
    have hA_nn : 0 ≤ 2 * (μ p 1)⁻¹ * ((9 / 4) * ‖Fu₁ - Fu₂‖ + (gp.C₁ * gp.R_g) * ‖Ua₁ - Ua₂‖) := by
      positivity
    have h1 : 2 * (μ p 1)⁻¹ * ((9 / 4) * ‖Fu₁ - Fu₂‖ + (gp.C₁ * gp.R_g) * ‖Ua₁ - Ua₂‖) * (C_s * ‖Mξ₂‖) ≤
        2 * (μ p 1)⁻¹ * ((9 / 4) * ‖Fu₁ - Fu₂‖ + (gp.C₁ * gp.R_g) * ‖Ua₁ - Ua₂‖) * (C_s * C_m * M_fv * ‖ξ‖) :=
      mul_le_mul_of_nonneg_left (by have := mul_le_mul_of_nonneg_left hMξ₂_bd hC_s_pos.le; linarith) hA_nn
    have h2 : 2 * (1 + (9 / 4) * (μ p 1)⁻¹) * ‖Mξ₁ - Mξ₂‖ ≤
        2 * (1 + (9 / 4) * (μ p 1)⁻¹) * (C_m * ‖fv₁ - fv₂‖ * ‖ξ‖) :=
      mul_le_mul_of_nonneg_left hMξ_sub (by positivity)
    have h3 : 2 * (μ p 1)⁻¹ * ‖Mξ₂‖ * ‖Ua₁ - Ua₂‖ ≤
        2 * (μ p 1)⁻¹ * (C_m * M_fv * ‖ξ‖) * ‖Ua₁ - Ua₂‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMξ₂_bd (by positivity)) (norm_nonneg _)
    linarith [h, h1, h2, h3]
  set N₂ := avg (Fu₂ z₂) + inner ℝ (flat 1) Mξ₂
  set N₁ := avg (Fu₁ z₁) + inner ℝ (flat 1) Mξ₁
  have hN₂_bd : |N₂| ≤ (gp.C₁ * gp.R_g * C_s + 1) * C_m * M_fv * ‖ξ‖ := by
    have hFu₂_bd : ‖Fu₂‖ ≤ gp.C₁ * gp.R_g := norm_fderiv_F_u_le_graph hL gp n ha₂_gp hv₂_gp
    have ha1 : |avg (Fu₂ z₂)| ≤ gp.C₁ * gp.R_g * C_s * C_m * M_fv * ‖ξ‖ :=
      (lp.norm_apply_le_norm (by simp) _ 0).trans
        ((Fu₂.le_opNorm z₂).trans ((mul_le_mul hFu₂_bd hz₂_bd (norm_nonneg _) hC₁R_nn).trans_eq (by ring)))
    have ha2 : |inner ℝ (flat 1) Mξ₂| ≤ C_m * M_fv * ‖ξ‖ :=
      (abs_real_inner_le_norm _ _).trans
        (by rw [Spectral.norm_flat, abs_one, one_mul]; exact hMξ₂_bd)
    exact (abs_add_le _ _).trans (by linarith)
  have hN_sub : |N₁ - N₂| ≤ gp.C₁ * gp.R_g * ‖z₁ - z₂‖ +
      (‖Fu₁ - Fu₂‖ * (C_s * C_m * M_fv) + C_m * ‖fv₁ - fv₂‖) * ‖ξ‖ := by
    have hrew : N₁ - N₂ = avg (Fu₁ (z₁ - z₂)) + avg ((Fu₁ - Fu₂) z₂) + inner ℝ (flat 1) (Mξ₁ - Mξ₂) := by
      dsimp only [N₁, N₂]; rw [inner_sub_right]
      have : avg (Fu₁ z₁) - avg (Fu₂ z₂) = avg (Fu₁ (z₁ - z₂)) + avg ((Fu₁ - Fu₂) z₂) := by
        change avgCLM (Fu₁ z₁) - avgCLM (Fu₂ z₂) = avgCLM (Fu₁ (z₁ - z₂)) + avgCLM ((Fu₁ - Fu₂) z₂)
        rw [← map_sub, ← map_add, map_sub]; congr 1; simp [sub_apply]
      linarith
    rw [hrew]
    have ha1 : |avg (Fu₁ (z₁ - z₂))| ≤ gp.C₁ * gp.R_g * ‖z₁ - z₂‖ :=
      (lp.norm_apply_le_norm (by simp) _ 0).trans
        ((Fu₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right hFu₁_bd (norm_nonneg _)))
    have ha2 : |avg ((Fu₁ - Fu₂) z₂)| ≤ ‖Fu₁ - Fu₂‖ * (C_s * C_m * M_fv) * ‖ξ‖ :=
      (lp.norm_apply_le_norm (by simp) _ 0).trans
        (((Fu₁ - Fu₂).le_opNorm z₂).trans
          ((mul_le_mul_of_nonneg_left hz₂_bd (norm_nonneg _)).trans_eq (by ring)))
    have ha3 : |inner ℝ (flat 1) (Mξ₁ - Mξ₂)| ≤ C_m * ‖fv₁ - fv₂‖ * ‖ξ‖ :=
      (abs_real_inner_le_norm _ _).trans
        (by rw [Spectral.norm_flat, abs_one, one_mul]; exact hMξ_sub)
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
  have hσ₂_bd : |σ₂| ≤ (gp.C₁ * gp.R_g * C_s + 1) * C_m * M_fv * ‖ξ‖ / (c_A * Real.sqrt h_lo) := by
    dsimp only [σ₂]; rw [abs_mul, show |-Aa₂⁻¹| = (-Aa₂)⁻¹ by
      rw [show -Aa₂⁻¹ = (-Aa₂)⁻¹ by ring, abs_of_pos (inv_pos.mpr hAa₂_pos)], div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ (mul_pos hcA_pos hsq_lo) hAa₂_lo) hN₂_bd (abs_nonneg _) (by positivity)
  have hσ_sub : |σ₁ - σ₂| ≤ |Aa₁ - Aa₂| / (c_A ^ 2 * h_lo) *
        ((gp.C₁ * gp.R_g * C_s + 1) * C_m * M_fv * ‖ξ‖) +
      |N₁ - N₂| / (c_A * Real.sqrt h_lo) := by
    have hrew : σ₁ - σ₂ = ((-Aa₁⁻¹) - (-Aa₂⁻¹)) * N₂ + (-Aa₁⁻¹) * (N₁ - N₂) := by
      dsimp only [σ₁, σ₂]; ring
    rw [hrew]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul hinv_diff hN₂_bd (abs_nonneg _) (by positivity)
    · rw [abs_mul, show |-Aa₁⁻¹| = (-Aa₁)⁻¹ by
        rw [show -Aa₁⁻¹ = (-Aa₁)⁻¹ by ring, abs_of_pos (inv_pos.mpr hAa₁_pos)], div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos hcA_pos hsq_lo) hAa₁_lo) (abs_nonneg _)
  have heval : (duNeg1 fc n v₁ - duNeg1 fc n v₂) ξ =
      (σ₁ - σ₂) • Ua₁ + σ₂ • (Ua₁ - Ua₂) + (z₁ - z₂) := by
    have he1 : duNeg1 fc n v₁ ξ = σ₁ • Ua₁ + z₁ := rfl
    have he2 : duNeg1 fc n v₂ ξ = σ₂ • Ua₂ + z₂ := rfl
    rw [sub_apply, he1, he2, sub_smul, smul_sub]; abel
  rw [heval]
  have htri : ‖(σ₁ - σ₂) • Ua₁ + σ₂ • (Ua₁ - Ua₂) + (z₁ - z₂)‖ ≤
      |σ₁ - σ₂| * (5 / 4) + |σ₂| * ‖Ua₁ - Ua₂‖ + ‖z₁ - z₂‖ := by
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    gcongr
  refine htri.trans ?_
  have hN_div : |N₁ - N₂| / (c_A * Real.sqrt h_lo) ≤
      (gp.C₁ * gp.R_g / (c_A * Real.sqrt h_lo)) * ‖z₁ - z₂‖ +
      (1 / (c_A * Real.sqrt h_lo)) * (‖Fu₁ - Fu₂‖ * (C_s * C_m * M_fv) + C_m * ‖fv₁ - fv₂‖) * ‖ξ‖ := by
    have := div_le_div_of_nonneg_right hN_sub (mul_pos hcA_pos hsq_lo).le
    calc _ ≤ (gp.C₁ * gp.R_g * ‖z₁ - z₂‖ +
            (‖Fu₁ - Fu₂‖ * (C_s * C_m * M_fv) + C_m * ‖fv₁ - fv₂‖) * ‖ξ‖) / (c_A * Real.sqrt h_lo) := this
      _ = _ := by ring
  have hcomb : |σ₁ - σ₂| * (5 / 4) + |σ₂| * ‖Ua₁ - Ua₂‖ + ‖z₁ - z₂‖ ≤
      ((5 / 4 : ℝ) * ((gp.C₁ * gp.R_g * C_s + 1) * C_m * M_fv) / (c_A ^ 2 * h_lo)) * |Aa₁ - Aa₂| * ‖ξ‖ +
      ((gp.C₁ * gp.R_g * C_s + 1) * C_m * M_fv / (c_A * Real.sqrt h_lo)) * ‖Ua₁ - Ua₂‖ * ‖ξ‖ +
      (5 / 4 / (c_A * Real.sqrt h_lo) * (gp.C₁ * gp.R_g) + 1) * ‖z₁ - z₂‖ +
      (5 / 4 / (c_A * Real.sqrt h_lo)) * (‖Fu₁ - Fu₂‖ * (C_s * C_m * M_fv) + C_m * ‖fv₁ - fv₂‖) * ‖ξ‖ := by
    have h1 := mul_le_mul_of_nonneg_right hσ_sub (by norm_num : (0 : ℝ) ≤ 5 / 4)
    have h2 := mul_le_mul_of_nonneg_right hN_div (by norm_num : (0 : ℝ) ≤ 5 / 4)
    have h3 := mul_le_mul_of_nonneg_right hσ₂_bd (norm_nonneg (Ua₁ - Ua₂))
    have he1 : |Aa₁ - Aa₂| / (c_A ^ 2 * h_lo) * ((gp.C₁ * gp.R_g * C_s + 1) * C_m * M_fv * ‖ξ‖) * (5 / 4) =
        ((5 / 4 : ℝ) * ((gp.C₁ * gp.R_g * C_s + 1) * C_m * M_fv) / (c_A ^ 2 * h_lo)) * |Aa₁ - Aa₂| * ‖ξ‖ := by ring
    have he2 : (gp.C₁ * gp.R_g * C_s + 1) * C_m * M_fv * ‖ξ‖ / (c_A * Real.sqrt h_lo) * ‖Ua₁ - Ua₂‖ =
        ((gp.C₁ * gp.R_g * C_s + 1) * C_m * M_fv / (c_A * Real.sqrt h_lo)) * ‖Ua₁ - Ua₂‖ * ‖ξ‖ := by ring
    have he3 : (gp.C₁ * gp.R_g / (c_A * Real.sqrt h_lo) * ‖z₁ - z₂‖ +
        1 / (c_A * Real.sqrt h_lo) * (‖Fu₁ - Fu₂‖ * (C_s * C_m * M_fv) + C_m * ‖fv₁ - fv₂‖) * ‖ξ‖) * (5 / 4) +
        ‖z₁ - z₂‖ =
        (5 / 4 / (c_A * Real.sqrt h_lo) * (gp.C₁ * gp.R_g) + 1) * ‖z₁ - z₂‖ +
        (5 / 4 / (c_A * Real.sqrt h_lo)) * (‖Fu₁ - Fu₂‖ * (C_s * C_m * M_fv) + C_m * ‖fv₁ - fv₂‖) * ‖ξ‖ := by ring
    rw [add_mul, he1] at h1
    rw [he2] at h3
    linarith [h1, h2, h3, he3]
  have hz_fac : 0 ≤ 5 / 4 / (c_A * Real.sqrt h_lo) * (gp.C₁ * gp.R_g) + 1 := by positivity
  have h4 := mul_le_mul_of_nonneg_left hz_sub hz_fac
  linarith

/-! ### 2. `fderiv_low_lip` and `norm_taylor_rem_of_fderiv_lip` (eq. 4.24) -/

lemma fderiv_low_lip {p : Model} (fc : FoldChartParams p) (n : ℕ)
    {v₁ v₂ : X} {M_Av : ℝ}
    (h₁ : onLower p n (buildChart fc n) v₁) (h₂ : onLower p n (buildChart fc n) v₂)
    (hh₁ : 0 < (buildChart fc n).height v₁) (hh₂ : 0 < (buildChart fc n).height v₂)
    (hM_Av : 0 ≤ M_Av)
    (hAv₂ : ‖fderiv ℝ (speed p n (buildChart fc n) ((buildChart fc n).low v₂)) v₂‖ ≤ M_Av) :
    let g := buildChart fc n
    let Aa₁ := deriv (fun b => speed p n g b v₁) (g.low v₁)
    let Aa₂ := deriv (fun b => speed p n g b v₂) (g.low v₂)
    let Av₁ := fderiv ℝ (speed p n g (g.low v₁)) v₁
    let Av₂ := fderiv ℝ (speed p n g (g.low v₂)) v₂
    let c_A := (5 / 12 : ℝ) * Real.sqrt (4 / 11)
    let h_lo := min (g.height v₁) (g.height v₂)
    ‖(fderiv ℝ g.low v₁ - fderiv ℝ g.low v₂).comp (projCLM n)‖ ≤
      M_Av / (c_A ^ 2 * h_lo) * |Aa₁ - Aa₂| + 1 / (c_A * Real.sqrt h_lo) * ‖Av₁ - Av₂‖ := by
  intro g Aa₁ Aa₂ Av₁ Av₂ c_A h_lo
  have hh_lo_pos : 0 < h_lo := lt_min hh₁ hh₂
  have hsq_lo : 0 < Real.sqrt h_lo := Real.sqrt_pos.mpr hh_lo_pos
  have hcA_pos : 0 < c_A := by positivity
  have hAa₁_lo : c_A * Real.sqrt h_lo ≤ -Aa₁ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left _ _)) hcA_pos.le).trans
      (speed_deriv_a_lower_bounds fc n h₁).1
  have hAa₂_lo : c_A * Real.sqrt h_lo ≤ -Aa₂ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_right _ _)) hcA_pos.le).trans
      (speed_deriv_a_lower_bounds fc n h₂).1
  have hAa₁_pos : 0 < -Aa₁ := lt_of_lt_of_le (mul_pos hcA_pos hsq_lo) hAa₁_lo
  have hAa₂_pos : 0 < -Aa₂ := lt_of_lt_of_le (mul_pos hcA_pos hsq_lo) hAa₂_lo
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  set hp := proj n h
  have hpp : proj n hp = hp := proj_idem n h
  have hhp_le : ‖hp‖ ≤ ‖h‖ := norm_proj_le n h
  rw [ContinuousLinearMap.comp_apply, projCLM_eq_proj, sub_apply,
    fderiv_low_eq fc n h₁ hh₁ hpp, fderiv_low_eq fc n h₂ hh₂ hpp]
  have hrew : -Av₁ hp / Aa₁ - -Av₂ hp / Aa₂ =
      (Aa₁ - Aa₂) / ((-Aa₁) * (-Aa₂)) * Av₂ hp + (Av₁ hp - Av₂ hp) / (-Aa₁) := by
    have hne1 : Aa₁ ≠ 0 := by linarith
    have hne2 : Aa₂ ≠ 0 := by linarith
    field_simp [hne1, hne2]; ring
  rw [Real.norm_eq_abs, hrew]
  have hden : c_A ^ 2 * h_lo ≤ (-Aa₁) * (-Aa₂) := by
    have : (c_A * Real.sqrt h_lo) * (c_A * Real.sqrt h_lo) = c_A ^ 2 * h_lo := by
      calc _ = c_A ^ 2 * (Real.sqrt h_lo * Real.sqrt h_lo) := by ring
        _ = c_A ^ 2 * h_lo := by rw [Real.mul_self_sqrt hh_lo_pos.le]
    rw [← this]; exact mul_le_mul hAa₁_lo hAa₂_lo (by positivity) hAa₁_pos.le
  have h1 : |(Aa₁ - Aa₂) / ((-Aa₁) * (-Aa₂)) * Av₂ hp| ≤
      M_Av / (c_A ^ 2 * h_lo) * |Aa₁ - Aa₂| * ‖h‖ := by
    rw [abs_mul, abs_div, abs_of_pos (mul_pos hAa₁_pos hAa₂_pos)]
    have ha : |Av₂ hp| ≤ M_Av * ‖h‖ :=
      (Av₂.le_opNorm hp).trans (mul_le_mul hAv₂ hhp_le (norm_nonneg _) hM_Av)
    calc _ ≤ (|Aa₁ - Aa₂| / (c_A ^ 2 * h_lo)) * (M_Av * ‖h‖) :=
          mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden) ha (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h2 : |(Av₁ hp - Av₂ hp) / (-Aa₁)| ≤ 1 / (c_A * Real.sqrt h_lo) * ‖Av₁ - Av₂‖ * ‖h‖ := by
    rw [abs_div, abs_of_pos hAa₁_pos]
    have ha : |Av₁ hp - Av₂ hp| ≤ ‖Av₁ - Av₂‖ * ‖h‖ :=
      ((Av₁ - Av₂).le_opNorm hp).trans (mul_le_mul_of_nonneg_left hhp_le (norm_nonneg _))
    calc _ ≤ (‖Av₁ - Av₂‖ * ‖h‖) / (c_A * Real.sqrt h_lo) :=
          (div_le_div_of_nonneg_right ha hAa₁_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity) (mul_pos hcA_pos hsq_lo) hAa₁_lo)
      _ = _ := by ring
  exact (abs_add_le _ _).trans (by linarith)

/-- Generic Taylor remainder bound along a segment: if `‖Df(x) - Df(v₁)‖ ≤ L * ‖x - v₁‖`,
then `‖f(v₂) - f(v₁) - Df(v₁)(v₂ - v₁)‖ ≤ L * ‖v₂ - v₁‖^2`. -/
lemma norm_taylor_rem_of_fderiv_lip {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {v₁ v₂ : E} {Df : E → E →L[ℝ] F} {L : ℝ}
    (hL : 0 ≤ L)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt f (Df (v₁ + t • (v₂ - v₁))) (v₁ + t • (v₂ - v₁)))
    (hlip : ∀ t ∈ Icc (0 : ℝ) 1, ‖Df (v₁ + t • (v₂ - v₁)) - Df v₁‖ ≤ L * (t * ‖v₂ - v₁‖)) :
    ‖f v₂ - f v₁ - Df v₁ (v₂ - v₁)‖ ≤ L * ‖v₂ - v₁‖ ^ 2 := by
  let φ : ℝ → F := fun t => f (v₁ + t • (v₂ - v₁)) - t • Df v₁ (v₂ - v₁)
  have hhd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt φ ((Df (v₁ + t • (v₂ - v₁)) - Df v₁) (v₂ - v₁)) (Icc 0 1) t := fun t ht => by
    have hline : HasDerivAt (fun s : ℝ => v₁ + s • (v₂ - v₁)) (v₂ - v₁) t := by
      have := ((hasDerivAt_id t).smul_const (v₂ - v₁)).const_add v₁
      simpa using this
    have h1 := (hd t ht).comp_hasDerivAt t hline
    have h2 : HasDerivAt (fun s : ℝ => s • Df v₁ (v₂ - v₁)) (Df v₁ (v₂ - v₁)) t := by
      simpa using (hasDerivAt_id t).smul_const (Df v₁ (v₂ - v₁))
    exact (h1.sub h2).hasDerivWithinAt
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(Df (v₁ + t • (v₂ - v₁)) - Df v₁) (v₂ - v₁)‖ ≤ L * ‖v₂ - v₁‖ ^ 2 := fun t ht =>
    ((Df _ - Df _).le_opNorm _).trans (by
      calc _ ≤ (L * (t * ‖v₂ - v₁‖)) * ‖v₂ - v₁‖ :=
            mul_le_mul_of_nonneg_right (hlip t ht) (norm_nonneg _)
        _ = t * (L * ‖v₂ - v₁‖ ^ 2) := by ring
        _ ≤ 1 * (L * ‖v₂ - v₁‖ ^ 2) :=
            mul_le_mul_of_nonneg_right ht.2 (by positivity)
        _ = _ := one_mul _)
  have hm := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hhd hbd (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have h0 : φ 0 = f v₁ := by simp [φ]
  have h1 : φ 1 = f v₂ - Df v₁ (v₂ - v₁) := by simp [φ]
  rw [h0, h1, show (1 : ℝ) - 0 = 1 by norm_num, norm_one, mul_one] at hm
  rwa [show f v₂ - Df v₁ (v₂ - v₁) - f v₁ = f v₂ - f v₁ - Df v₁ (v₂ - v₁) by abel] at hm

end FoldExit.Incoming
