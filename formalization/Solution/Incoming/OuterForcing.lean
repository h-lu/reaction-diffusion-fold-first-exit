module

public import Solution.Incoming.OuterBalance

@[expose] public section

/-! # Source and energy inequalities for the outer error -/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {B : Box} {n : ℕ}
    {v u Y V : X} {e r N : ℝ}

def forcingCost (A : OperatorWindow ip) (r e N : ℝ) :=
  A.Fbound * N^2 + e * (lowerBoundCoeff ip / Real.sqrt r * ((ip.C_Ge+ip.L_G_e)*N))

lemma forcingCost_nonneg (A : OperatorWindow ip) (r : ℝ) (he : 0 ≤ e) (hN : 0 ≤ N) :
    0 ≤ forcingCost A r e N := by
  have := A.hF
  have := (pole_coefficients ip).2.2
  have := ip.hC_Ge_pos
  have := zero_le_one.trans ip.hL_G_e_ge
  unfold forcingCost
  positivity

lemma RootField.departure_bound (h : RootField ip n v) (he : e ∈ Icc 0 ip.e_safe)
    (hu : ‖u‖ < ip.R_inc)
    (hN : max e ‖u-(buildChart ip.rp.fc n).lower v‖ ≤ N) :
    ‖departure ip n e u v‖ ≤ (ip.C_Ge+ip.L_G_e)*N := by
  rw [departure,add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (G p n 0 u v) _).trans (add_le_add
    ((ip.hG_e_lip n e he u v hu h.small).trans (mul_le_mul_of_nonneg_left
      (max_le_iff.mp hN).1 ip.hC_Ge_pos.le))
    ((graph_memory_norm ip n hu h.graph h.small).trans (mul_le_mul_of_nonneg_left
      (max_le_iff.mp hN).2 (zero_le_one.trans ip.hL_G_e_ge))))

lemma RootField.outer_forcing (h : RootField ip n v) (A : OperatorWindow ip)
    (hr : 0 < r) (hr1 : r ≤ 1) (hH : r/4 ≤ (buildChart ip.rp.fc n).height v)
    (he : e ∈ Icc 0 ip.e_safe) (he' : e < ip.R_inc) (hu : ‖u‖ < ip.R_inc)
    (hN : max e ‖u-(buildChart ip.rp.fc n).lower v‖ ≤ N) :
    let D := fderiv ℝ (buildChart ip.rp.fc n).lower v
    ‖fastResidual ip n e u v - e • D (departure ip n e u v)‖ ≤ forcingCost A r e N := by
  intro D
  have h₁ := reaction_remainder (A.fast n) A.hF.le
    (show |e| < ip.R_inc by rwa [abs_of_nonneg he.1]) hu h.graph h.small
  rw [abs_of_nonneg he.1] at h₁
  have h₂ := h.departure_bound he hu hN
  have hw := duNeg1_invQ_eq_fderiv_lower ip.rp.fc n h.lower
    ((by positivity : 0 < r/4).trans_le hH) (departure_project ip n e u v)
  have h₃ := h.du_bound hr hr1 hH
  have h₄ : 0 ≤ lowerBoundCoeff ip / Real.sqrt r :=
    div_nonneg (pole_coefficients ip).2.2 (Real.sqrt_nonneg _)
  refine (norm_sub_le _ _).trans (add_le_add
    (h₁.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_max_of_le_right (norm_nonneg _)) hN 2) A.hF.le)) ?_)
  unfold D
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg he.1,← hw]
  exact mul_le_mul_of_nonneg_left (((duNeg1 ip.rp.fc n v).le_opNorm _).trans
    (mul_le_mul h₃ ((norm_invQCLM_le _ _).trans h₂) (norm_nonneg _) h₄)) he.1

lemma RootField.outer_energy (h : RootField ip n v) (A : OperatorWindow ip)
    (hc : chartOK p n (buildChart ip.rp.fc n) B)
    (hr : 0 < r) (hr1 : r ≤ 1) (hH : r/4 ≤ (buildChart ip.rp.fc n).height v)
    (he : e ∈ Icc 0 ip.e_safe) (he' : e < ip.R_inc) (hu : ‖u‖ < ip.R_inc)
    (hN : max e ‖u-(buildChart ip.rp.fc n).lower v‖ ≤ N)
    (hp : proj n u = u)
    (hu' : lap p u (Y - F p n e u v)) (hv' : lap p v (V - G p n e u v)) :
    let D := fderiv ℝ (buildChart ip.rp.fc n).lower v
    let W := coefficients p (outerError ip n e u v)
    inner ℝ (coefficients p (Y - e • D V)) W ≤
      -(energyRate p * Real.sqrt r) * ‖W‖^2 + forcingCost A r e N * ‖W‖ := by
  intro D W
  obtain ⟨hw,d,hl,heq⟩ := h.balance hc ((by positivity : 0 < r/4).trans_le hH) hp hu' hv'
  have h₁ := h.coercivity hr hr1 hH hw hl
  have h₂ := h.outer_forcing A hr hr1 hH he he' hu hN
  have h₃ := (energy_le p _).trans h₂
  rw [← coefficients_norm] at h₃
  rw [heq,map_add,inner_add_left]
  exact add_le_add h₁ ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right h₃ (norm_nonneg _))))

end FoldExit.Incoming
