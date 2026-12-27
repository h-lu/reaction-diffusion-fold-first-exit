module

public import Solution.Incoming.LinearRecovery

@[expose] public section

/-! # Lower-branch bounds in terms of the reciprocal square root of height -/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {n : ℕ} {v w : X} {k : ℝ}

structure RootRegion (ip : IncomingParams p) (n : ℕ) (k : ℝ) (v : X) : Prop extends
    RootField ip n v where
  unit : 1 ≤ k
  height : (k⁻¹)^2 ≤ (buildChart ip.rp.fc n).height v

lemma RootRegion.pos (h : RootRegion ip n k v) : 0 < k := one_pos.trans_le h.unit

lemma RootRegion.positive (h : RootRegion ip n k v) : 0 < (buildChart ip.rp.fc n).height v :=
  (pow_pos (inv_pos.mpr h.pos) 2).trans_le h.height

lemma RootRegion.scale (h : RootRegion ip n k v) :
    0 < (k⁻¹)^2 ∧ (k⁻¹)^2 ≤ 1 ∧ (k⁻¹)^2/4 ≤ (buildChart ip.rp.fc n).height v := by
  have hk := h.pos
  exact ⟨by positivity,pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h.unit),
    (div_le_self (by positivity) (by norm_num)).trans h.height⟩

lemma RootRegion.du (h : RootRegion ip n k v) :
    ‖duNeg1 ip.rp.fc n v‖ ≤ lowerBoundCoeff ip*k := by
  obtain ⟨hr,h₁,hh⟩ := h.scale
  have hx := h.du_bound hr h₁ hh
  rwa [Real.sqrt_sq (inv_nonneg.mpr h.pos.le),div_inv_eq_mul] at hx

lemma RootRegion.R (h : RootRegion ip n k v) (A : OperatorWindow ip) :
    ‖incomingR ip.rp.fc n v‖ ≤ A.Rbound * k^2 := by
  obtain ⟨hr,h₁,hh⟩ := h.scale
  have hx := h.toRootField.Rbound A hr h₁ hh
  rwa [inv_pow,div_inv_eq_mul] at hx

lemma RootRegion.estimate (h : RootRegion ip n k v) {y f : X}
    (hp : proj n y = y) (hl : lap p y (f - lowerOp ip n v y)) :
    ‖y‖ ≤ invLinearBound ip.rp.fc * k * ‖f‖ := by
  obtain ⟨hr,h₁,hh⟩ := h.scale
  have hx := h.recover hr h₁ hh hp hl
  rwa [Real.sqrt_sq (inv_nonneg.mpr h.pos.le),div_inv_eq_mul] at hx

def rootLip (ip : IncomingParams p) :=
  (6/5:ℝ)*Real.sqrt (11/4)*(1+2*ip.rp.fc.fb.C_z)+1

def fieldLip (ip : IncomingParams p) := 5/4*rootLip ip + ip.rp.fc.fb.gp.C_v + 1

lemma rootLip_pos (ip : IncomingParams p) : 0 < rootLip ip := by
  have := ip.rp.fc.fb.hC_z_pos
  unfold rootLip
  positivity

lemma fieldLip_pos (ip : IncomingParams p) : 0 < fieldLip ip := by
  have := ip.rp.fc.fb.gp.hC_v_pos
  have := rootLip_pos ip
  unfold fieldLip
  positivity

lemma RootRegion.coordinates (h : RootRegion ip n k v) (h' : RootRegion ip n k w) :
    let g := buildChart ip.rp.fc n
    |g.low v-g.low w| + ‖v-w‖ ≤ rootLip ip * k * ‖v-w‖ := by
  intro g
  have hl := low_lipschitz_away ip.rp.fc n h.scale.1 h.lower h'.lower h.height h'.height
  rw [Real.sqrt_sq (inv_nonneg.mpr h.pos.le),div_inv_eq_mul] at hl
  unfold rootLip
  linarith only [hl,le_mul_of_one_le_left (norm_nonneg (v-w)) h.unit]

lemma RootField.graph_radius (h : RootField ip n v) : ‖v‖ < ip.rp.fc.fb.gp.R_g :=
  h.small.trans_le (ip.hR_inc_le_V.trans (ip.rp.hV_red_le_V0.trans
    (ip.rp.fc.fb.hV₀_le.trans ip.rp.fc.fb.gp.hV_le_R)))

lemma RootRegion.fields (h : RootRegion ip n k v) (h' : RootRegion ip n k w) :
    let g := buildChart ip.rp.fc n
    max ‖g.lower v-g.lower w‖ ‖v-w‖ ≤ fieldLip ip * k * ‖v-w‖ := by
  intro g
  have hc := h.coordinates h'
  have hm := chart_U_lip_mean ip n h.small (g.low v) (g.low w)
  dsimp only at hc hm
  have hv : ‖g.U (g.low w) v-g.lower w‖ ≤ ip.rp.fc.fb.gp.C_v*‖v-w‖ := by
    unfold Chart.lower Chart.U
    rw [add_sub_add_left_eq_sub]
    exact graphFluct_lipschitz_v _ _ n _ h.graph_radius h'.graph_radius
  have hv' := le_mul_of_one_le_left (norm_nonneg (v-w)) h.unit
  have h₁ : ‖g.lower v-g.lower w‖ ≤ (5/4:ℝ)*|g.low v-g.low w| + ip.rp.fc.fb.gp.C_v*‖v-w‖ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (g.U (g.low w) v) _).trans (add_le_add hm hv)
  have h₂ := mul_le_mul_of_nonneg_left hv' ip.rp.fc.fb.gp.hC_v_pos.le
  have h₃ := mul_nonneg (mul_nonneg (rootLip_pos ip).le h.pos.le) (norm_nonneg (v-w))
  unfold fieldLip
  refine max_le ?_ ?_
  · linarith only [h₁,h₂,hc,hv',norm_nonneg (v-w)]
  · linarith only [h₂,h₃,hv',mul_nonneg ip.rp.fc.fb.gp.hC_v_pos.le (norm_nonneg (v-w))]

end FoldExit.Incoming
