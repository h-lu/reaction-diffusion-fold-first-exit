module

public import Solution.Incoming.InverseVariation

@[expose] public section

/-! # Lipschitz constants for the data of the elliptic equation -/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {n : ℕ} {v w : X} {k : ℝ}

lemma RootRegion.joint_gap (h : RootRegion ip n k v) (h' : RootRegion ip n k w)
    {f : JointDomain → X} {M : ℝ} (hf : DerivativeBall f ip.R_inc M) (hM : 0 ≤ M) :
    let g := buildChart ip.rp.fc n
    ‖fderiv ℝ f (0,g.lower v,v)-fderiv ℝ f (0,g.lower w,w)‖ ≤
      M * fieldLip ip * k * ‖v-w‖ := by
  intro g
  refine (hf.lip _ _ (joint_zero_mem h.graph h.small) (joint_zero_mem h'.graph h'.small)).trans ?_
  have he : ‖((0:ℝ),g.lower v,v) - ((0:ℝ),g.lower w,w)‖ =
      max ‖g.lower v-g.lower w‖ ‖v-w‖ := by
    simp only [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero]
    exact max_eq_right (le_max_of_le_right (norm_nonneg _))
  rw [he]
  exact (mul_le_mul_of_nonneg_left (h.fields h') hM).trans_eq (by ring)

lemma RootRegion.parameter_gap (h : RootRegion ip n k v) (h' : RootRegion ip n k w)
    {f : JointDomain → X} {M : ℝ} (hf : DerivativeBall f ip.R_inc M) (hM : 0 ≤ M) :
    let g := buildChart ip.rp.fc n
    ‖deriv (fun e => f (e,g.lower v,v)) 0 - deriv (fun e => f (e,g.lower w,w)) 0‖ ≤
      M * fieldLip ip * k * ‖v-w‖ := by
  intro g
  rw [partial_parameter hf h.graph h.small,partial_parameter hf h'.graph h'.small,
    ← sub_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  simpa [Prod.norm_def] using h.joint_gap h' hf hM

lemma RootRegion.fast_gap (h : RootRegion ip n k v) (h' : RootRegion ip n k w)
    {f : JointDomain → X} {M : ℝ} (hf : DerivativeBall f ip.R_inc M) (hM : 0 ≤ M) (y : X) :
    let g := buildChart ip.rp.fc n
    ‖fderiv ℝ (fun x => f (0,x,v)) (g.lower v) y -
      fderiv ℝ (fun x => f (0,x,w)) (g.lower w) y‖ ≤
      M * fieldLip ip * k * ‖v-w‖ * ‖y‖ := by
  intro g
  rw [partial_fast hf h.graph h.small,partial_fast hf h'.graph h'.small,
    ← sub_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [show ‖((0:ℝ),y,(0:X))‖ = ‖y‖ by simp [Prod.norm_def]]
  exact mul_le_mul_of_nonneg_right (h.joint_gap h' hf hM) (norm_nonneg _)

def driftLip (ip : IncomingParams p) := 1 + ip.L_G_e * fieldLip ip

lemma driftLip_pos (ip : IncomingParams p) : 0 < driftLip ip :=
  add_pos one_pos (mul_pos (one_pos.trans_le ip.hL_G_e_ge) (fieldLip_pos ip))

lemma RootRegion.drift_gap (h : RootRegion ip n k v) (h' : RootRegion ip n k w) :
    ‖reducedDrift ip.rp.fc n v-reducedDrift ip.rp.fc n w‖ ≤ driftLip ip*k*‖v-w‖ := by
  have hh := (ip.hG_lip n 0 ⟨le_rfl,ip.he_safe_pos.le⟩
    _ _ _ _ h.graph h.small h'.graph h'.small).trans
      (mul_le_mul_of_nonneg_left (h.fields h') (zero_le_one.trans ip.hL_G_e_ge))
  unfold reducedDrift
  rw [add_sub_add_comm,← map_sub,← map_sub]
  refine (norm_add_le _ _).trans ((add_le_add (norm_lapToNeg1_le p _)
    ((norm_invQCLM_le _ _).trans hh)).trans ?_)
  unfold driftLip
  linarith only [le_mul_of_one_le_left (norm_nonneg (v-w)) h.unit]

def ellipticSource (ip : IncomingParams p) (n : ℕ) (v : X) :=
  duNeg1 ip.rp.fc n v (reducedDrift ip.rp.fc n v) -
    F₁ p n ((buildChart ip.rp.fc n).lower v) v

def OperatorWindow.ellipticLip (A : OperatorWindow ip) :=
  lowerBoundCoeff ip * driftLip ip + A.duLip * A.size + A.Fbound * fieldLip ip

lemma OperatorWindow.ellipticLip_nonneg (A : OperatorWindow ip) : 0 ≤ A.ellipticLip :=
  add_nonneg (add_nonneg (mul_nonneg (pole_coefficients ip).2.2 (driftLip_pos ip).le)
    (mul_nonneg A.duLip_nonneg A.positive.le)) (mul_nonneg A.hF.le (fieldLip_pos ip).le)

lemma RootRegion.rhs_gap (h : RootRegion ip n k v) (h' : RootRegion ip n k w)
    (A : OperatorWindow ip) :
    ‖ellipticSource ip n v - ellipticSource ip n w‖ ≤ A.ellipticLip * k^3 * ‖v-w‖ := by
  let D := duNeg1 ip.rp.fc n v
  let D' := duNeg1 ip.rp.fc n w
  let y := reducedDrift ip.rp.fc n v
  let z := reducedDrift ip.rp.fc n w
  have hk := h.pos
  have hc := (pole_coefficients ip).2.2
  have hd := driftLip_pos ip
  have ha := A.duLip_nonneg
  have hb := A.hF
  have hf := fieldLip_pos ip
  have h₁ := (D.le_opNorm _).trans (mul_le_mul h.du (h.drift_gap h') (norm_nonneg _)
    (by positivity))
  have h₂ := ((D-D').le_opNorm _).trans (mul_le_mul (h.du_lip h' A) (h'.bounds A).drift
    (norm_nonneg _) (by positivity))
  have h₃ := h.parameter_gap h' (A.fast n) hb.le
  unfold ellipticSource
  rw [sub_sub_sub_comm,show D y - D' z = D (y-z) + (D-D') z by
    rw [map_sub,sub_apply]; abel]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂))
    h₃).trans ?_)
  have h₄ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.unit (by decide : 2 ≤ 3))
      (show 0 ≤ lowerBoundCoeff ip * driftLip ip by positivity)) (norm_nonneg (v-w))
  have h₅ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show k ≤ k^3 by simpa using pow_le_pow_right₀ h.unit (by decide : 1 ≤ 3))
      (show 0 ≤ A.Fbound * fieldLip ip by positivity)) (norm_nonneg (v-w))
  unfold OperatorWindow.ellipticLip
  linarith only [h₄,h₅]

end FoldExit.Incoming
