module

public import Solution.Incoming.FieldVariations

@[expose] public section

/-! # Lipschitz control of R₁ and K via the resolvent identity -/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {n : ℕ} {v w : X} {k : ℝ}

lemma RootRegion.elliptic (h : RootRegion ip n k v) (hv : ∃ d, lap p v d) :
    let y := incomingR ip.rp.fc n v
    proj n y = y ∧ lap p y (ellipticSource ip n v - lowerOp ip n v y) := by
  intro y
  let g := buildChart ip.rp.fc n
  obtain ⟨d,hd⟩ := hv
  let V := d + slow p n g v
  have hl : lap p v (V-slow p n g v) := by unfold V; rwa [add_sub_cancel_right]
  have hp := reduced_velocity_projected h.lower.1.1 hl
  have he : reducedDrift ip.rp.fc n v = invQCLM p V := by
    rw [reducedDrift,← invQCLM_of_lap hl,← map_add,sub_add_cancel]
  have hs := ip.hsafe_ball 0 ⟨le_rfl,ip.he_safe_pos.le⟩ _ _ h.graph h.small
  obtain ⟨_,hp',hl',_⟩ := incomingK_spec ip.rp.fc n h.lower h.positive hs hl
  rw [ellipticSource,he,duNeg1_invQ_eq_fderiv_lower _ n h.lower h.positive hp]
  exact ⟨hp',hl'⟩

def OperatorWindow.Rlip (A : OperatorWindow ip) :=
  invLinearBound ip.rp.fc * (A.ellipticLip + A.Fbound*fieldLip ip*A.Rbound)

def OperatorWindow.Klip (A : OperatorWindow ip) :=
  A.Gbound * (A.Rlip + fieldLip ip*A.Rbound + fieldLip ip)

lemma OperatorWindow.Rlip_nonneg (A : OperatorWindow ip) : 0 ≤ A.Rlip :=
  mul_nonneg (pole_coefficients ip).1 (add_nonneg A.ellipticLip_nonneg
    (mul_nonneg (mul_nonneg A.hF.le (fieldLip_pos ip).le) A.Rbound_nonneg))

lemma OperatorWindow.Klip_nonneg (A : OperatorWindow ip) : 0 ≤ A.Klip :=
  mul_nonneg A.hG.le (add_nonneg (add_nonneg A.Rlip_nonneg
    (mul_nonneg (fieldLip_pos ip).le A.Rbound_nonneg)) (fieldLip_pos ip).le)

private lemma resolvent_difference {Y Z f g : X} {U V : X →L[ℝ] X}
    (hy : lap p Y (f-U Y)) (hz : lap p Z (g-V Z)) :
    lap p (Y-Z) ((f-g-(U Z-V Z))-U (Y-Z)) := by
  rw [map_sub,show f-g-(U Z-V Z)-(U Y-U Z) = f-U Y-(g-V Z) by abel]
  exact lap_subtract hy hz

lemma RootRegion.R_lip (h : RootRegion ip n k v) (h' : RootRegion ip n k w)
    (A : OperatorWindow ip) (hv : ∃ d, lap p v d) (hw : ∃ d, lap p w d) :
    ‖incomingR ip.rp.fc n v-incomingR ip.rp.fc n w‖ ≤ A.Rlip * k^4 * ‖v-w‖ := by
  obtain ⟨hp,hl⟩ := h.elliptic hv
  obtain ⟨hp',hl'⟩ := h'.elliptic hw
  have he := h.estimate (projected_sub hp hp') (resolvent_difference hl hl')
  have hk := h.pos
  have hi := (pole_coefficients ip).1
  have hf := fieldLip_pos ip
  have hF := A.hF
  have ha := (h.fast_gap h' (A.fast n) A.hF.le (incomingR ip.rp.fc n w)).trans
    (mul_le_mul_of_nonneg_left (h'.R A) (by positivity))
  refine he.trans ((mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (h.rhs_gap h' A) ha)) (by positivity)).trans_eq ?_)
  unfold OperatorWindow.Rlip
  ring

lemma RootRegion.K_lip (h : RootRegion ip n k v) (h' : RootRegion ip n k w)
    (A : OperatorWindow ip) (hv : ∃ d, lap p v d) (hw : ∃ d, lap p w d) :
    ‖incomingK ip.rp.fc n v-incomingK ip.rp.fc n w‖ ≤ A.Klip * k^4 * ‖v-w‖ := by
  let g := buildChart ip.rp.fc n
  let D := fderiv ℝ (fun y => jointSlow p n (0,y,v)) (g.lower v)
  let Y := incomingR ip.rp.fc n v
  let Z := incomingR ip.rp.fc n w
  have hk := h.pos
  have hf := fieldLip_pos ip
  have hg := A.hG
  have hr := A.Rbound_nonneg
  have ha : ‖D Y - D Z‖ ≤ A.Gbound * (A.Rlip * k^4 * ‖v-w‖) := by
    rw [← map_sub]
    exact (D.le_opNorm _).trans (mul_le_mul (norm_partial_fast (A.slow n) h.graph h.small)
      (h.R_lip h' A hv hw) (norm_nonneg _) hg.le)
  have hb := (h.fast_gap h' (A.slow n) hg.le Z).trans
    (mul_le_mul_of_nonneg_left (h'.R A) (by positivity))
  have hc := h.parameter_gap h' (A.slow n) hg.le
  change ‖D Y + deriv (fun e => jointSlow p n (e,g.lower v,v)) 0 -
    (fderiv ℝ (fun y => jointSlow p n (0,y,w)) (g.lower w) Z +
      deriv (fun e => jointSlow p n (e,g.lower w,w)) 0)‖ ≤ _
  rw [add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le_norm_sub_add_norm_sub _ (D Z) _).trans (add_le_add ha hb)) hc).trans ?_)
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h.unit (by decide : 3 ≤ 4))
    (show 0 ≤ A.Gbound * fieldLip ip * A.Rbound by positivity)) (norm_nonneg (v-w))
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show k ≤ k^4 by simpa using pow_le_pow_right₀ h.unit (by decide : 1 ≤ 4))
    (show 0 ≤ A.Gbound * fieldLip ip by positivity)) (norm_nonneg (v-w))
  unfold OperatorWindow.Klip
  linarith only [h₁,h₂]

end FoldExit.Incoming
