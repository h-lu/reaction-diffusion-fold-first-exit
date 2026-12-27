module

public import Solution.Incoming.RootRegion

@[expose] public section

/-! # Variation of the extended lower-branch derivative -/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {n : ℕ} {v w : X} {k : ℝ}

private lemma weighted_differences {a b c d f g q z l A B C D : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (_hf : 0 ≤ f) (_hg : 0 ≤ g)
    (_hq : 0 ≤ q) (hl : 1 ≤ l) (hz : 0 ≤ z)
    (hA : A ≤ z) (hB : B ≤ z) (hC : C ≤ z) (hD : D ≤ z)
    (ha' : a ≤ q*l) (hb' : b ≤ f*l) (hc' : c ≤ g*l)
    {i j m u o : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hm : 0 ≤ m) (hu : 0 ≤ u) (ho : 0 ≤ o) :
    a*A + b*B + (c*d+1)*(i*((9/4)*C + d*B)*j + m*D + u*B) +
       c*(C*j + o*D) ≤
      (q+f+(g*d+1)*(i*((9/4)+d)*j + m + u) + g*(j+o))*l*z := by
  have hl₀ := zero_le_one.trans hl
  calc
    _ ≤ q*l*z + f*l*z + (g*l*d+l)*(i*((9/4)*z + d*z)*j + m*z + u*z) +
        g*l*(z*j + o*z) := by
          have h₁ := mul_le_mul_of_nonneg_left hA ha
          have h₂ := mul_le_mul_of_nonneg_left hB hb
          have h₃ : i*((9/4)*C + d*B)*j + m*D + u*B ≤
              i*((9/4)*z + d*z)*j + m*z + u*z := by gcongr
          have h₄ : C*j + o*D ≤ z*j + o*z := by gcongr
          refine add_le_add (add_le_add (add_le_add
            (h₁.trans (mul_le_mul_of_nonneg_right ha' hz))
            (h₂.trans (mul_le_mul_of_nonneg_right hb' hz))) ?_) ?_
          · exact (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ c*d+1)).trans
              (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right hc' hd) hl)
                (by positivity))
          · exact (mul_le_mul_of_nonneg_left h₄ hc).trans
              (mul_le_mul_of_nonneg_right hc' (by positivity))
    _ = _ := by ring

def inverseCoeff (i j m u o a b c d : ℝ) :=
  a+b+(c*d+1)*(i*((9/4)+d)*j + m + u) + c*(j+o)

private lemma inverse_aggregate {i j m u o a b c d X₁ X₂ X₃ X₄ z H : ℝ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hm : 0 ≤ m) (hu : 0 ≤ u) (ho : 0 ≤ o)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hk : 1 ≤ k) (hH : (k⁻¹)^2 ≤ H) (hz : 0 ≤ z)
    (h₁ : X₁ ≤ z) (h₂ : X₂ ≤ z) (h₃ : X₃ ≤ z) (h₄ : X₄ ≤ z) :
    a/H*X₁ + b/Real.sqrt H*X₂ + (c/Real.sqrt H*d+1) *
      (i*((9/4)*X₃+d*X₂)*j + m*X₄ + u*X₂) +
      c/Real.sqrt H*(X₃*j + o*X₄) ≤ inverseCoeff i j m u o a b c d * k^2 * z := by
  have hk₀ := one_pos.trans_le hk
  have hp := (by positivity : 0 < (k⁻¹)^2).trans_le hH
  have hH₁ : H⁻¹ ≤ k^2 := by
    simpa only [one_div,← inv_pow,inv_inv] using one_div_le_one_div_of_le (by positivity) hH
  have hH₂ : (Real.sqrt H)⁻¹ ≤ k^2 := by
    have hx := Real.sqrt_le_sqrt hH
    rw [Real.sqrt_sq (by positivity)] at hx
    exact (inv_le_inv₀ (Real.sqrt_pos.mpr hp) (by positivity)).mpr hx |>.trans (by
      rw [inv_inv,pow_two]
      exact le_mul_of_one_le_left hk₀.le hk)
  have h₅ : a/H ≤ a*k^2 := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hH₁ ha
  have h₆ : b/Real.sqrt H ≤ b*k^2 := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hH₂ hb
  have h₇ : c/Real.sqrt H ≤ c*k^2 := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hH₂ hc
  exact weighted_differences (by positivity) (by positivity) (by positivity) hd hb hc ha
    (one_le_pow₀ hk) hz h₁ h₂ h₃ h₄ h₅ h₆ h₇ hi hj hm hu ho


def extendedConstant (ip : IncomingParams p) :=
  let gp := ip.rp.fc.fb.gp
  let S := invStableBound p
  let U := ‖mulXCLM p ip.rp.fc.fb.hL‖
  let c := (5/12:ℝ) * Real.sqrt (4/11)
  let W := (gp.C₁*gp.R_g*S+1)*U*ip.M_fv
  inverseCoeff (2*(μ p 1)⁻¹) (S*U*ip.M_fv) (S*U) (2*(μ p 1)⁻¹*U*ip.M_fv) U
    ((5/4)*W/c^2) (W/c) (5/4/c) (gp.C₁*gp.R_g)

lemma extendedConstant_nonneg (ip : IncomingParams p) : 0 ≤ extendedConstant ip := by
  have := ip.hM_fv_nn
  have := ip.rp.fc.fb.gp.hC₁_pos
  have := ip.rp.fc.fb.gp.hR_pos
  have := mu_pos ip.rp.fc.fb.hL one_pos
  simp only [extendedConstant,inverseCoeff,invStableBound]
  positivity

def OperatorWindow.duLip (A : OperatorWindow ip) := extendedConstant ip * A.L * rootLip ip

lemma OperatorWindow.duLip_nonneg (A : OperatorWindow ip) : 0 ≤ A.duLip :=
  mul_nonneg (mul_nonneg (extendedConstant_nonneg ip) A.hL.le) (rootLip_pos ip).le

lemma RootRegion.du_lip (h : RootRegion ip n k v) (h' : RootRegion ip n k w)
    (A : OperatorWindow ip) :
    ‖duNeg1 ip.rp.fc n v-duNeg1 ip.rp.fc n w‖ ≤ A.duLip * k^3 * ‖v-w‖ := by
  let g := buildChart ip.rp.fc n
  let gp := ip.rp.fc.fb.gp
  let S := invStableBound p
  let U := ‖mulXCLM p ip.rp.fc.fb.hL‖
  let c := (5/12:ℝ) * Real.sqrt (4/11)
  let W := (gp.C₁*gp.R_g*S+1)*U*ip.M_fv
  let H := min (g.height v) (g.height w)
  let z := A.L * (|g.low v-g.low w|+‖v-w‖)
  have hc := mu_pos ip.rp.fc.fb.hL one_pos
  have hS : 0 ≤ S := by unfold S invStableBound; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  have hC : 0 < c := by unfold c; positivity
  have hD := mul_pos gp.hC₁_pos gp.hR_pos
  have hM := ip.hM_fv_nn
  have hW : 0 ≤ W := mul_nonneg (mul_nonneg (add_nonneg
    (mul_nonneg hD.le hS) zero_le_one) hU) hM
  have hz : 0 ≤ z := mul_nonneg A.hL.le (add_nonneg (abs_nonneg _) (norm_nonneg _))
  obtain ⟨_,hF,hv,hU',ha⟩ := A.equilibrium n h.mean h'.mean h.small h'.small h.graph h'.graph
    h.lower.2.2.1 h'.lower.2.2.1
  have hb := inverse_aggregate (i := 2*(μ p 1)⁻¹) (j := S*U*ip.M_fv) (m := S*U)
    (u := 2*(μ p 1)⁻¹*U*ip.M_fv) (o := U) (a := (5/4)*W/c^2) (b := W/c)
    (c := 5/4/c) (d := gp.C₁*gp.R_g) (H := H) (by positivity) (by positivity)
    (by positivity) (by positivity) hU (by positivity) (by positivity) (by positivity) hD.le
    h.unit (le_min h.height h'.height) hz ha hU' hF hv
  have hh := duNeg1_lip_aux ip.rp.fc n h.lower h'.lower h.positive h'.positive hM
    (ip.hFv_bd n _ _ h.mean h.small h.graph) (ip.hFv_bd n _ _ h'.mean h'.small h'.graph)
  dsimp only at hh
  simp only [div_mul_eq_div_div _ _ (min _ _),div_mul_eq_div_div _ _ (Real.sqrt (min _ _))] at hh
  have h₁ : ‖duNeg1 ip.rp.fc n v-duNeg1 ip.rp.fc n w‖ ≤ extendedConstant ip*k^2*z :=
    hh.trans hb
  have h₂ : z ≤ A.L * (rootLip ip * k * ‖v-w‖) :=
    mul_le_mul_of_nonneg_left (h.coordinates h') A.hL.le
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂
    (mul_nonneg (extendedConstant_nonneg ip) (sq_nonneg _))).trans_eq ?_)
  unfold OperatorWindow.duLip
  ring

end FoldExit.Incoming
