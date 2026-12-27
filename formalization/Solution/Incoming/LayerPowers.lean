module

public import Solution.Incoming.MatchMemory
public import Solution.Incoming.LayerBox

public section

/-! # Scaling the energy estimates in the matching window -/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {e t x a b δ γ L : ℝ}

lemma MatchScale.scale_slow (h : MatchScale e t x) (ip : IncomingParams p) :
    slowLayerError ip e x⁻¹ ≤ slowLayerError ip 1 1 * x^7 := by
  have hx := h.pos
  have hs : Real.sqrt (e*x⁻¹) ≤ x^7 := (Real.sqrt_le_sqrt h.early).trans_eq (by
    rw [show x^14 = (x^7)^2 by ring,Real.sqrt_sq (by positivity)])
  have ha := mul_le_mul_of_nonneg_right hs ip.hR_inc_pos.le
  have hb := mul_le_mul_of_nonneg_right (h.early.trans (h.order (m := 7) (by decide)))
    (slowSize_pos ip).le
  unfold slowLayerError
  rw [one_mul,Real.sqrt_one]
  exact (add_le_add ha hb).trans_eq (by ring)

lemma MatchScale.scale_fast (h : MatchScale e t x) (ip : IncomingParams p)
    (d : ScalarDamping p a b δ γ L) :
    fastLayerError ip γ L e x⁻¹ ≤ fastLayerError ip γ L 1 1 * x^7 := by
  have he : e ≤ x^7 := h.parameter.le.trans (h.order (by decide))
  have ha := mul_le_mul_of_nonneg_left he ip.hC_Fe_pos.le
  have hb := mul_le_mul_of_nonneg_left (h.scale_slow ip) d.bound
  unfold fastLayerError
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add ha hb) (by norm_num : (0:ℝ) ≤ 2))
    d.decay.le).trans_eq ?_
  ring

lemma MatchScale.scale_memory (h : MatchScale e t x) (ip : IncomingParams p)
    (d : ScalarDamping p a b δ γ L) :
    memoryLayerError ip γ L e x⁻¹ ≤ memoryLayerError ip γ L 1 1 * x^7 := by
  have he : e ≤ x^7 := h.parameter.le.trans (h.order (by decide))
  have ha := mul_le_mul_of_nonneg_left he ip.hC_Ge_pos.le
  have hb := mul_le_mul_of_nonneg_left (add_le_add (h.scale_fast ip d) (h.scale_slow ip)) d.bound
  have hL := d.bound
  have hγ := d.decay
  have hc := mul_le_mul_of_nonneg_left (h.scale_slow ip)
    (show 0 ≤ L*(2*L/γ+1) by positivity)
  exact (add_le_add (add_le_add ha hb) hc).trans_eq (by unfold memoryLayerError; ring)

end FoldExit.Incoming
