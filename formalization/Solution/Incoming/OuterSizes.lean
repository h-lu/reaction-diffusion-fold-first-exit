module

public import Solution.Incoming.OuterScale

@[expose] public section

/-! # Uniform fast and slow bounds before contact -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {e a b t K U d : ℝ}

def stripDecay (b : ℝ) := 24 / (Real.sqrt b / 2)^4

def outerSize (b K : ℝ) := 1 + K * (stripDecay b + 2)

lemma outerSize_pos (b : ℝ) (hK : 0 ≤ K) : 0 < outerSize b K := by
  unfold outerSize stripDecay
  positivity

lemma OuterScale.strip_decay (h : OuterScale e a) (hb : 0 < b) (ht : a^3/2 ≤ t) :
    Real.exp (-Real.sqrt b * (t/e)) ≤ stripDecay b * a^10 := by
  have ha := h.pos
  have hu := Real.sqrt_pos.mpr hb
  have h₁ : a^3/2/e = (a^9)⁻¹/2 := by rw [h.parameter]; field_simp
  have h₂ : -Real.sqrt b * (t/e) ≤ -(Real.sqrt b / 2) * (a^9)⁻¹ := by
    have h₃ := div_le_div_of_nonneg_right ht h.eps.le
    rw [h₁] at h₃
    linarith only [mul_le_mul_of_nonneg_left h₃ hu.le]
  refine (Real.exp_le_exp.mpr h₂).trans ((exp_fourth (half_pos hu)
    (pow_pos ha 9)).trans ?_)
  rw [← pow_mul]
  exact mul_le_mul_of_nonneg_left (h.order (by decide)) (by positivity)

lemma OuterScale.tracking_size (h : OuterScale e a) (hb : 0 < b) (ht : a^3/2 ≤ t)
    (hd : a^2 ≤ d) (hd' : d ≤ 1) (hK : 0 ≤ K) :
    max e (K*(Real.exp (-Real.sqrt b * (t/e)) + e/d)) ≤ outerSize b K * a^10 ∧
    K*e*(1+|Real.log d|) ≤ outerSize b K * a^10 := by
  have ha := h.pos
  have hc : 0 ≤ stripDecay b := by unfold stripDecay; positivity
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add (h.strip_decay hb ht)
    (h.distance hd)) hK
  have h₂ := mul_le_mul_of_nonneg_left (h.logarithm hd hd') hK
  have h₃ := mul_nonneg (mul_nonneg hK hc) (pow_nonneg ha.le 10)
  have h₄ := mul_nonneg hK (pow_nonneg ha.le 10)
  have h₅ := pow_pos ha 10
  unfold outerSize
  exact ⟨max_le (by linarith only [h.parameter,h.order (by decide : 10 ≤ 12),h₃,h₄])
    (by linarith only [h₁,h₅,h₄]),by linarith only [h₂,h₃,h₅]⟩

lemma OuterScale.segment_size (_h : OuterScale e a) (hd : a^2 ≤ d) {δ : ℝ}
    (hδ : 0 < δ) (hU : U*a^8 ≤ δ/2) : U*a^10 ≤ δ*(d/2) := by
  linarith only [mul_le_mul_of_nonneg_right hU (sq_nonneg a),mul_le_mul_of_nonneg_left hd hδ.le]

lemma OuterScale.away (h : OuterScale e a) (hd : a^2 ≤ d) {M : ℝ} (hM : M*a^6 ≤ 1) :
    M*η e^2 ≤ d := by
  rw [h.inner]
  linarith only [mul_le_mul_of_nonneg_right hM (sq_nonneg a),hd]

end FoldExit.Incoming
