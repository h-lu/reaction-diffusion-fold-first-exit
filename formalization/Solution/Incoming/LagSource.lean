module

public import Solution.Incoming.GraphRemainder

@[expose] public section

/-! # The current slow reaction and its linear term in the scalar lag -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {n : ℕ} {B : Box} {u v w : X}
    {a e d K Y L W : ℝ}

private lemma split_reaction (G : X →L[ℝ] X) (s u y P : X) (e ξ : ℝ) :
    s - ξ • G y = (s - (G u + e • P)) + G (u-ξ • y) + e • P := by
  rw [map_sub,map_smul]
  abel

lemma GraphRemainder.source_error (h : GraphRemainder ip L) (A : OperatorWindow ip)
    (hc : chartOK p n (buildChart ip.rp.fc n) B)
    (he : e ∈ Ioo 0 ip.R_inc) (hu : ‖u‖ < ip.R_inc) (hv : RootField ip n v)
    (hy : ‖u - (buildChart ip.rp.fc n).U (avg u) v‖ ≤ Y*e) :
    let g := buildChart ip.rp.fc n
    let ξ := avg u-g.low v
    ‖departure ip n e u v - ξ • sourceSlope p n g (g.low v,v)‖ ≤
      A.Gbound * (max e ‖u-g.lower v‖)^2 + A.Gbound * (Y*e + L*|ξ|^2) + e*A.Gbound := by
  intro g ξ
  have hi := (hc.2.2.2.2.2.2 _ hv.lower.1 _ hv.lower.2.1).1
  have ht := reaction_remainder (A.slow n) A.hG.le
    (show |e| < ip.R_inc by rw [abs_of_pos he.1]; exact he.2) hu hv.graph hv.small
  rw [abs_of_pos he.1] at ht
  rw [(sourceSlope_eq ip.rp.fc.fb.hL hi).2,split_reaction _ _ (u-g.lower v)
    _ (G₁ p n (g.lower v) v) e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ht ?_)) ?_)
  · exact A.slow_derivative n hv.graph hv.small (h.fast hv hy)
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos he.1]
    have hp := norm_partial_parameter (A.slow n) hv.graph hv.small
    dsimp only [jointSlow] at hp
    exact mul_le_mul_of_nonneg_left hp he.1.le

def lagFactor (A : OperatorWindow ip) (Y L K W : ℝ) :=
  A.Gbound * ((1+W)^2 + Y + L*K^2 + 1)

lemma lagFactor_nonneg (A : OperatorWindow ip) (hY : 0 ≤ Y) (hL : 0 ≤ L) (K W : ℝ) :
    0 ≤ lagFactor A Y L K W := by
  have := A.hG
  unfold lagFactor
  positivity

lemma lag_source_size {G ξ z : ℝ} (hG : 0 ≤ G) (hY : 0 ≤ Y) (hL : 0 ≤ L)
    (hW : 0 ≤ W) (he : 0 < e) (hd : d ∈ Ioc (0:ℝ) 1)
    (hξ : |ξ| ≤ K*e/d) (hz : z ≤ W*e/d) :
    G*(max e z)^2 + G*(Y*e+L*|ξ|^2)+e*G ≤
      G*((1+W)^2+Y+L*K^2+1)*(e + e^2/d^(5/2:ℝ)) := by
  have hd0 := hd.1
  have hm : max e z ≤ (1+W)*e/d := by
    rw [add_mul,one_mul,add_div]
    exact max_le ((le_div_self he.le hd.1 hd.2).trans (le_add_of_nonneg_right (by positivity)))
      (hz.trans (le_add_of_nonneg_left (by positivity)))
  have hpow : d^(5/2:ℝ) ≤ d^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 (by norm_num)
  have h₁ := div_le_div_of_nonneg_left (sq_nonneg e) (by positivity) hpow
  have h₂ := pow_le_pow_left₀ (le_max_of_le_left he.le) hm 2
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) hξ 2
  rw [div_pow,mul_pow,mul_div_assoc] at h₂ h₃
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _))
  have h₅ := h₃.trans (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _))
  have h₆ : (max e z)^2 + (Y*e+L*|ξ|^2) + e ≤
      ((1+W)^2+Y+L*K^2+1)*(e + e^2/d^(5/2:ℝ)) := by
    linarith only [h₄,mul_le_mul_of_nonneg_left h₅ hL,
      mul_nonneg (sq_nonneg (1+W)) he.le,mul_nonneg (mul_nonneg hL (sq_nonneg K)) he.le,
      mul_nonneg (add_nonneg hY zero_le_one) (show 0 ≤ e^2/d^(5/2:ℝ) by positivity)]
  exact (le_of_eq (by ring : G*(max e z)^2+G*(Y*e+L*|ξ|^2)+e*G =
    G*((max e z)^2 + (Y*e+L*|ξ|^2) + e))).trans
      ((mul_le_mul_of_nonneg_left h₆ hG).trans_eq (by ring))

end FoldExit.Incoming
