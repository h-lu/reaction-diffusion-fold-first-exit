module

public import Solution.Incoming.OuterEquation

@[expose] public section

/-! # The common scale a with ε = a¹², θ₂ = a³ and r_c = a² -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {e a b t K U d : ℝ}

def cutoffUnit (e : ℝ) := e ^ (1/12:ℝ)

structure OuterScale (e a : ℝ) : Prop where
  pos : 0 < a
  small : a ≤ 1/4
  parameter : e = a^12

lemma cutoffUnit_zero : Tendsto cutoffUnit (𝓝[>] 0) (𝓝 0) := by
  have hh : ContinuousAt cutoffUnit 0 :=
    Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))
  have hz : cutoffUnit 0 = 0 := Real.zero_rpow (by norm_num)
  simpa only [hz] using hh.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

lemma outer_scale : ∀ᶠ e : ℝ in 𝓝[>] 0, OuterScale e (cutoffUnit e) := by
  filter_upwards [self_mem_nhdsWithin,
    cutoffUnit_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with e he hx
  change 0 < e at he
  refine ⟨Real.rpow_pos_of_pos he _,le_of_lt hx,?_⟩
  rw [cutoffUnit,← Real.rpow_mul_natCast he.le]
  norm_num

lemma OuterScale.unit (h : OuterScale e a) : a ≤ 1 := h.small.trans (by norm_num)

lemma OuterScale.order (h : OuterScale e a) {m n : ℕ} (hmn : m ≤ n) :
    a^n ≤ a^m := pow_le_pow_of_le_one h.pos.le h.unit hmn

lemma OuterScale.eps (h : OuterScale e a) : 0 < e := h.parameter.symm ▸ pow_pos h.pos 12

lemma OuterScale.matching (h : OuterScale e a) : matchTime e = a^3 := by
  rw [matchTime_eq h.eps,h.parameter,← Real.rpow_natCast_mul h.pos.le]
  norm_num

lemma OuterScale.inner (h : OuterScale e a) : η e = a^4 := by
  rw [η,h.parameter,← Real.rpow_natCast_mul h.pos.le]
  norm_num

lemma OuterScale.lower (h : OuterScale e a) : 1 ≤ 4/a :=
  (le_div_iff₀ h.pos).mpr (by linarith only [h.unit])

lemma OuterScale.height (_h : OuterScale e a) (hd : a^2 ≤ d) :
    ((4/a)⁻¹)^2 ≤ d/2/8 := by
  rw [inv_div]
  linarith only [hd]

lemma OuterScale.start (h : OuterScale e a) : 2 ≤ a^3/2/e := by
  rw [le_div_iff₀ h.eps,h.parameter]
  have hx := mul_le_mul_of_nonneg_left h.small (pow_nonneg h.pos.le 3)
  linarith only [hx,h.order (by decide : 4 ≤ 12)]

lemma OuterScale.distance (h : OuterScale e a) (hd : a^2 ≤ d) : e/d ≤ a^10 := by
  rw [h.parameter]
  exact (div_le_div_of_nonneg_left (by positivity : 0 ≤ a^12)
    (sq_pos_of_pos h.pos) hd).trans_eq (by field_simp [h.pos.ne'])

lemma OuterScale.logarithm (h : OuterScale e a) (hd : a^2 ≤ d) (hd' : d ≤ 1) :
    e*(1+|Real.log d|) ≤ 2*a^10 := by
  have hd0 := (sq_pos_of_pos h.pos).trans_le hd
  have hs := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq h.pos.le] at hs
  have h1 := (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 1+|Real.log d|)).trans
    (sqrt_log_bound hd0 hd')
  rw [h.parameter]
  calc
    _ = a^11*(a*(1+|Real.log d|)) := by ring
    _ ≤ a^11*2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg h.pos.le _)
    _ ≤ _ := by linarith only [h.order (by decide : 10 ≤ 11)]

end FoldExit.Incoming
