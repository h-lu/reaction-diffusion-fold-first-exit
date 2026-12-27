module

public import Solution.Inner.SlowMatching

@[expose] public section

/-! # A common parameter for the entrance, overlap and pole distances -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {E M : ℝ}
    {e a d L K : ℝ} {z : Contact} {x : Input} {y P : ℝ → X} {pStar : X} {n : ℕ}

def unitOf (e : ℝ) := e^(1/96:ℝ)

def length (a : ℝ) := (a^4)⁻¹

structure Scale (e a : ℝ) : Prop where
  pos : 0 < a
  unit : a ≤ 1
  eps : 0 < e
  parameter : e = a^96

lemma unit_tendsto : Tendsto unitOf (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt unitOf 0 := Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))
  have hz : unitOf 0 = 0 := Real.zero_rpow (by norm_num)
  simpa only [hz] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

lemma scale_eventually : ∀ᶠ e : ℝ in 𝓝[>] 0, Scale e (unitOf e) := by
  filter_upwards [self_mem_nhdsWithin,unit_tendsto.eventually (gt_mem_nhds one_pos)]
    with e he h
  change 0 < e at he
  refine ⟨Real.rpow_pos_of_pos he _,le_of_lt h,he,?_⟩
  rw [unitOf,← Real.rpow_mul_natCast he.le]
  norm_num

lemma Scale.order (h : Scale e a) {i j : ℕ} (hij : i ≤ j) :
    a^j ≤ a^i := pow_le_pow_of_le_one h.pos.le h.unit hij

lemma Scale.eta (h : Scale e a) : η e = a^32 := by
  rw [η,h.parameter,← Real.rpow_natCast_mul h.pos.le]
  norm_num

lemma Scale.cut (h : Scale e a) : cutoffUnit e = a^8 := by
  rw [cutoffUnit,h.parameter,← Real.rpow_natCast_mul h.pos.le]
  norm_num

lemma Scale.long (h : Scale e a) : 0 < length a := inv_pos.mpr (pow_pos h.pos _)

lemma Scale.overlap (h : Scale e a) : η e^2*length a = a^60 := by
  rw [h.eta,length]
  field_simp [h.pos.ne']

lemma Scale.order_field (h : Scale e a) :
    (a^60)^(7/4:ℝ) ≤ e*a^6 := by
  rw [← Real.rpow_natCast_mul h.pos.le,show ((60:ℕ):ℝ)*(7/4:ℝ) = (105:ℕ) by norm_num,
    Real.rpow_natCast,h.parameter,← pow_add]
  exact h.order (by decide)

lemma Scale.order_pole (h : Scale e a) :
    e*(a^60)^(-(3/2:ℝ)) = a^6 := by
  rw [h.parameter,Real.rpow_neg (pow_nonneg h.pos.le _),← Real.rpow_natCast_mul h.pos.le,
    show ((60:ℕ):ℝ)*(3/2:ℝ) = (90:ℕ) by norm_num,Real.rpow_natCast]
  field_simp [h.pos.ne']

lemma Scale.order_length (h : Scale e a) : length a ^ (-(3/2:ℝ)) = a^6 := by
  rw [length,Real.inv_rpow (pow_nonneg h.pos.le _),Real.rpow_neg (pow_nonneg h.pos.le _),
    inv_inv,← Real.rpow_natCast_mul h.pos.le,show ((4:ℕ):ℝ)*(3/2:ℝ) = (6:ℕ) by norm_num,
    Real.rpow_natCast]

lemma Scale.order_log (h : Scale e a) :
    cutoffUnit e * logWeight (cutoffUnit e ^ 2) ≤ 16*a^6 := by
  have h₁ := sqrt_log_bound (sq_pos_of_pos h.pos) (pow_le_one₀ h.pos.le h.unit)
  rw [Real.sqrt_sq h.pos.le] at h₁
  have h₂ : logWeight ((a^8)^2) ≤ 8*logWeight (a^2) := by
    rw [logWeight,logWeight,← pow_mul,show 8*2=2*8 by decide,pow_mul,Real.log_pow,abs_mul]
    norm_num
    linarith
  have h₃ := mul_le_mul_of_nonneg_left h₂ (pow_nonneg h.pos.le 8)
  rw [h.cut]
  exact h₃.trans (by unfold logWeight; linarith only [h.order (by decide : 6 ≤ 7),
    mul_le_mul_of_nonneg_left h₁ (pow_nonneg h.pos.le 7)])

end FoldExit.Inner
