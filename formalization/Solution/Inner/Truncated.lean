module

public import Solution.Inner.PoleLog

@[expose] public section

/-! # Pointwise estimates used in the continuation to pole distance a¹⁶ -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}
variable {r x y v D F R B : ℝ}

def weighted (q : ScalarData) (e : ℝ) (u : ℝ → ℝ) (s : ℝ) :=
  q.Y s^2*q.defect e u s

def envelope (K C : ℝ) := C+C^2+poleFirst K C*(radius+49)

lemma envelope_large (hk : 0 < K) (hc : 0 < C) : C ≤ envelope K C := by
  have := poleFirst_pos hk hc
  have := radius_pos
  unfold envelope
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_right (by positivity))

lemma envelope_pos (hk : 0 < K) (hc : 0 < C) : 0 < envelope K C :=
  hc.trans_le (envelope_large hk hc)

structure Truncated (q : ScalarData) (a s x D : ℝ) : Prop where
  pos : 0 < D
  time : |s| ≤ radius
  dist : q.pole-s ∈ Icc (a^16) radius
  mean : (q.pole-s)*|x| ≤ D
  airy : (q.pole-s)*|q.W s| ≤ D
  error : (q.pole-s)^2*|x-q.W s| ≤ D*a^31

lemma weighted_control (p : PoleControl q C) (h : q.bounded K)
    (hs : s ∈ Ico (-64) q.pole) :
    (q.pole-s)^2*|q.defect e u s| ≤ C^2*|weighted q e u s| := by
  have hr := (pole_bounds h hs).1
  have h₁ := pow_le_pow_left₀ hr.1.le (p.values _ hs).1 2
  rw [mul_pow] at h₁
  rw [weighted,abs_mul,abs_of_nonneg (sq_nonneg (q.Y s)),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)

lemma Scale.truncated (h : Scale e a) (p : PoleControl q C) (hq : q.bounded K)
    (hs : s ∈ Ico (-64) q.pole) (hd : a^16 ≤ q.pole-s)
    (hm : |weighted q e u s| ≤ 1) :
    Truncated q a s (u s) (envelope K C) := by
  let r := q.pole-s
  have hr : 0 < r := sub_pos.mpr hs.2
  have ha := h.pos
  have hc := p.pos
  have hf := poleFirst_pos hq.pos hc
  have hv := radius_pos
  let F := C^2+poleFirst K C*(radius+49)
  have hf' : 0 ≤ F := by unfold F; positivity
  have h₁ := (weighted_control p hq hs).trans
    (mul_le_of_le_one_right (sq_nonneg _) hm)
  have h₂ := (h.pole_logs hq p hs hd).2
  have h₃ : r^2*|u s-q.W s| ≤ F*a^31 := by
    have hh : r^2*|(u s-q.W s)/η e| ≤ F*a⁻¹ := by
      have H := abs_sub_abs_le_abs_sub ((u s-q.W s)/η e) (q.first e s)
      change r^2 * |(u s-q.W s)/η e - q.first e s| ≤ _ at h₁
      unfold F r
      linarith only [mul_le_mul_of_nonneg_left H (sq_nonneg (q.pole-s)),h₁,h₂,
        le_mul_of_one_le_right (sq_nonneg C) ((one_le_inv₀ ha).mpr h.unit)]
    rw [abs_div,abs_of_pos (eta_positive h.eps),h.eta,← mul_div_assoc,
      div_le_iff₀ (pow_pos ha _)] at hh
    exact hh.trans_eq (by field_simp)
  have h₄ : r*|u s-q.W s| ≤ F := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [h₃,mul_le_mul_of_nonneg_left
      ((h.order (by decide : 16 ≤ 31)).trans hd) hf']
  have hw : r*|q.W s| ≤ C := (p.values _ hs).2.2.1
  refine ⟨envelope_pos hq.pos hc,(pole_bounds hq hs).2,⟨hd,(pole_bounds hq hs).1.2⟩,
    ?_,hw.trans (envelope_large hq.pos hc),h₃.trans ?_⟩
  · change r*|u s| ≤ C+C^2+poleFirst K C*(radius+49)
    unfold F at h₄
    linarith only [hw,h₄,mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub (u s) (q.W s)) hr.le]
  exact mul_le_mul_of_nonneg_right (by unfold F envelope; linarith only [hc]) (pow_nonneg ha.le _)

end FoldExit.Inner
