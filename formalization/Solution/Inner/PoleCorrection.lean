module

public import Solution.Inner.PolePrimitive

@[expose] public section

/-! # Bounds in terms of one logarithmic weight, up to the pole -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {k ν₀ c m d b χ K e a s t r L C : ℝ} {q : ScalarData}

def poleDerivative (K C : ℝ) := K*C^2+3*radius^3
def poleFirst (K C : ℝ) := C^2*primitiveCost K C+6*K*poleDerivative K C

lemma poleDerivative_pos (hk : 0 < K) (hc : 0 < C) : 0 < poleDerivative K C := by
  have := radius_pos
  unfold poleDerivative
  positivity

lemma poleFirst_pos (hk : 0 < K) (hc : 0 < C) : 0 < poleFirst K C := by
  have := primitiveCost_pos hk hc
  have := poleDerivative_pos hk hc
  unfold poleFirst
  positivity

lemma PoleControl.derivative (h : PoleControl q C) (u : q.bounded K)
    (hs : s ∈ Ico (-64) q.pole) :
    (q.pole-s)^2*|deriv q.W s| ≤ poleDerivative K C := by
  obtain ⟨hr,hx⟩ := pole_bounds u hs
  have hw := (h.values _ hs).2.2.1
  have hf := mul_le_mul u.fold.2 (pow_le_pow_left₀ (mul_nonneg hr.1.le (abs_nonneg _))
    hw 2) (sq_nonneg _) u.pos.le
  have hg := mul_le_mul u.drift.2 (mul_le_mul (pow_le_pow_left₀ hr.1.le hr.2 2)
    hx (abs_nonneg _) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (by norm_num)
  rw [(w_deriv u hs.2).deriv]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos u.kpos,abs_of_pos u.npos,abs_of_nonneg (sq_nonneg _)]
  rw [mul_pow,sq_abs] at hf
  unfold poleDerivative
  linarith only [hf,hg]

lemma PoleControl.first (h : PoleControl q C) (u : q.bounded K)
    (hs : s ∈ Ico (-64) q.pole) (e : ℝ) :
    (q.pole-s)^2*|q.first e s| ≤ poleFirst K C*(logWeight (q.pole-s)+|ell e|) := by
  have hr := (pole_bounds u hs).1
  have hf := h.primitive u hs
  rw [polePrimitive,abs_mul,abs_of_nonneg (sq_nonneg _)] at hf
  have hg := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1.le (h.values _ hs).1 2)
    (abs_nonneg (q.Z s))
  have hh := mul_le_mul (shift_bound u) (h.derivative u hs)
    (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (by have := u.pos; positivity)
  change (q.pole-s)^2*|q.Z s-ell e*q.shift*deriv q.W s| ≤ _
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg _)).trans ?_
  rw [abs_mul,abs_mul]
  have h₁ := primitiveCost_pos u.pos h.pos
  have h₂ := poleDerivative_pos u.pos h.pos
  have hk := u.pos
  have hl := logWeight_pos (q.pole-s)
  unfold poleFirst
  linarith only [hg,mul_le_mul_of_nonneg_left hf (sq_nonneg C),
    mul_le_mul_of_nonneg_left hh (abs_nonneg (ell e)),
    show 0 ≤ C^2*primitiveCost K C*|ell e| by positivity,
    show 0 ≤ 6*K*poleDerivative K C*logWeight (q.pole-s) by positivity]

end FoldExit.Inner
