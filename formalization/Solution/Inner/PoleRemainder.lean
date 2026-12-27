module

public import Solution.Inner.EndpointJet

@[expose] public section

/-! # A bounded cubic weight for Z and a linear weight for the forcing remainder -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {k ν₀ c m d b χ K e a s t r L C : ℝ} {q : ScalarData}
variable {x y z v P D N A T : ℝ}

def weightedZCost (K C : ℝ) := C^2*primitiveCost K C*(radius+(1+radius^2))

lemma PoleControl.z_weight (p : PoleControl q C) (u : q.bounded K)
    (hs : s ∈ Ico (-64) q.pole) : (q.pole-s)^3*|q.Z s| ≤ weightedZCost K C := by
  have hr := (pole_bounds u hs).1
  have hf := p.primitive u hs
  rw [polePrimitive,abs_mul,abs_of_nonneg (sq_nonneg _)] at hf
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1.le (p.values _ hs).1 2)
    (abs_nonneg (q.Z s))
  have hg : (q.pole-s)*logWeight (q.pole-s) ≤ radius+(1+radius^2) := by
    rw [logWeight,mul_add,mul_one]
    exact add_le_add hr.2 (log_radius hr)
  have hp := primitiveCost_pos u.pos p.pos
  unfold weightedZCost
  linarith only [mul_le_mul_of_nonneg_left h₁ hr.1.le,
    mul_le_mul_of_nonneg_left hf (show 0 ≤ (q.pole-s)*C^2 from mul_nonneg hr.1.le (sq_nonneg _)),
    mul_le_mul_of_nonneg_left hg (show 0 ≤ C^2*primitiveCost K C by positivity)]

def forcingTail (q : ScalarData) (s : ℝ) :=
  s*q.W s*q.m+(q.b-logYFun q.k q.ν s/q.k*q.d)+q.χ

def forcingCost (K C : ℝ) := radius*C*K+(radius*K+4*logRadius C*K)+radius*K

lemma PoleControl.forcing_tail (p : PoleControl q C) (u : q.bounded K)
    (hs : s ∈ Ico (-64) q.pole) : (q.pole-s)*|forcingTail q s| ≤ forcingCost K C := by
  obtain ⟨hr,hss⟩ := pole_bounds u hs
  have hp := radius_pos
  have hc := p.pos
  have hw := (p.values s hs).2.2.1
  have hm := mul_le_mul (mul_le_mul hss hw (mul_nonneg hr.1.le (abs_nonneg _)) hp.le)
    u.mixed (abs_nonneg _) (by positivity)
  have hd : (q.pole-s)*|logYFun q.k q.ν s/q.k| ≤ 4*logRadius C := by
    rw [show (q.pole-s)*|logYFun q.k q.ν s/q.k| = |((q.pole-s)*logYFun q.k q.ν s)/q.k|
      by rw [mul_div_assoc,abs_mul,abs_of_pos hr.1]]
    exact abs_ratio (by rw [abs_mul,abs_of_pos hr.1]; exact p.log u hs) u.fold.1
  have hf := mul_le_mul hd u.slope (abs_nonneg _) (by unfold logRadius; positivity)
  have hb := mul_le_mul hr.2 u.field (abs_nonneg _) hp.le
  have hg := mul_le_mul hr.2 u.source (abs_nonneg _) hp.le
  unfold forcingTail forcingCost
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))) le_rfl)) hr.1.le).trans ?_
  rw [abs_mul,abs_mul,abs_mul]
  linarith only [hm,hf,hb,hg]

lemma cubic_ratio (u : q.bounded K) : |q.c/q.k^2| ≤ 16*K := by
  rw [show q.c/q.k^2=q.c/q.k/q.k by ring]
  exact (abs_ratio (abs_ratio u.cubic u.fold.1) u.fold.1).trans_eq (by ring)

end FoldExit.Inner
