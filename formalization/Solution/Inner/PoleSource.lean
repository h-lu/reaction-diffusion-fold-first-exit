module

public import Solution.Inner.PoleControl

@[expose] public section

/-! # Bound the weighted scalar integrand by an inverse distance -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {k ν₀ c m d b χ K e a s t r L C : ℝ} {q : ScalarData}

def logRadius (C : ℝ) := 1+radius^2+radius*C

lemma PoleControl.log (h : PoleControl q C) (u : q.bounded K) (hs : s ∈ Ico (-64) q.pole) :
    (q.pole-s)*|logYFun q.k q.ν s| ≤ logRadius C := by
  have hr := (pole_bounds u hs).1
  exact (mul_le_mul_of_nonneg_left (h.values s hs).2.2.2 hr.1.le).trans
    (by rw [mul_add]; exact add_le_add (log_radius hr) (mul_le_mul_of_nonneg_right hr.2 h.pos.le))

def poleForce (K C : ℝ) := K*C^3+radius*C*K*radius^2+
  (K*radius^3+4*logRadius C*K*radius^2)+K*radius^3

lemma poleForce_pos (hk : 0 < K) (hc : 0 < C) : 0 < poleForce K C := by
  have := radius_pos
  unfold poleForce logRadius
  positivity

lemma PoleControl.force (h : PoleControl q C) (u : q.bounded K)
    (hs : s ∈ Ico (-64) q.pole) :
    (q.pole-s)^3 * |rFun q.k q.ν q.c q.m q.d q.b q.χ s| ≤ poleForce K C := by
  let r := q.pole-s
  let l := logYFun q.k q.ν s
  have hk := u.pos
  have hc := h.pos
  have hR := radius_pos
  obtain ⟨hr,hss⟩ := pole_bounds u hs
  have hp : 0 < r := hr.1
  have hw : r*|q.W s| ≤ C := (h.values s hs).2.2.1
  have h₂ := pow_le_pow_left₀ hp.le hr.2 2
  have h₃ := pow_le_pow_left₀ hp.le hr.2 3
  have h₁ : r^3*|q.c*q.W s^3| ≤ K*C^3 := by
    rw [abs_mul,abs_pow,mul_left_comm,← mul_pow]
    exact mul_le_mul u.cubic (pow_le_pow_left₀ (by positivity) hw 3) (by positivity) hk.le
  have hm : r^3*|s*q.W s*q.m| ≤ radius*C*K*radius^2 := by
    rw [abs_mul,abs_mul]
    have hm' := mul_le_mul (mul_le_mul hss hw (by positivity) hR.le)
      u.mixed (abs_nonneg _) (by positivity)
    exact le_trans (le_of_eq (by ring)) (mul_le_mul hm' h₂ (sq_nonneg _) (by positivity))
  have hl : r^3*|l/q.k*q.d| ≤ 4*logRadius C*K*radius^2 := by
    have h₄ : r*|l/q.k| ≤ 4*logRadius C := by
      rw [show r*|l/q.k| = |(r*l)/q.k| by rw [mul_div_assoc,abs_mul,abs_of_pos hp]]
      exact abs_ratio (by rw [abs_mul,abs_of_pos hp]; exact h.log u hs) u.fold.1
    have h₅ := mul_le_mul h₄ u.slope (abs_nonneg _) (by unfold logRadius; positivity)
    rw [abs_mul]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul h₅ h₂ (sq_nonneg _) (by unfold logRadius; positivity))
  have hb := mul_le_mul u.field h₃ (by positivity) hk.le
  have hf := mul_le_mul u.source h₃ (by positivity) hk.le
  change r^3 * |q.c*q.W s^3+s*q.W s*q.m+(q.b-l/q.k*q.d)+q.χ| ≤ _
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_sub _ _))) le_rfl))
    (pow_nonneg hp.le 3)).trans ?_
  unfold poleForce
  linarith only [h₁,hm,hl,hb,hf]

end FoldExit.Inner
