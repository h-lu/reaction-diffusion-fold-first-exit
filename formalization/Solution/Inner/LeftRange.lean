module

public import Solution.Inner.NegativeRemainder

@[expose] public section

/-! # Smallness requirements chosen independently of the observed endpoint -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}

def leftForce (K : ℝ) := leftCost K+2064*K
def leftMean (K : ℝ) := K+leftForce K
def leftField (K : ℝ) := K+K+K*(37+leftMean K)
def dampedMean (K : ℝ) := 16^4*K+leftForce K

lemma leftForce_pos (h : 0 < K) : 0 < leftForce K := by
  have := leftCost_pos h
  unfold leftForce
  positivity

lemma leftMean_pos (h : 0 < K) : 0 < leftMean K := add_pos h (leftForce_pos h)

lemma leftField_pos (h : 0 < K) : 0 < leftField K := by
  have := leftMean_pos h
  unfold leftField
  positivity

lemma dampedMean_pos (h : 0 < K) : 0 < dampedMean K := by
  have := leftForce_pos h
  unfold dampedMean
  positivity

structure LeftRange (a K : ℝ) : Prop where
  long : 256 ≤ length a
  log : leftLog K*a^2 ≤ 1
  mean : (K*leftMean K)*a^10 < 1
  field : leftField K*a^6 < 1
  confined : 6*a^15 ≤ 1

lemma left_range (K : ℝ) : ∀ᶠ e in 𝓝[>] (0:ℝ), LeftRange (unitOf e) K := by
  filter_upwards [scale_eventually,small_power 256 (by decide : 0 < 4) one_pos,
    small_power (leftLog K) (by decide : 0 < 2) one_pos,
    small_power (K*leftMean K) (by decide : 0 < 10) one_pos,
    small_power (leftField K) (by decide : 0 < 6) one_pos,
    small_power 6 (by decide : 0 < 15) one_pos] with e h h₁ h₂ h₃ h₄ h₅
  refine ⟨?_,h₂.le,h₃,h₄,h₅.le⟩
  rw [length,← one_div,le_div_iff₀ (pow_pos h.pos _)]
  exact h₁.le

lemma LeftRange.log_ok (u : LeftRange a K) (h : Scale e a) (hq : q.bounded K)
    (hs : s ∈ Icc (-length a) (-64)) : |q.logTerm e s| ≤ (a^10)⁻¹ := by
  refine (h.left_data hq hs).2.2.1.trans ?_
  have hp := h.pos
  field_simp
  exact u.log

lemma LeftRange.confine (u : LeftRange a K) (h : Scale e a) : 6*(a^2)⁻¹ ≤ (a^17)⁻¹ := by
  have hp := h.pos
  field_simp
  exact u.confined

end FoldExit.Inner
