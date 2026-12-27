module

public import Solution.Inner.CompactWindow

@[expose] public section

/-! # Reconstruction of the unscaled mean at fixed Airy distances -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}
variable {r x y v D F R B : ℝ}
variable {σ : ℝ}

def compactSize (K L : ℝ) := 1+compactFirst K L

lemma compactSize_pos (hk : 0 < K) (hl : 0 < L) : 0 < compactSize K L := by
  unfold compactSize compactFirst
  positivity

lemma Profile.mean_estimate (h : Profile q s L) (b : q.bounded K) (hs : s < q.pole)
    (hp : 0 < e) (he : 1 ≤ ell e) (hu : |q.defect e u s| ≤ 1) :
    |u s| ≤ L+compactSize K L ∧
    |η e * u s-η e*q.W s| ≤ compactSize K L*η e^2*ell e := by
  have ha := eta_positive hp
  have hl := compactSize_pos b.pos h.pos
  have hm := (h.rates b hs he).2
  unfold ScalarData.defect at hu
  have h₁ : |(u s-q.W s)/η e| ≤ compactSize K L*ell e := by
    unfold compactSize
    linarith only [hu,hm,he,abs_sub_abs_le_abs_sub ((u s-q.W s)/η e) (q.first e s)]
  rw [abs_div,abs_of_pos ha,div_le_iff₀ ha] at h₁
  constructor
  · linarith only [h₁,h.mean,abs_sub_abs_le_abs_sub (u s) (q.W s),
      mul_le_mul_of_nonneg_left (eta_log hp) hl.le]
  rw [← mul_sub,abs_mul,abs_of_pos ha]
  exact (mul_le_mul_of_nonneg_left h₁ ha.le).trans_eq (by ring)

lemma eps_log (he : 0 < e) : e*ell e ≤ η e^2 := by
  have h := mul_le_mul_of_nonneg_left (eta_log he) (sq_nonneg (η e))
  rw [← mul_assoc,← pow_succ,eta_cube he,mul_one] at h
  exact h

end FoldExit.Inner
