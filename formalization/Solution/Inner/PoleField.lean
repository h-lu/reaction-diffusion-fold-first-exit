module

public import Solution.Inner.PoleMajorant

@[expose] public section

/-! # Integrated field estimate under the weighted mean bound -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}
variable {r x y v D F R B : ℝ}

def fieldSingular (K D : ℝ) := K*(D^2+D)
def fieldEnvelope (K D : ℝ) := leftField K+K+(K*radius+fieldSingular K D)

lemma fieldSingular_pos (hk : 0 < K) (hd : 0 < D) : 0 < fieldSingular K D := by
  unfold fieldSingular
  positivity

lemma fieldEnvelope_pos (hk : 0 < K) (hd : 0 < D) : 0 < fieldEnvelope K D := by
  have := radius_pos
  have := fieldSingular_pos hk hd
  have := leftField_pos hk
  unfold fieldEnvelope
  positivity

lemma Truncated.field (h : Truncated q a s x D) (p : Scale e a) (hk : 0 < K) :
    K*fieldRemainder q a s x ≤ K*a^6+fieldSingular K D*a^30/(q.pole-s)^2 := by
  have ha := p.pos
  have hd := h.pos
  have hr := (pow_pos ha 16).trans_le h.dist.1
  have hm := pow_le_pow_left₀ (mul_nonneg hr.le (abs_nonneg _)) h.mean 2
  rw [mul_pow,sq_abs] at hm
  have h₁ : a^32*x^2+|x-q.W s| ≤ (D^2+D)*a^30/(q.pole-s)^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hr)]
    linarith only [mul_le_mul_of_nonneg_left hm (pow_nonneg ha.le 32),h.error,
      mul_le_mul_of_nonneg_left (p.order (by decide : 30 ≤ 32)) (sq_nonneg D),
      mul_le_mul_of_nonneg_left (p.order (by decide : 30 ≤ 31)) hd.le]
  rw [fieldRemainder,add_assoc]
  exact (mul_le_mul_of_nonneg_left (add_le_add (p.order (by decide : 6 ≤ 13)) h₁)
    hk.le).trans_eq (by unfold fieldSingular; ring)

lemma Comparison.field_segment (h : Comparison q e a K t u δ) (l : LeftRange a K)
    (hs : s ∈ Icc (-64) t) (hd : 0 < D) (hd' : D*a ≤ 1)
    (hl : |q.logTerm e (-64)| ≤ (a^10)⁻¹)
    (hu : ∀ y ∈ Icc (-64) s, Truncated q a y (u y) D) :
    δ s ≤ fieldEnvelope K D*a^6 := by
  have hk := h.coeff.pos
  have ha := h.powers
  have ht := hs.1.trans hs.2
  let F := fieldSingular K D
  have hc : ContinuousOn (majorant q a K F) (Icc (-64) s) := fun y hy =>
    (majorant_deriv _ _ _ _ _ (h.before (hy.2.trans hs.2))).continuousAt.continuousWithinAt
  have h₁ := h.field (-64) ⟨by linarith only [l.long],ht⟩ s hs hl _ hc (by
    intro y hy
    have hx := hu y (Ioo_subset_Icc_self hy)
    exact ⟨(hx.small ha hd').2,_,majorant_deriv _ _ _ _ _ (h.before (hy.2.le.trans hs.2)),
      hx.field ha hk⟩)
  have h₂ := majorant_le ha h.coeff hk.le (fieldSingular_pos hk hd).le (hs.2.trans h.stop)
  have h₃ := (h.fixed l ⟨by linarith only [l.long],le_rfl⟩ ht).2.1
  unfold F at h₁
  unfold fieldEnvelope
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left (ha.order (by decide : 6 ≤ 9)) hk.le]

end FoldExit.Inner
