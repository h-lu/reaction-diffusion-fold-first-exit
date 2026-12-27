module

public import Solution.Estimate.ReducedBound
public import Solution.Observation.Earlier

public section

/-! # Combining the two lower bounds for simultaneous observations -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Estimate
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {D : Box} {n k j d : ℕ} {m : Family} {x y : Input}
    {u v w : Exit} {α β s t c C e E r K L M : ℝ} {a b : Terms} {A : Airy} {F : ℕ → Input → Exit}
open FoldExit.Observation
variable {o : Obs} {N : ℕ}

lemma tail_pos (p : Model) (n j : ℕ) : 0 < tail p n j := q_rpow_pos _ _ _

lemma scale_pos (p : Model) (k d : ℕ) (he : 0 < e) (cap : Bool) (o : Obs) :
    0 < scale p k d e cap o := by
  have hr := resolution_pos p k d he.le
  have hs : 0 < (if cap then min 1 (resolution p k d e/e) else resolution p k d e/e) := by
    split
    · exact lt_min one_pos (div_pos hr he)
    exact div_pos hr he
  cases o
  · exact hr
  · exact hr
  · exact hr
  · exact add_pos (tail_pos _ _ _) hs
  · exact add_pos (tail_pos _ _ _) hs

lemma saturation (hc : 0 ≤ c) (he : 0 < e) (hr : 0 ≤ r) (ht : c*r ≤ t) :
    min 1 c * min 1 (r/e) ≤ min 1 (t/e) := by
  apply le_min
  · exact (mul_le_of_le_one_right (le_min zero_le_one hc) (min_le_left _ _)).trans
      (min_le_left _ _)
  have h₁ := mul_le_mul (min_le_right 1 c) (min_le_right 1 (r/e))
    (le_min zero_le_one (div_nonneg hr he.le)) hc
  rw [← mul_div_assoc] at h₁
  exact h₁.trans (div_le_div_of_nonneg_right ht he.le)

lemma split_lower {f : Input → ℝ} (hc : 0 < c) (h₁ : 2*c ≤ K) (h₂ : 2*c ≤ L)
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hx : ∃ x ∈ ball p D, K*r ≤ f x) (hy : ∃ x ∈ ball p D, L*s ≤ f x) :
    ∃ x ∈ ball p D, c*(r+s) ≤ f x := by
  rcases le_total s r with h|h
  · obtain ⟨x,hx,hx'⟩ := hx
    exact ⟨x,hx,by linarith only [hx',mul_le_mul_of_nonneg_right h₁ hr,
      mul_le_mul_of_nonneg_left h hc.le]⟩
  obtain ⟨y,hy,hy'⟩ := hy
  exact ⟨y,hy,by linarith only [hy',mul_le_mul_of_nonneg_right h₂ hs,
    mul_le_mul_of_nonneg_left h hc.le]⟩

lemma simultaneous (hh : 1 ≤ p.h) (hu : realizes p D m E)
    (he : e ∈ Ioo 0 E) (hr : 0 < D.r) (hd : 0 < D.δ) (hp : 0 < D.ρ)
    (hn : 0 < n) (hj : j ≤ 1) (h : riseWindow p D m e)
    (hc : 0 < c) (hs : 0 < s) (h₁ : 2*c ≤ D.r) (h₂ : 2*c ≤ rise D.ρ*min 1 s)
    (ht : ∃ x ∈ ball p D, s*resolution p n d e ≤ discrepancy p n m .time e x) :
    ∃ x ∈ ball p D, c*(tail p n j+min 1 (resolution p n d e/e)) ≤ sync p n m j e x := by
  have h₀ := resolution_pos p n d he.1.le
  refine split_lower hc h₁ h₂ (tail_pos _ _ _).le
    (le_min zero_le_one (div_pos h₀ he.1).le) (sync_tail hh hu he hr.le hd.le hn hj) ?_
  obtain ⟨x,hx,ht⟩ := ht
  refine ⟨x,hx,?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (saturation hs.le he.1 h₀.le ht)
    (rise_pos hp).le).trans (sync_earlier hu he hx h _ _)

end FoldExit.Estimate
