module

public import Solution.Estimate.LeadingLimit

@[expose] public section

/-! # Fixed-rank inner limit and transfer of two-sided time estimates -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Estimate
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {D : Box} {n k j d : ℕ} {m : Family} {x y : Input}
    {u v w : Exit} {α β s t c C e E r K L M : ℝ} {a b : Terms} {A : Airy} {F : ℕ → Input → Exit}

lemma normalized_limit (h : expansion p D m A F E) (hE : 0 < E) (hx : x ∈ ball p D) (n : ℕ) :
    Tendsto (normalized p n m x) (𝓝[>] 0) (𝓝 (reducedRatio p n D m (down p x.2))) :=
  ((actual_limit h hE hx 0).sub (actual_limit h hE hx n)).const_smul _

def reducedTime (p : Model) (m : Family) (n : ℕ) (x : Input) :=
  |(contact p n m x).T - (contact p 0 m x).T|

lemma time_limit (h : expansion p D m A F E) (hE : 0 < E) (hx : x ∈ ball p D) (n : ℕ) :
    Tendsto (fun e => discrepancy p n m .time e x) (𝓝[>] 0) (𝓝 (reducedTime p m n x)) :=
  ((actual_limit h hE hx n).fst_nhds.sub (actual_limit h hE hx 0).fst_nhds).abs

lemma resolution_limit (p : Model) (n d : ℕ) :
    Tendsto (resolution p n d) (𝓝[>] 0) (𝓝 (rate p n d)) := by
  have he : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  unfold resolution
  simpa only [zero_div,add_zero] using
    (he.div_const (q p n^(p.h+1))).const_add (rate p n d)

lemma time_upper (h : expansion p D m A F E) (hE : 0 < E) (hx : x ∈ ball p D)
    (ht : ∀ᶠ e in 𝓝[>] (0:ℝ), discrepancy p n m .time e x ≤ C*resolution p n d e) :
    reducedTime p m n x ≤ C*rate p n d :=
  le_of_tendsto_of_tendsto (time_limit h hE hx n) ((resolution_limit p n d).const_mul C) ht

lemma time_lower (h : expansion p D m A F E) (hE : 0 < E) (hc : 0 < c)
    (ht : ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ x ∈ ball p D, c*resolution p n d e ≤ discrepancy p n m .time e x) :
    ∃ x ∈ ball p D, c/2*rate p n d ≤ reducedTime p m n x := by
  have hs : 0 < c*rate p n d/4 := by have := rate_pos p n d; positivity
  obtain ⟨e,he,hu,x,hx,hx'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hE)).and
    ((uniform_base h hE hs).and ht)).exists
  refine ⟨x,hx,?_⟩
  have h₁ : |(actual n m e x).1-(contact p n m x).T| ≤ c*rate p n d/4 :=
    (time _).trans (hu n x hx)
  have h₂ : |(actual 0 m e x).1-(contact p 0 m x).T| ≤ c*rate p n d/4 :=
    (time _).trans (hu 0 x hx)
  have h₃ : c*rate p n d ≤ |(actual n m e x).1-(actual 0 m e x).1| :=
    (mul_le_mul_of_nonneg_left (resolution_ge p n d he.1.le) hc.le).trans hx'
  unfold reducedTime
  rw [abs_sub_comm] at h₂
  linarith only [h₁,h₂,h₃,abs_sub_le (actual n m e x).1 (contact p n m x).T (actual 0 m e x).1,
    abs_sub_le (contact p n m x).T (contact p 0 m x).T (actual 0 m e x).1]

end FoldExit.Estimate
