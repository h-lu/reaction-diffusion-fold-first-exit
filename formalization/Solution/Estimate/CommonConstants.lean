module

public import Solution.Estimate.SharpSync

@[expose] public section

/-! # Common comparison constants for all observations and for prediction -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Estimate
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {D : Box} {n k j d : ℕ} {m : Family} {x y : Input}
    {u v w : Exit} {α β s t c C e E r K L M : ℝ} {a b : Terms} {A : Airy} {F : ℕ → Input → Exit}
open FoldExit.Observation
variable {o : Obs} {N : ℕ}

def lower (D : Box) (s : ℝ) := min (s/4) (min (D.r/2) (rise D.ρ*min 1 (s/2)/2))

lemma lower_pos (hp : 0 < D.ρ) (hr : 0 < D.r) (hs : 0 < s) : 0 < lower D s := by
  have := rise_pos hp
  unfold lower
  positivity

lemma lower_exit {f : Input → ℝ} (hl : c ≤ s) (h : ∀ x ∈ ball p D, discrepancy p n m .time e x ≤ f x)
    (h₀ : 0 ≤ r) (ht : ∃ x ∈ ball p D, s*r ≤ discrepancy p n m .time e x) :
    ∃ x ∈ ball p D, c*r ≤ f x := by
  obtain ⟨x,hx,hx'⟩ := ht
  exact ⟨x,hx,(mul_le_mul_of_nonneg_right hl h₀).trans (hx'.trans (h x hx))⟩

lemma all_lower (hh : 1 ≤ p.h) (hu : realizes p D m E)
    (he : e ∈ Ioo 0 E) (hr : 0 < D.r) (hd : 0 < D.δ) (hp : 0 < D.ρ)
    (hn : 0 < n) (h : riseWindow p D m e) (hs : 0 < s)
    (ht : ∃ x ∈ ball p D, s/2*resolution p n d e ≤ discrepancy p n m .time e x)
    (o : Obs) :
    ∃ x ∈ ball p D, lower D s*scale p n d e true o ≤ discrepancy p n m o e x := by
  have hl : lower D s ≤ s/2 := (min_le_left _ _).trans (by linarith)
  have ht₀ := (resolution_pos p n d he.1.le).le
  have h₁ : 2*lower D s ≤ D.r := by
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have h₂ : 2*lower D s ≤ rise D.ρ*min 1 (s/2) := by
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp ((min_le_right _ _).trans (min_le_right _ _))
  cases o
  · exact lower_exit hl (fun _ _ => le_rfl) ht₀ ht
  · exact lower_exit hl (fun _ hx => (exit_order hu hx he n).1) ht₀ ht
  · exact lower_exit hl (fun _ hx => (exit_order hu hx he n).1.trans (exit_order hu hx he n).2) ht₀ ht
  · exact simultaneous hh hu he hr hd hp hn (by decide : 0 ≤ 1) h
      (lower_pos hp hr hs) (half_pos hs) h₁ h₂ ht
  exact simultaneous hh hu he hr hd hp hn le_rfl h (lower_pos hp hr hs) (half_pos hs) h₁ h₂ ht

lemma predict (hL : 0 < p.L) (hu : realizes p D m E) (he : e ∈ Ioo 0 E) (hs : 0 < s)
    (hs' : separated p n m e (ball p D) (s*resolution p n d e))
    (hb : ∀ x ∈ ball p D, discrepancy p n m .time e x ≤ C*resolution p n d e) :
    minimax p n D m e (lower D s) C (resolution p n d e) := by
  obtain ⟨ht,hp⟩ := hs'.minimax hL hu he hb
  refine ⟨fun rule => ?_,hp⟩
  obtain ⟨x,hx,hx'⟩ := ht rule
  have hl : lower D s ≤ s/2 := (min_le_left _ _).trans (by linarith)
  exact ⟨x,hx,(mul_le_mul_of_nonneg_right hl (resolution_pos p n d he.1.le).le).trans hx'⟩

end FoldExit.Estimate
