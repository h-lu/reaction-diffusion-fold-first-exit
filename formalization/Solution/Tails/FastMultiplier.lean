module

public import Solution.Tails.MultiplierWeight

public section

/-! # The fast-time tail estimate for a smooth reaction -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Tails
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner
variable {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
  {J : LagRates} {q₀ E : ℝ} {x : Input} {r : Run} {z : Contact} {m : Family}
open FoldExit.Smoothing
variable {l : ℕ} {b β θ : ℝ}
variable {φ : Reaction} {w' y' : X} {e' : ℝ}


lemma capCost_one (p : Model) (N : ℕ) (t : ℝ) : 1 ≤ capCost p N t :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (q_pos _ _).le)

lemma cap_reaction (hL : 0 < p.L) (hφ : regularOn φ R) (hC : 0 ≤ C)
    (hc : embedding p*C ≤ R) (k : ℕ) (ha : 0 ≤ A) : ∃ M ≥ (0:ℝ),
    ∀ {e t : ℝ} {w y : X}, Range p R C e w y → FastData p k w t A → Sob p (k+4) y A →
      0 ≤ t → ∀ N > 0, Sob p k (high N (react p φ e (proj N w) y)) (M*multWeight p N t) := by
  obtain ⟨L,hl,hb⟩ := tame_reaction hL hφ k hC hc
  obtain ⟨K,hk,hd⟩ := tame_reaction hL hφ (k+4) hC hc
  have hl' := zero_le_one.trans hl
  have hk' := zero_le_one.trans hk
  refine ⟨max (L*(1+A)*16) (K*(1+A)*4),le_max_of_le_left (by positivity),?_⟩
  intro e t w y h hw hy ht N hn
  have hp := (multWeight_pos p N ht).le
  have hq := q_pos p N
  have hu := (norm_proj_le N w).trans h.fast
  rcases le_total (μ p N*t) 1 with hs|hs
  · refine (high_bound (hb h.small hu h.slow (sob_proj hw.base N)
      (hy.drop (by omega))) N).mono ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
    rw [mul_assoc _ 16]
    exact le_mul_of_one_le_right (by positivity) (bounded_weight _ _ ht hs)
  have ht' : 0 < t := lt_of_le_of_ne ht (by intro he; rw [← he,mul_zero] at hs; norm_num at hs)
  have hc' := capCost_one p N t
  have hh := hd h.small hu h.slow (hw.cap ht' N hn)
    (hy.mono (le_mul_of_one_le_right ha hc'))
  refine (gain_tail (l:=2) hh N).mono ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)
  rw [mul_assoc _ 4]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cap_weight ht' hs) (by positivity))
  rw [← mul_div_assoc,mul_assoc K,add_mul,one_mul]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_left hc' _) hk') (by positivity)

theorem fast_multiplier (hL : 0 < p.L) (hφ : regularOn φ R) (hC : 0 ≤ C)
    (hc : embedding p*C ≤ R) (k : ℕ) (ha : 0 ≤ A) : ∃ M ≥ (0:ℝ),
    ∀ {e t : ℝ} {w y : X}, Range p R C e w y → FastData p k w t A → Sob p (k+4) y A →
      0 ≤ t → ∀ N > 0, Sob p k (high N (react p φ e w y)) (M*multWeight p N t) := by
  obtain ⟨L,hl,hb⟩ := cap_reaction hL hφ hC hc k ha
  obtain ⟨K,hk,hd⟩ := change_fast hL hφ hC hc k ha
  refine ⟨K*A*4+L,by positivity,?_⟩
  intro e t w y h hw hy ht N hn
  have hh : Range p R C e (proj N w) y :=
    ⟨hc,h.small,(norm_proj_le N w).trans h.fast,h.slow⟩
  have hr := hd hh h.fast (sob_proj hw.base N) (hy.drop (by omega)) hw.base (hw.tail N hn)
  have hs := sob_add (high_bound hr N) (hb h hw hy ht N hn)
  rw [← high_apply,← high_apply,← map_add,sub_add_cancel,high_apply] at hs
  refine hs.mono ?_
  rw [add_mul,mul_assoc _ 4,← mul_assoc K A]
  exact add_le_add (mul_le_mul_of_nonneg_left (exponential_weight p N ht) (by positivity)) le_rfl

end FoldExit.Tails
