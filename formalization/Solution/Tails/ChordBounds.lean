module

public import Solution.Tails.ChordIdentity

public section

/-! # Bounds for segment averages and differences in arbitrary order -/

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


lemma chord_bound (hL : 0 < p.L) (hφ : regularOn φ R) (hC : 0 ≤ C)
    (hc : embedding p*C ≤ R) (k : ℕ) : ∃ M ≥ (1:ℝ),
    ∀ {e e' A : ℝ} {w y w' y' : X}, Range p R C e w y → Range p R C e' w' y' →
      Sob p k w A → Sob p k y A → Sob p k w' A → Sob p k y' A →
      Sob p k (chord p φ e w y e' w' y') (M*(1+A)) := by
  obtain ⟨M,hm,hb⟩ := tame_reaction hL hφ k hC hc
  refine ⟨M,hm,?_⟩
  intro e e' A w y w' y' h h' hw hy hw' hy'
  refine sob_integral (between_cont hL hφ h h') ?_
  intro s hs
  have hr := h.mix h' hs
  exact hb hr.small hr.fast hr.slow (mix_sob hw hw' hs) (mix_sob hy hy' hs)

lemma zero_sob (p : Model) (k : ℕ) (hC : 0 ≤ C) : Sob p k 0 C := by
  apply of_lift
  intro N
  rwa [map_zero,norm_zero]

lemma change_parameter (hL : 0 < p.L) (hφ : regularOn φ R) (hC : 0 ≤ C)
    (hc : embedding p*C ≤ R) (k : ℕ) (ha : 0 ≤ A) : ∃ M ≥ (1:ℝ),
    ∀ {e e' : ℝ} {w y : X}, Range p R C e w y → |e'| ≤ R → Sob p k w A → Sob p k y A →
      Sob p k (react p φ e' w y - react p φ e w y) (M*|e'-e|) := by
  obtain ⟨M,hm,hb⟩ := chord_bound hL (hφ.partial (0,0,1)) hC hc k
  refine ⟨M*(1+A),one_le_mul_of_one_le_of_one_le hm (le_add_of_nonneg_right ha),?_⟩
  intro e e' w y h he hw hy
  have h' : Range p R C e' w y := ⟨hc,he,h.fast,h.slow⟩
  have hz (u : X) : specMul p u 0 = 0 := values_ext hL (fun x _ => by
    rw [value_specMul hL,value_zero,mul_zero])
  rw [react_chord hL hφ h h',sub_self,sub_self,hz,hz,zero_add,zero_add,mul_comm]
  exact sob_smul (hb h h' hw hy hw hy) _

lemma change_fast (hL : 0 < p.L) (hφ : regularOn φ R) (hC : 0 ≤ C)
    (hc : embedding p*C ≤ R) (k : ℕ) (ha : 0 ≤ A) : ∃ M ≥ (0:ℝ),
    ∀ {e K : ℝ} {w y w' : X}, Range p R C e w y → ‖w'‖ ≤ C →
      Sob p k w A → Sob p k y A → Sob p k w' A → Sob p k (w'-w) K →
      Sob p k (react p φ e w' y - react p φ e w y) (M*K) := by
  obtain ⟨M,hm,hb⟩ := chord_bound hL (hφ.partial (1,0,0)) hC hc k
  have hp := prodCost_nn p k
  refine ⟨2*prodCost p k*(M*(1+A)),by have := zero_le_one.trans hm; positivity,?_⟩
  intro e K w y w' h he hw hy hw' hk
  have h' : Range p R C e w' y := ⟨hc,h.small,he,h.slow⟩
  have hz (u : X) : specMul p u 0 = 0 := values_ext hL (fun x _ => by
    rw [value_specMul hL,value_zero,mul_zero])
  rw [react_chord hL hφ h h',sub_self,sub_self,hz,zero_smul,add_zero,add_zero]
  exact sob_product hL (hb h h' hw hy hw' hy) hk

end FoldExit.Tails
