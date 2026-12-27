module

public import Solution.Tails.CompactTails

public section

/-! # Approximation of nonlinear fields by compositions of finite projections -/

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
variable {U : Set Input} {δ : ℝ}

lemma field_lip (hL : 0 < p.L) (hφ : regularOn φ R) (hC : 0 ≤ C)
    (hc : embedding p*C ≤ R) (k : ℕ) (ha : 0 ≤ A) : ∃ M > (0:ℝ),
    ∀ {e K : ℝ} {w y w' y' : X}, Range p R C e w y → Range p R C e w' y' →
      Fields p k w y A → Fields p k w' y' A → Fields p k (w'-w) (y'-y) K →
      Sob p k (react p φ e w' y' - react p φ e w y) (M*K) := by
  obtain ⟨a,h₁,hu⟩ := chord_bound hL (hφ.partial (1,0,0)) hC hc k
  obtain ⟨b,h₂,hv⟩ := chord_bound hL (hφ.partial (0,1,0)) hC hc k
  have hp := prodCost_nn p k
  have := zero_le_one.trans h₁
  have := zero_le_one.trans h₂
  refine ⟨1+(2*prodCost p k*(a*(1+A))+2*prodCost p k*(b*(1+A))),by positivity,?_⟩
  intro e K w y w' y' h h' hw hw' hd
  have hx := hu h h' hw.fast hw.slow hw'.fast hw'.slow
  have hy := hv h h' hw.fast hw.slow hw'.fast hw'.slow
  rw [react_chord hL hφ h h',sub_self,zero_smul,add_zero,add_mul,add_mul,one_mul]
  exact (sob_add (sob_product hL hx hd.fast) (sob_product hL hy hd.slow)).mono
    (le_add_of_nonneg_left hd.fast.nn)

lemma proj_two (h : Sob p k w A) (hn : 0 < n) :
    Sob p (k+2) (proj n w) (A*q p n) := by
  refine ⟨mul_nonneg h.nn (q_pos _ _).le,fun N => ?_⟩
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.finite N) (sq_nonneg _))
  rw [weights,weights,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [proj_apply]
  split
  · rename_i hi
    rw [pow_add,mul_right_comm (q p i ^ k) (q p i ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (q_pos _ _).le
      (q_mono p (show i ≤ n by omega)) _) (mul_nonneg (pow_nonneg (q_pos _ _).le _) (sq_nonneg _))
  rw [zero_pow (by norm_num : 2 ≠ 0),mul_zero]
  have := q_pos p i
  positivity

lemma high_project (N n : ℕ) (w : X) : high N (proj n w) = proj n (high N w) := by
  ext j
  simp only [high_mode,proj_apply]
  split_ifs <;> rfl

lemma projected_tail (hL : 0 < p.L) (hφ : regularOn φ R) (hC : 0 ≤ C)
    (hc : embedding p*C ≤ R) (k : ℕ) (ha : 0 ≤ A) :
    ∃ M > (0:ℝ), ∃ L ≥ (1:ℝ), ∀ {n N : ℕ} {e K : ℝ} {w y : X}, 0 < n →
    Range p R C e w y → Fields p k w y A → Fields p k (high n w) (high n y) K →
      Sob p k (high N (react p φ e w y)) (M*K + L*(1+A*q p n)/q p N) := by
  obtain ⟨M,hm,hl⟩ := field_lip hL hφ hC hc k ha
  obtain ⟨L,h₁,hu⟩ := tame_reaction hL hφ (k+2) hC hc
  refine ⟨M,hm,L,h₁,?_⟩
  intro n N e K w y hn h hw hd
  have h' : Range p R C e (proj n w) (proj n y) :=
    ⟨hc,h.small,(norm_proj_le _ _).trans h.fast,(norm_proj_le _ _).trans h.slow⟩
  have hx := hl h' h ⟨sob_proj hw.fast _,sob_proj hw.slow _⟩ hw hd
  have hy := hu h'.small h'.fast h'.slow (proj_two hw.fast hn) (proj_two hw.slow hn)
  have hs := sob_add (high_bound hx N) (gain_tail (l:=1) hy N)
  rwa [← high_apply,← high_apply,← map_add,sub_add_cancel,high_apply,pow_one] at hs

end FoldExit.Tails
