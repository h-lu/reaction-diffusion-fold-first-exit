module

public import Solution.Tails.SpectralTail

@[expose] public section

/-! # A single tail bound before and after the initial diffusion interval -/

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

def decay (p : Model) (N l : ℕ) (θ : ℝ) := (1+μ p N*θ)⁻¹ ^ l

lemma decay_pos (p : Model) (N l : ℕ) (ht : 0 ≤ θ) : 0 < decay p N l θ :=
  pow_pos (inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mu_nonneg _ _) ht))) _

lemma decay_le (p : Model) (N l : ℕ) (ht : 0 ≤ θ) : decay p N l θ ≤ 1 := by
  have h := mul_nonneg (mu_nonneg p N) ht
  unfold decay
  exact pow_le_one₀ (by positivity)
    ((inv_le_one₀ (by positivity)).mpr (le_add_of_nonneg_right h))

lemma short_decay (ht : 0 ≤ θ) (h : μ p N*θ ≤ 1) (l : ℕ) :
    1 ≤ 4^l * decay p N l θ := by
  have hp := mul_nonneg (mu_nonneg p N) ht
  rw [decay,← mul_pow,← div_eq_mul_inv]
  exact one_le_pow₀ ((one_le_div (by positivity)).mpr (by linarith only [h]))

lemma long_decay (ht : 0 < θ) (h : 1 ≤ μ p N*θ) (l : ℕ) :
    factor (θ/2) ^ (2*l) / q p N ^ l ≤ 4^l * decay p N l θ := by
  have hm := mu_nonneg p N
  have hq := q_pos p N
  rw [factor,pow_mul,inv_pow,Real.sq_sqrt (half_pos ht).le,← div_pow,decay,← mul_pow,
    ← div_eq_mul_inv]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [div_le_div_iff₀ (by positivity) (by positivity),inv_mul_le_iff₀ (half_pos ht)]
  unfold q
  linarith only [h,ht]

lemma matching_tail (hC : 0 ≤ C) (h₀ : Sob p k w C) (ht : θ ∈ Icc (0:ℝ) 1)
    (h : 0 < θ → Sob p (k+2*l) w (C*factor (θ/2)^(2*l))) (N : ℕ) :
    Sob p k (high N w) ((C*4^l) * decay p N l θ) := by
  rw [mul_assoc]
  rcases le_total (μ p N*θ) 1 with hs|hs
  · exact (high_bound h₀ _).mono (le_mul_of_one_le_right hC (short_decay ht.1 hs l))
  have hθ := lt_of_le_of_ne ht.1 (by rintro rfl; norm_num at hs)
  refine (gain_tail (h hθ) N).mono ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (long_decay hθ hs _) hC

end FoldExit.Tails
