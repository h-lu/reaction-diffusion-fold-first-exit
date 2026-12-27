module

public import Solution.Tails.ChordBounds

@[expose] public section

/-! # Decreasing weight for a multiplier of the fast field -/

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


def multWeight (p : Model) (N : ℕ) (t : ℝ) := decay p N 2 t + 1/μ p N

lemma multWeight_pos (p : Model) (N : ℕ) (ht : 0 ≤ t) : 0 < multWeight p N t :=
  add_pos_of_pos_of_nonneg (decay_pos _ _ _ ht) (div_nonneg zero_le_one (mu_nonneg _ _))

lemma exponential_weight (p : Model) (N : ℕ) (ht : 0 ≤ t) :
    Real.exp (-μ p N*t)+1/μ p N ≤ 4*multWeight p N t := by
  have h := mul_nonneg (mu_nonneg p N) ht
  rw [multWeight,mul_add,neg_mul,Real.exp_neg,decay,inv_pow,← div_eq_mul_inv]
  apply add_le_add _ (le_mul_of_one_le_left (div_nonneg zero_le_one (mu_nonneg _ _)) (by norm_num))
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _),div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
  have hh := Real.add_one_le_exp (μ p N*t/2)
  rw [show μ p N*t = μ p N*t/2+μ p N*t/2 by ring,Real.exp_add]
  nlinarith only [pow_le_pow_left₀ (by linarith only [h] : 0 ≤ 1+μ p N*t)
    (by linarith only [hh] : 1+μ p N*t ≤ 2*Real.exp (μ p N*t/2)) 2]

lemma cap_weight (ht : 0 < t) (hl : 1 ≤ μ p N*t) :
    capCost p N t / q p N^2 ≤ 4*multWeight p N t := by
  have hq := q_pos p N
  have hm : 0 < μ p N := lt_of_le_of_ne (mu_nonneg _ _) (by
    intro he; rw [← he,zero_mul] at hl; norm_num at hl)
  rw [capCost,add_right_comm,add_div,multWeight,mul_add,add_comm (4*_)]
  apply add_le_add
  · rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hm]
    unfold q
    nlinarith only [hm,sq_nonneg (μ p N)]
  rw [decay,inv_pow,inv_pow,← div_eq_mul_inv,← one_div,div_div,← mul_pow,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1+μ p N*t)
    (show 1+μ p N*t ≤ 2*(t*q p N) by unfold q; linarith) 2
  nlinarith only [hh]

lemma bounded_weight (p : Model) (N : ℕ) (ht : 0 ≤ t) (hs : μ p N*t ≤ 1) :
    1 ≤ 16*multWeight p N t :=
  (show (1:ℝ) ≤ 16*decay p N 2 t by convert short_decay ht hs 2 using 2; norm_num).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (div_nonneg zero_le_one
      (mu_nonneg p N))) (by norm_num))

end FoldExit.Tails
