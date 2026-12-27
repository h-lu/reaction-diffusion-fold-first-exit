module

public import Solution.Tails.CutoffData

@[expose] public section

/-! # Products and tails of products in the closed Sobolev balls -/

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


def prodCost (p : Model) (k : ℕ) :=
  (2:ℝ)^((k:ℝ)+1) * (2*Real.sqrt 2 * Real.sqrt (∑' j, (q p j)⁻¹))

lemma prodCost_nn (p : Model) (k : ℕ) : 0 ≤ prodCost p k := by unfold prodCost; positivity

lemma sob_product (hL : 0 < p.L) (hw : Sob p k w A) (hy : Sob p k y C) :
    Sob p k (specMul p w y) (2*prodCost p k*A*C) := by
  obtain ⟨hs,hu⟩ := sob_iff.mp hw
  obtain ⟨ht,hv⟩ := sob_iff.mp hy
  have hh : (1:ℝ) ≤ (k:ℝ)+1 := by simp
  obtain ⟨_,hd,hb⟩ := (specMul_bound hL (zero_le_one.trans hh) _ _ hs ht).2 hh
  refine sob_iff.mpr ⟨hd,hb.trans ?_⟩
  rw [show 2*prodCost p k*A*C = prodCost p k * (A*C+A*C) by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul hw.norm hv (Real.sqrt_nonneg _) hw.nn)
    (mul_le_mul hu hy.norm (norm_nonneg _) hw.nn)) (prodCost_nn _ _)

lemma product_tail (hL : 0 < p.L) (hN : 2 ≤ N) (hw : Sob p k w A) (hy : Sob p k y C)
    (hw' : Sob p k (high (N/2) w) K) (hy' : Sob p k (high (N/2) y) L) :
    Sob p k (high N (specMul p w y)) (2*prodCost p k*(K*C+A*L)) := by
  obtain ⟨hs,hu⟩ := sob_iff.mp hw
  obtain ⟨ht,hv⟩ := sob_iff.mp hy
  have hp := sob_proj hw (N/2)
  have hh : (1:ℝ) ≤ (k:ℝ)+1 := by simp
  have hb := specMul_tail_half hL hh hN _ _ hs ht
  refine sob_iff.mpr ⟨(sob_iff.mp (high_bound (sob_product hL hw hy) N)).1,hb.trans ?_⟩
  rw [show 2*prodCost p k*(K*C+A*L) = prodCost p k * (K*C+K*C+A*L+A*L) by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add
    (mul_le_mul hw'.norm hv (Real.sqrt_nonneg _) hw'.nn)
    (mul_le_mul (sob_iff.mp hw').2 hy.norm (norm_nonneg _) hw'.nn))
    (mul_le_mul hp.norm (sob_iff.mp hy').2 (Real.sqrt_nonneg _) hp.nn))
    (mul_le_mul (sob_iff.mp hp).2 hy'.norm (norm_nonneg _) hp.nn)) (prodCost_nn _ _)

end FoldExit.Tails
