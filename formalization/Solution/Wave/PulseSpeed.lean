module

public import Solution.Wave.PulseBound

@[expose] public section

/-! # The forcing of the mean by a fast mode -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Wave
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate MeasureTheory
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t s T C c K E : ℝ} {n k : ℕ} {x y : Input} {m : Family} {z z' : Contact}
    {r r' : Run} {v w : X} {u u' f g : ℝ → X} {d : ℝ → ℝ}
variable {R L M a b δ α l σ : ℝ} {u₀ v₀ : X}

variable {A : ℝ}

def speedCost (M T : ℝ) := (1/4 + (M^2+M)) * (pulseCost M T)^2

lemma speedCost_nn (hM : 1 ≤ M) (T : ℝ) : 0 ≤ speedCost M T := by
  have := zero_le_one.trans hM
  unfold speedCost
  positivity

lemma force_algebra {a b d u : ℝ} (hM : 0 ≤ M) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hu' : u ≤ a+d) (h : d+b ≤ C) :
    u^2/8 - (1/4+(M^2+M))*C^2 ≤ a^2/4 - (M^2+M)*b^2 := by
  have hd' := pow_le_pow_left₀ hd ((le_add_of_nonneg_right hb).trans h) 2
  have hb' := pow_le_pow_left₀ hb ((le_add_of_nonneg_left hd).trans h) 2
  linarith only [pow_le_pow_left₀ hu hu' 2,sq_nonneg (a-d),hd',
    mul_le_mul_of_nonneg_left hb' (add_nonneg (sq_nonneg M) hM)]

lemma Pulse.speed (W : WorkingWindow ip R M) (h : Entry S J q₀ n e x z r)
    (he : e < R) (he' : e ≤ 1) (hw : Pulse p r A L) (hT : r.t ≤ T) (ht : t ∈ Icc 0 r.t) :
    A^2/8 * Real.exp (-(2*L)*t) - speedCost M T * (A/L)^2 ≤
      avg (F p n e (r.u t) (r.v t)) - p.f (meanState (r.u t) (r.v t) e) := by
  have hf := energy_triangle p (Q (r.u t)) (free p r t - Q (r.u t))
  rw [add_sub_cancel,← coefficients_norm p (_ - _),map_sub,norm_sub_rev,← map_sub,
    coefficients_norm] at hf
  have hu := force_algebra (zero_le_one.trans W.scalar.one)
    (spatial_nonneg _ _ _) (spatial_nonneg _ _ _) (spatial_nonneg _ _ _) hf
    (hw.bound W h he he' hT ht)
  rw [hw.fast t ht.1,mul_pow,← Real.exp_nat_mul] at hu
  refine le_trans ?_ (hu.trans (mean_speed ip.rp.fc.fb.hL W.scalar (W.range h he ht)))
  unfold speedCost
  rw [show (↑(2:ℕ) : ℝ)*(-L*t) = -(2*L)*t by push_cast; ring]
  exact le_of_eq (by ring)

lemma energy_vanish (h : spatial p 0 v ≤ 0) : v = 0 := by
  rw [← coefficients_norm] at h
  have h := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  exact coefficients_injective p (h.trans (map_zero _).symm)

lemma Pulse.flat (W : WorkingWindow ip R M) (h : Entry S J q₀ n e x z r)
    (he : e < R) (he' : e ≤ 1) (hw : Pulse p r 0 L) (ht : t ∈ Icc 0 r.t) :
    r.u t = FoldExit.flat (avg (r.u t)) ∧ r.v t = FoldExit.flat (avg (r.v t)) := by
  have hf := hw.fast t ht.1
  rw [zero_mul] at hf
  have hb := hw.bound W h he he' le_rfl ht
  unfold remainder at hb
  rw [zero_div,mul_zero,energy_vanish hf.le,sub_zero] at hb
  exact ⟨sub_eq_zero.mp (energy_vanish ((le_add_of_nonneg_right (spatial_nonneg _ _ _)).trans hb)),
    sub_eq_zero.mp (energy_vanish ((le_add_of_nonneg_left (spatial_nonneg _ _ _)).trans hb))⟩

end FoldExit.Wave
