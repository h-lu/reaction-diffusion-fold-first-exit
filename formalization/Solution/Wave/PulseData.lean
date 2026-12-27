module

public import Solution.Wave.PulseClock

@[expose] public section

/-! # Indistinguishable inputs at an omitted rank -/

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
open FoldExit.Inner

def datum (p : Model) (B : Box) (k : ℕ) (a : ℝ) : Input :=
  (flat (center p B.b) + lp.single 2 k a,flat B.b)

lemma datum_mem (p : Model) (k : ℕ) (ha : a ∈ Icc 0 B.r) (hd : 0 ≤ B.δ) :
    datum p B k a ∈ ball p B := by
  refine ⟨avg_flat _,?_,by simpa [datum] using hd⟩
  simpa [datum,lp.norm_single (by norm_num : 0 < (2:ENNReal)),Real.norm_eq_abs,abs_of_nonneg ha.1]
    using ha.2

lemma datum_same (hh : 1 ≤ p.h) (hk : 0 < k) (B : Box) (a b : ℝ) :
    data p k (datum p B k a) = data p k (datum p B k b) := by
  refine Prod.ext ?_ (by rfl)
  change proj k (down p (datum p B k a).1) = proj k (down p (datum p B k b).1)
  ext j
  by_cases hj : j = k
  · simp [hj,proj_apply,hk.ne']
  simp [proj_apply,down_mode hh,datum,Pi.single_eq_of_ne hj]

lemma datum_mean (hh : 1 ≤ p.h) (hk : 0 < k) (a : ℝ) (B : Box) :
    avg (down p (datum p B k a).1) = center p B.b := by
  rw [avg_down hh]
  simp [datum,avg,flat_apply,Pi.single_eq_of_ne hk.ne]

lemma datum_energy (hh : 1 ≤ p.h) (hk : 0 < k) (a : ℝ) (B : Box) (ht : 0 ≤ t) :
    coefficients p (heat p t (Q (down p (datum p B k a).1))) =
      lp.single 2 k (Real.exp (-μ p k*t)*(tail p k 0 * a)) := by
  ext j
  rw [coefficients_heat p ht, heat_apply p t ht,coefficients_apply,coef,Q_apply]
  by_cases hj : j = 0
  · simp [hj,hk.ne']
  rw [ite_eq_right hj,← coef,down_coef hh]
  by_cases h : j = k
  · simp [h,datum,flat_apply,hk.ne']
  simp [datum,flat_apply,hj,Pi.single_eq_of_ne h]

lemma datum_pulse (hh : 1 ≤ p.h) (hk : 0 < k) (ha : 0 ≤ a)
    (h : Entry S J q₀ 0 e (datum p B k a) z r) :
    mean r 0 = center p B.b ∧ Pulse p r (tail p k 0 * a) (μ p k) := by
  obtain ⟨hu,hv⟩ := h.stopped.mild le_rfl
  have h0 := hu.1
  rw [proj_zero] at h0
  refine ⟨by rw [mean,h0,datum_mean hh hk],mu_pos ip.rp.fc.fb.hL hk,
    mul_nonneg (tail_pos p k 0).le ha,?_,?_⟩
  · rw [hv.1,proj_zero]
    change Q (down p (flat B.b)) = 0
    rw [down_flat hh,Q,avg_flat,sub_self]
  intro t ht
  rw [free,h0,← coefficients_norm,datum_energy hh hk _ _ ht,lp.norm_single
      (by norm_num : 0 < (2:ENNReal)),Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg (tail_pos _ _ _).le ha)),mul_comm]

lemma center_neg (h : IncomingBox ip B m E D S J q₀) : center p B.b < 0 := by
  obtain ⟨_,hc,_⟩ := roots_unique ip.rp.fc h.hb.1
    (lt_min (h.hb.2.trans_le ip.rp.hb_max_Vc) (h.hb.2.trans_le ip.rp.hb_max_Ac))
  exact hc.2.trans (neg_neg_of_pos (half_pos (Real.sqrt_pos.mpr h.hb.1)))

end FoldExit.Wave
