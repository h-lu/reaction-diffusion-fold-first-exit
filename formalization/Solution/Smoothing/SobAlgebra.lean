module

public import Solution.Smoothing.FiniteLift

public section

/-! # Operations on closed balls of additional regularity -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Smoothing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}

lemma sob_add (ha : Sob p k w A) (hb : Sob p k y C) : Sob p k (w+y) (A+C) := by
  apply of_lift
  intro N
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (lift_bound ha N) (lift_bound hb N))

lemma sob_sub (ha : Sob p k w A) (hb : Sob p k y C) : Sob p k (w-y) (A+C) := by
  apply of_lift
  intro N
  rw [map_sub]
  exact (norm_sub_le _ _).trans (add_le_add (lift_bound ha N) (lift_bound hb N))

lemma sob_smul (ha : Sob p k w A) (c : ℝ) : Sob p k (c • w) (|c| * A) := by
  apply of_lift
  intro N
  rw [map_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (lift_bound ha N) (abs_nonneg _)

lemma sob_heat (ha : Sob p k w A) (ht : 0 ≤ t) : Sob p k (heat p t w) A := by
  apply of_lift
  intro N
  rw [lift_heat _ _ _ ht]
  exact (norm_heat_le p ht _).trans (lift_bound ha _)

lemma sob_proj (ha : Sob p k w A) (n : ℕ) : Sob p k (proj n w) A := by
  apply of_lift
  intro N
  rw [lift_proj]
  exact (norm_proj_le _ _).trans (lift_bound ha _)

lemma sob_flat (p : Model) (k : ℕ) (a : ℝ) : Sob p k (flat a) |a| := by
  apply of_lift
  intro N
  by_cases hn : N = 0
  · rw [hn,show lift p 0 k (flat a) = 0 by ext j; simp [lift_apply,multiplier],norm_zero]
    exact abs_nonneg _
  have he : lift p N k (flat a) = flat a := by
    ext j
    by_cases hj : j = 0
    · simp [lift_apply,hj,multiplier,q_zero,Nat.pos_of_ne_zero hn]
    simp [lift_apply,flat_apply,hj]
  rw [he,Spectral.norm_flat]

lemma sob_Q (ha : Sob p k w A) : Sob p k (Q w) A := by
  apply of_lift
  intro N
  have he : lift p N k (Q w) = Q (lift p N k w) := by
    ext j
    simp [lift_apply,Q_apply]
  rw [he]
  exact (norm_Q_le _).trans (lift_bound ha _)

lemma down_weight (hh : 1 ≤ p.h) (w : X) (j : ℕ) :
    q p j ^ (p.h-1) * down p w j ^ 2 = w j ^ 2 := by
  rw [← downCLM_eq_down hh,downCLM,diagCLM_apply,mul_pow,← mul_assoc,inv_pow,
    ← Real.rpow_mul_natCast (q_pos p j).le,
    show ((↑p.h-1:ℝ)/2)*(↑(2:ℕ):ℝ) = ↑(p.h-1:ℕ) by rw [Nat.cast_sub hh]; push_cast; ring,
    Real.rpow_natCast]
  have := q_pos p j
  field_simp

lemma sob_down (hh : 1 ≤ p.h) (w : X) : Sob p (p.h-1) (down p w) ‖w‖ := by
  refine ⟨norm_nonneg _,fun N => ?_⟩
  simp_rw [weights,down_weight hh, norm_sq_eq_tsum]
  exact (summable_sq w).sum_le_tsum _ (fun _ _ => sq_nonneg _)

end FoldExit.Smoothing
