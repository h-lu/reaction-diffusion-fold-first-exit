module

public import Solution.Tails.SlowDecay

public section

/-! # Diffusive gain for the forced part alone -/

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

lemma high_forced (hL : 0 < p.L) (hN : 0 < N) (hd : 0 < d) (ht : s ≤ t) (hC : 0 ≤ C)
    (h : mild p n d s (Icc s t) w f u) (hb : ∀ x ∈ Icc s t, Sob p k (high N (f x)) (d*C)) :
    Sob p k (high N (u t - heat p (d*(t-s)) w)) (C/μ p N) := by
  obtain ⟨_,hi,he⟩ := h.2.2 t (right_mem_Icc.mpr ht)
  rw [he,add_sub_cancel_left,← high_apply]
  apply of_lift
  intro m
  let H := (lift p m k).comp (highMap N)
  change ‖H _‖ ≤ _
  rw [← H.intervalIntegral_comp_comm hi]
  calc
    _ ≤ ∫ x in s..t, Real.exp (-(μ p N*d)*(t-x)) * (d*C) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ ?_)
        ((show Continuous (fun x => Real.exp (-(μ p N*d)*(t-x)) * (d*C)) by fun_prop).intervalIntegrable _ _)
      intro x hx
      dsimp only [H,ContinuousLinearMap.comp_apply]
      rw [high_apply,← neg_mul, mul_assoc]
      exact lift_bound (high_decay (hb x (Ioc_subset_Icc_self hx)) (mul_nonneg hd.le (sub_nonneg.mpr hx.2))) _
    _ ≤ _ := by
      have hμ := mu_pos hL hN
      have he := intervalIntegral.integral_comp_sub_left (fun x => Real.exp (-(μ p N*d)*x)) t
        (a:=s) (b:=t)
      rw [sub_self] at he
      rw [intervalIntegral.integral_mul_const,he]
      exact (mul_le_mul_of_nonneg_right (int_exp_neg_le (mul_pos hμ hd)) (mul_nonneg hd.le hC)).trans_eq
        (by field_simp)

lemma high_mild (hL : 0 < p.L) (hN : 0 < N) (hd : 0 < d) (ht : s ≤ t) (hC : 0 ≤ C)
    (h : mild p n d s (Icc s t) w f u) (hw : Sob p k (high N w) A)
    (hb : ∀ x ∈ Icc s t, Sob p k (high N (f x)) (d*C)) :
    Sob p k (high N (u t)) (Real.exp (-μ p N*(d*(t-s)))*A + C/μ p N) := by
  have hr := sob_add (high_decay hw (mul_nonneg hd.le (sub_nonneg.mpr ht)))
    (high_forced hL hN hd ht hC h hb)
  rwa [← high_apply,← high_apply,← map_add,add_sub_cancel,high_apply] at hr

end FoldExit.Tails
