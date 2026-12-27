module

public import Solution.Leakage.RestartInterval

public section

/-! # Damped comparison on an arbitrary subinterval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Recovery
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
open FoldExit.Tails
variable {γ α c d₀ : ℝ} {r' : Run}
open FoldExit.LocalFlow
variable {v₀ u₀ z₀ w₀ : X}
open FoldExit.Dual
variable {F G H U₁ V₁ F₁ G₁ : ℝ → ℝ} {σ τ η₀ : ℝ}
open FoldExit.Convolution
variable {P : ℝ × ℝ → Prop} {B₁ B₂ A₁ A₂ : ℝ}
variable {i₁ i₂ : Kind}
variable {I : Branch}
open FoldExit.Leakage

lemma unshifted_ineq (h : mild p n 1 s (Icc s T) w f u) (hc : ContinuousOn f (Icc s T))
    (hb : ∀ x ∈ Icc s T, ‖f x - (-γ) • u x‖ ≤ γ/2 * ‖u x‖ + A) (ht : t ∈ Icc s T) :
    Real.exp (γ*t)*‖u t‖ ≤ Real.exp (γ*s)*‖w‖ + (∫ x in s..t, Real.exp (γ*x)*A)
      + γ/2 * (∫ x in s..t, Real.exp (γ*x)*‖u x‖) := by
  have hs := sub_nonneg.mpr ht.1
  have he := mild_shift (m:=-γ) (ht.1.trans ht.2) h hc t ht
  have h₁ : IntervalIntegrable (fun x => Real.exp (γ*x)*A) volume s t :=
    (by fun_prop : Continuous (fun x => Real.exp (γ*x)*A)).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun x => γ/2*(Real.exp (γ*x)*‖u x‖)) volume s t :=
    (((show Continuous (fun x => Real.exp (γ*x)) by fun_prop).continuousOn.mul
      (h.2.1.mono (Icc_subset_Icc_right ht.2)).norm).const_mul _).intervalIntegrable_of_Icc ht.1
  rw [he,add_assoc,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add h₁ h₂]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le).trans
  rw [mul_add]
  apply add_le_add
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← mul_assoc,← Real.exp_add,
      show γ*t + -γ*(t-s) = γ*s by ring]
    exact mul_le_mul_of_nonneg_left (norm_heat_le _ hs _) (Real.exp_pos _).le
  rw [← Real.norm_of_nonneg (Real.exp_pos (γ*t)).le,← norm_smul,← intervalIntegral.integral_smul]
  refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ ?_) (h₁.add h₂)
  intro x hx
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _),← mul_assoc,← Real.exp_add,show γ*t + -γ*(t-x) = γ*x by ring]
  exact (mul_le_mul_of_nonneg_left ((norm_heat_le p (sub_nonneg.mpr hx.2) _).trans
    (hb _ ⟨hx.1.le,hx.2.trans ht.2⟩)) (Real.exp_pos _).le).trans_eq (by ring)

lemma damped (hγ : 0 < γ) (ha : 0 ≤ A) (h : mild p n 1 s (Icc s T) w f u)
    (hc : ContinuousOn f (Icc s T))
    (hb : ∀ x ∈ Icc s T, ‖f x - (-γ) • u x‖ ≤ γ/2 * ‖u x‖ + A) (ht : t ∈ Icc s T) :
    ‖u t‖ ≤ Real.exp (-(γ/2)*(t-s))*‖w‖ + 2/γ*A := by
  have hi : Continuous (fun x => Real.exp (γ*x)) := by fun_prop
  have hh := gronwall_forcing_exp (u:=fun x => Real.exp (γ*x)*‖u x‖)
    (g:=fun x => Real.exp (γ*x)*A) (ht.1.trans ht.2) (half_pos hγ)
    (hi.continuousOn.mul h.2.1.norm) (hi.mul continuous_const).continuousOn
    (fun _ ht => unshifted_ineq h hc hb ht) t ht
  have he := mul_le_mul_of_nonneg_left hh (Real.exp_pos (-(γ*t))).le
  rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul,mul_add,
    ← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add,
    show -(γ*t) + γ/2*(t-s) + γ*s = -(γ/2)*(t-s) by ring,← intervalIntegral.integral_const_mul] at he
  refine he.trans (add_le_add le_rfl ?_)
  have h₀ (x : ℝ) : Real.exp (-(γ*t))*(Real.exp (γ/2*(t-x))*(Real.exp (γ*x)*A)) =
      Real.exp (-(γ/2)*(t-x))*A := by
    rw [← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add]
    congr 2
    ring
  simp_rw [h₀]
  have h₁ := intervalIntegral.integral_comp_sub_left (fun x => Real.exp (-(γ/2)*x))
    t (a:=s) (b:=t)
  rw [sub_self] at h₁
  rw [intervalIntegral.integral_mul_const,h₁]
  exact (mul_le_mul_of_nonneg_right (int_exp_neg_le (half_pos hγ)) ha).trans_eq (by ring)

end FoldExit.Recovery
