module

public import Solution.Recovery.DampedBound

@[expose] public section

/-! # A stable pair on a subinterval with bounded forcing errors -/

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

lemma slow_mild_norm (he : 0 < e) (h : mild p n e s (Icc s T) w f u)
    (hb : ∀ x ∈ Icc s T, ‖f x‖ ≤ e*A) (ht : t ∈ Icc s T) :
    ‖u t‖ ≤ ‖w‖ + e*(t-s)*A := by
  rw [(h.2.2 t ht).2.2]
  refine (norm_add_le _ _).trans (add_le_add
    (norm_heat_le _ (mul_nonneg he.le (sub_nonneg.mpr ht.1)) _) ?_)
  apply le_trans _ (le_of_eq (show (∫ _ in s..t, e*A) = e*(t-s)*A by
    rw [intervalIntegral.integral_const,smul_eq_mul]; ring))
  refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ ?_) intervalIntegrable_const
  intro x hx
  exact (norm_heat_le p (mul_nonneg he.le (sub_nonneg.mpr hx.2)) _).trans
    (hb _ ⟨hx.1.le,hx.2.trans ht.2⟩)

structure System (p : Model) (n : ℕ) (e γ L a s T A : ℝ) (f g u v : ℝ → X) : Prop where
  pos : 0 < e
  shift : 0 < γ
  lip : 0 ≤ L
  nn : 0 ≤ A
  weight : e ≤ a
  one : a ≤ 1
  fast : mild p n 1 s (Icc s T) (u s) f u
  slow : mild p n e s (Icc s T) (v s) g v
  cf : ContinuousOn f (Icc s T)
  cg : ContinuousOn g (Icc s T)
  bf : ∀ t ∈ Icc s T, ‖f t - (-γ) • u t‖ ≤ γ/2*‖u t‖ + L*‖v t‖ + A
  bg : ∀ t ∈ Icc s T, ‖g t‖ ≤ e*(L*(a*‖u t‖ + ‖v t‖) + A)

lemma System.a_pos (h : System p n e γ L a s T A f g u v) : 0 < a :=
  h.pos.trans_le h.weight

lemma System.fast_bound (h : System p n e γ L a s T A f g u v) (hc : 0 ≤ C)
    (hv : ∀ x ∈ Icc s T, ‖v x‖ ≤ C) (ht : t ∈ Icc s T) :
    ‖u t‖ ≤ Real.exp (-(γ/2)*(t-s))*‖u s‖ + 2/γ*(L*C+A) := by
  apply damped h.shift (add_nonneg (mul_nonneg h.lip hc) h.nn) h.fast h.cf _ ht
  intro x hx
  rw [← add_assoc]
  exact (h.bf x hx).trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hv x hx) h.lip)) le_rfl)

lemma System.slow_bound (h : System p n e γ L a s T A f g u v)
    (hv : ∀ x ∈ Icc s T, a*‖u x‖ + ‖v x‖ ≤ C) (ht : t ∈ Icc s T) :
    ‖v t‖ ≤ ‖v s‖ + e*(t-s)*(L*C+A) := by
  refine slow_mild_norm h.pos h.slow ?_ ht
  intro x hx
  exact (h.bg x hx).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (hv x hx) h.lip) le_rfl) h.pos.le)

end FoldExit.Recovery
