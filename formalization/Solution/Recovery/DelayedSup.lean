module

public import Solution.Recovery.StableSup

@[expose] public section

/-! # Forgetting a large fast error after positive slow time -/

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

lemma damping_factor (hγ : 0 < γ) (hτ : 0 < τ) (he : 0 < e) (hs : τ ≤ e*(t-s)) :
    Real.exp (-(γ/2)*(t-s)) ≤ (2/(γ*τ))*e := by
  rw [neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _),div_mul_eq_mul_div,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have hh := Real.add_one_le_exp (γ/2*(t-s))
  linarith only [mul_le_mul_of_nonneg_left hh he.le,mul_le_mul_of_nonneg_left hs hγ.le,he]

def delayCost (γ L τ : ℝ) := 2/(γ*τ) + 2/γ*(L*supCost γ L+1) + supCost γ L

lemma delayCost_pos (hγ : 0 < γ) (hl : 0 ≤ L) (hτ : 0 < τ) : 0 < delayCost γ L τ := by
  have := supCost_pos hγ hl
  unfold delayCost
  positivity

theorem System.delayed (h : System p n e γ L a s T A f g u v) (hθ : Width γ L d₀ θ)
    (hs : e*(T-s) ≤ θ) (ht : t ∈ Icc s T) (hτ : 0 < τ) (hd : τ ≤ e*(t-s)) :
    ‖u t‖ + ‖v t‖ ≤ delayCost γ L τ * (a*‖u s‖ + ‖v s‖ + 2*A) := by
  let K := a*‖u s‖ + ‖v s‖ + 2*A
  have ha := h.a_pos
  have hn := h.nn
  have hA : A ≤ K := by
    unfold K
    linarith only [hn,norm_nonneg (v s),mul_nonneg ha.le (norm_nonneg (u s))]
  have hw : a*‖u s‖ ≤ K := le_trans (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_right (by positivity))
  have hγ := h.shift
  have hL := h.lip
  have h₁ := supCost_pos hγ hL
  have hv : ∀ y ∈ Icc s T, ‖v y‖ ≤ supCost γ L * K := fun y hy =>
    (le_add_of_nonneg_left (mul_nonneg ha.le (norm_nonneg _))).trans (h.weighted hθ hs hy)
  have hu := h.fast_bound (mul_nonneg h₁.le (hn.trans hA)) hv ht
  have he := (damping_factor hγ hτ h.pos hd).trans
    (mul_le_mul_of_nonneg_left h.weight (by positivity))
  have hf : Real.exp (-(γ/2)*(t-s))*‖u s‖ ≤ 2/(γ*τ)*K := by
    apply (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  have hg := (add_le_add hu (hv t ht)).trans (add_le_add (add_le_add hf
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hA) (by positivity : 0 ≤ 2/γ))) le_rfl)
  exact hg.trans_eq (by unfold delayCost K; ring)

end FoldExit.Recovery
