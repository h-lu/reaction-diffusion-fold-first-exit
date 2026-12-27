module

public import Solution.Recovery.RecoverySystem

@[expose] public section

/-! # One derivative on a common positive interval for both clocks -/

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

lemma short_interval (he : 0 < e) (hd : e ≤ d) (ht : t ≤ T)
    (hτ : 0 < τ) (h : τ ≤ e*(t-s)) :
    ∃ b, b ∈ Icc s t ∧ b < t ∧ d*(t-b) = τ ∧ Icc b t ⊆ Icc s T := by
  have hd' := he.trans_le hd
  let b := t-τ/d
  have hb : b < t := sub_lt_self t (div_pos hτ hd')
  have heq : d*(t-b) = τ := by unfold b; rw [sub_sub_cancel,mul_div_cancel₀ _ hd'.ne']
  have hsb : s ≤ b := by
    apply le_of_mul_le_mul_left _ he
    linarith only [h,heq,mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hb.le)]
  exact ⟨b,⟨hsb,hb.le⟩,hb,heq,Icc_subset_Icc hsb ht⟩

lemma interior_lower (hK : Gain K) (he : 0 < e) (hd : e ≤ d) (hs : 0 ≤ s) (ht : t ≤ T)
    (hτ : τ ∈ Ioc (0:ℝ) 1) (h : τ ≤ e*(t-s)) (hm : 0 ≤ M)
    (hu : mild p n d 0 (Icc 0 T) w f u) (hf : ContinuousOn f (Icc 0 T))
    (hb : ∀ x ∈ Icc s T, ‖lower p (j+1) (u x)‖ ≤ A ∧ ‖lower p (j+1) (f x)‖ ≤ d*M) :
    ‖lower p j (u t)‖ ≤ K*(diffusionFactor τ*A + 3*M) := by
  obtain ⟨b,hb',hbt,heq,hsub⟩ := short_interval he hd ht hτ.1 h
  have hd' := he.trans_le hd
  have hh := mild_restrict_right hd'.le (hs.trans hb'.1) hbt.le
    (mild_mono hu (Icc_subset_Icc_right ht))
  have hy := lower_gain hK hd' hbt (heq.le.trans hτ.2) hm hh
    (hf.mono (hsub.trans (Icc_subset_Icc_left hs))) (fun x hx => (hb x (hsub hx)).2)
    (hb b (hsub (left_mem_Icc.mpr hbt.le))).1
  rwa [heq] at hy

def omittedSize (n : ℕ) (r : Run) (t : ℝ) := ‖high n (r.u t)‖ + ‖high n (r.v t)‖

lemma Controlled.both (h : Controlled p n k e T γ L I r r') (hj : j ≤ k+2)
    (ht : t ∈ Icc 0 T) (hd : omittedSize n r' t ≤ A) (hu : errSize p n j r r' t ≤ A) :
    (component p j (errU n r r') t ≤ A ∧
      component p j (driftU p n e r r') t ≤ 1*((2*γ+2*L)*A)) ∧
    (component p j (errV n r r') t ≤ A ∧
      ‖lower p j (e • driftV p n e r r' t)‖ ≤ e*((2*γ+2*L)*A)) := by
  obtain ⟨c,d,hb⟩ := h.matrix
  have hd' := (excess_ambient p n j r' t).trans hd
  have h₁ : 0 ≤ component p j (errU n r r') t := norm_nonneg _
  have h₂ : 0 ≤ component p j (errV n r r') t := norm_nonneg _
  unfold errSize at hu
  have h₃ := (le_add_of_nonneg_right h₂).trans hu
  have h₄ := (le_add_of_nonneg_left h₁).trans hu
  have ha := h₁.trans h₃
  have hγ := h.stable.shift
  have hl := h.stable.lip
  refine ⟨⟨h₃,?_⟩,h₄,?_⟩
  · have hy := shifted_bound h.stable hj (hb t ht) ht hd'
    have hw := norm_sub_le (lower p j (driftU p n e r r' t) - (-γ) • lower p j (errU n r r' t))
      (-((-γ) • lower p j (errU n r r' t)))
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_smul,Real.norm_eq_abs,abs_neg,
      abs_of_pos hγ] at hw
    refine hw.trans ((add_le_add hy le_rfl).trans ?_)
    change _ + γ*component p j (errU n r r') t ≤ _
    linarith only [mul_le_mul_of_nonneg_left h₃ hγ.le,mul_le_mul_of_nonneg_left h₄ hl,
      mul_nonneg hγ.le ha]
  · have hy := slow_bound h.stable hj (hb t ht) ht hd'
    refine hy.trans (mul_le_mul_of_nonneg_left ?_ h.stable.diff.pos.le)
    have hy' := (add_le_add (mul_le_of_le_one_left h₁ h.stable.feedback.2) le_rfl).trans hu
    linarith only [mul_le_mul_of_nonneg_left hy' hl,mul_nonneg hγ.le ha]

end FoldExit.Recovery
