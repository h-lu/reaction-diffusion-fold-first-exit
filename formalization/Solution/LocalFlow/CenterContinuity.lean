module

public import Solution.LocalFlow.CenterRange

public section

/-! # Continuity at the homogeneous state in the entrance norm -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.LocalFlow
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

lemma scalar_reaction (hL : 0 < p.L) (hφ : regularOn φ R)
    (h : Range p R C 0 (flat a) (flat b)) :
    react p φ 0 (flat a) (flat b) = flat (φ (a,b,0)) := by
  refine values_ext hL fun x hx => ?_
  rw [react_value hL hφ h hx,Spectral.value_flat,Spectral.value_flat,Spectral.value_flat]

lemma center_continuity (hL : 0 < p.L) (hφ : regularOn φ R)
    (h₀ : Range p R C 0 (flat (center p b)) (flat b)) (k : ℕ) (hα : 0 < α) :
    ∃ δ > (0:ℝ), ∀ {e : ℝ} {w y : X}, Range p R C e w y → |e| ≤ δ →
      nearCenter p b k w y δ →
      Sob p k (react p φ e w y - flat (φ (center p b,b,0))) α := by
  have hC := (norm_nonneg _).trans h₀.fast
  have ha := add_nonneg hC zero_le_one
  obtain ⟨L,hl,hf⟩ := field_lip hL hφ hC h₀.cover k ha
  obtain ⟨M,hm,hp⟩ := change_parameter hL hφ hC h₀.cover k ha
  have hm' := one_pos.trans_le hm
  let δ := min 1 (α/(L+M))
  have hδ : 0 < δ := by unfold δ; positivity
  have hb : (L+M)*δ ≤ α := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  refine ⟨δ,hδ,?_⟩
  intro e w y h he hy
  have h₁ (a : ℝ) (h : ‖flat a‖ ≤ C) := (sob_flat p k a).mono
    ((Spectral.norm_flat a).symm.trans_le h)
  have h₂ (a : ℝ) (v : X) (h : ‖flat a‖ ≤ C) (hv : Sob p k (v-flat a) δ) : Sob p k v (C+1) := by
    have hh := sob_add (h₁ a h) hv
    rw [add_sub_cancel] at hh
    exact hh.mono (add_le_add le_rfl (min_le_left _ _))
  have hu : Fields p k w y (C+1) := ⟨h₂ _ _ h₀.fast hy.fast,h₂ _ _ h₀.slow hy.slow⟩
  have hs : Fields p k (flat (center p b)) (flat b) C := ⟨h₁ _ h₀.fast,h₁ _ h₀.slow⟩
  have ha' := hf h₀ h.at_zero (hs.mono (le_add_of_nonneg_right zero_le_one)) hu hy
  have hb' := hp h.at_zero h.small hu.fast hu.slow
  rw [sub_zero] at hb'
  have hf' := sob_add hb' ha'
  rw [sub_add_sub_cancel,scalar_reaction hL hφ h₀] at hf'
  exact hf'.mono ((add_le_add (mul_le_mul_of_nonneg_left he hm'.le) le_rfl).trans
    (by linarith only [hb]))

lemma center_average (hL : 0 < p.L) (hφ : regularOn φ R)
    (h₀ : Range p R C 0 (flat (center p b)) (flat b)) (k : ℕ) (hα : 0 < α) :
    ∃ δ > (0:ℝ), ∀ {e : ℝ} {w y w' y' : X}, Range p R C e w y → Range p R C e w' y' →
      |e| ≤ δ → nearCenter p b k w y δ → nearCenter p b k w' y' δ →
      Sob p k (chord p φ e w y e w' y' - flat (φ (center p b,b,0))) α := by
  obtain ⟨δ,hδ,hb⟩ := center_continuity hL hφ h₀ k hα
  refine ⟨δ,hδ,?_⟩
  intro e w y w' y' h h' he hw hw'
  refine sob_sub_integral (between_cont hL hφ h h') ?_
  intro s hs
  have hr := h.mix h' hs
  rw [mix_self] at hr
  rw [between,mix_self]
  exact hb hr he (mix_near hw hw' hs)

end FoldExit.LocalFlow
