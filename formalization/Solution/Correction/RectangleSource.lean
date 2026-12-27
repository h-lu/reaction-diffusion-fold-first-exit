module

public import Solution.Correction.TransientChord

@[expose] public section

/-! # Cancellation of stationary terms in the difference of two frozen layers -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Correction
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
variable {H : Patch h}

abbrev deltaY (p : Model) (m : Family) (n : ℕ) (x : Input) (Z Z' : ℝ → X) (t : ℝ) :=
  offset p m 0 x Z' t - offset p m n x Z t

abbrev layerCoeff (p : Model) (φ : Reaction) (n : ℕ) (x : Input) (Z Z' : ℝ → X) (t : ℝ) :=
  along p (dx φ) (Z t) (datum p n x) (Z' t) (datum p 0 x)

def remainder (p : Model) (φ : Reaction) (m : Family) (n : ℕ)
    (x : Input) (Z Z' : ℝ → X) (t : ℝ) :=
  row p (shiftCoeff p (dx φ) m n x Z Z' t) (shiftCoeff p (dy φ) m n x Z Z' t)
    (equilibrium p m 0 x-equilibrium p m n x) (datum p 0 x-datum p n x) +
      high n (increment p φ m n x Z t)

lemma rectangle (hz : Transient H n x Z) (hz' : Transient H 0 x Z') (ht : 0 ≤ t)
    (hf : regularOn φ h.R) (a : ℝ) :
    increment p φ m 0 x Z' t-proj n (increment p φ m n x Z t) - a • deltaY p m n x Z Z' t =
    specMul p (layerCoeff p φ n x Z Z' t-flat a) (deltaY p m n x Z Z' t) +
      remainder p φ m n x Z Z' t := by
  have hL := ip.rp.fc.fb.hL
  have h₁ := (H.frozen_zone hz.member hz.near hz.path ht).shift_formula
    (H.frozen_zone hz.member hz.near hz'.path ht) hf a
  have h₂ := (H.static_zone n hz.member hz.near).shift_formula
    (H.static_zone 0 hz.member hz.near) hf a
  have he :
      increment p φ m 0 x Z' t - proj n (increment p φ m n x Z t) - a • deltaY p m n x Z Z' t =
      (react p φ 0 (Z' t) (datum p 0 x)-react p φ 0 (Z t) (datum p n x)-a • (Z' t-Z t)) -
      (react p φ 0 (equilibrium p m 0 x) (datum p 0 x)-
        react p φ 0 (equilibrium p m n x) (datum p n x)-a •
          (equilibrium p m 0 x-equilibrium p m n x)) + high n (increment p φ m n x Z t) := by
    simp only [increment,deltaY,offset,high,smul_sub]
    abel
  rw [he,h₁,h₂,remainder,← add_assoc]
  congr 1
  refine values_ext hL fun r _ => ?_
  simp only [row,layerCoeff,shiftCoeff,deltaY,offset,value_add hL,value_subtract hL,value_specMul hL]
  ring

lemma Patch.remainder_bound (H : Patch h) (hf : regularOn φ h.R) :
    ∃ M > (0:ℝ), ∀ {n x Z Z'}, Transient H n x Z → Transient H 0 x Z' →
      ∀ t ≥ (0:ℝ), weak p (order p) (remainder p φ m n x Z Z' t) ≤
        fall (damping p B) t*(scale p n*M) := by
  obtain ⟨A,hA,hu⟩ := H.chord_decay (hf.partial (1,0,0))
  obtain ⟨C,hC,hv⟩ := H.chord_decay (hf.partial (0,1,0))
  obtain ⟨K,hK,hk⟩ := H.initial_gap
  obtain ⟨L,hL,hl⟩ := H.increment_bound hf
  refine ⟨(A+C)*K+L,by positivity,?_⟩
  intro n x Z Z' hz hz' t ht
  obtain ⟨h₁,h₂⟩ := hk n x hz.member hz.near
  have hp := fall_pos (damping p B) t
  have hb := (row_bound ip.rp.fc.fb.hL le_rfl (hu hz hz' t ht) (hv hz hz' t ht)
    (equilibrium p m 0 x-equilibrium p m n x) (datum p 0 x-datum p n x)).trans
      (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
        (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  exact (weak_add _ _ _ _).trans
    ((add_le_add hb (tail_weak h.hh (hl hz t ht) n)).trans_eq (by ring))

end FoldExit.Correction
