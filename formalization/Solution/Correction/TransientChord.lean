module

public import Solution.Correction.StationaryGap

@[expose] public section

/-! # Differences of averaged coefficients between the equilibrium and the transient -/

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

lemma Patch.chord_change (H : Patch h) (hf : regularOn φ h.R) :
    ∃ M > (0:ℝ), ∀ {u u' w w' v v' : X} {C : ℝ},
      Zone h H.δ u v → Zone h H.δ u' v' → Zone h H.δ w v → Zone h H.δ w' v' →
      Sob p (order p) (w-u) C → Sob p (order p) (w'-u') C →
      controls p (order p) (along p φ w v w' v'-along p φ u v u' v') (M*C) := by
  have hL := ip.rp.fc.fb.hL
  obtain ⟨M,hM,hb⟩ := change_fast hL hf ip.hR_inc_pos.le h.W.region.cover
    (order p) H.bound_pos.le
  have hc := cost_pos p (order p)
  refine ⟨cost p (order p)*(M+1),by positivity,?_⟩
  intro u u' w w' v v' C hu hu' hw hw' hd hd'
  have h₁ := between_cont hL hf hw.range hw'.range
  have h₂ := between_cont hL hf hu.range hu'.range
  rw [along,along,chord,chord,← intervalIntegral.integral_sub
    (h₁.intervalIntegrable_of_Icc zero_le_one) (h₂.intervalIntegrable_of_Icc zero_le_one)]
  refine ⟨M*C,sob_integral (h₁.sub h₂) ?_,?_⟩
  · intro t ht
    have hs := hu.mix hu' ht
    have hz := hw.mix hw' ht
    dsimp only [between]
    rw [mix_self]
    refine hb hs.range hz.range.fast hs.fields.fast hs.fields.slow hz.fields.fast ?_
    rw [show mix w w' t-mix u u' t=mix (w-u) (w'-u') t by unfold mix; module]
    exact mix_sob hd hd' ht
  linarith only [mul_nonneg hc.le hd.nn]

abbrev shiftCoeff (p : Model) (φ : Reaction) (m : Family) (n : ℕ)
    (x : Input) (Z Z' : ℝ → X) (t : ℝ) :=
  along p φ (Z t) (datum p n x) (Z' t) (datum p 0 x) -
    along p φ (equilibrium p m n x) (datum p n x) (equilibrium p m 0 x) (datum p 0 x)

lemma Patch.chord_decay (H : Patch h) (hf : regularOn φ h.R) :
    ∃ M > (0:ℝ), ∀ {n x Z Z'}, Transient H n x Z → Transient H 0 x Z' →
      ∀ t ≥ (0:ℝ), controls p (order p) (shiftCoeff p φ m n x Z Z' t)
        (fall (damping p B) t*M) := by
  obtain ⟨M,hM,hu⟩ := H.chord_change hf
  refine ⟨M*amplitude H,mul_pos hM (amplitude_pos _),?_⟩
  intro n x Z Z' hz hz' t ht
  exact (hu (H.static_zone n hz.member hz.near) (H.static_zone 0 hz.member hz.near)
    (H.frozen_zone hz.member hz.near hz.path ht) (H.frozen_zone hz.member hz.near hz'.path ht)
    (hz.decay ht) (hz'.decay ht)).mono (le_of_eq (by ring))

end FoldExit.Correction
