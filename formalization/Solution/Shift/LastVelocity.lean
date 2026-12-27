module

public import Solution.Shift.LastVisits

@[expose] public section

/-! # Uniform convergence of slow velocities including diffusion -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Shift
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.Tails FoldExit.LocalFlow FoldExit.Dual FoldExit.Recovery
open FoldExit.Transport MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input}
  {i j k n : ℕ} {a t s c C K E b θ ε L A M T D γ σ δ Y R : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {r q : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
variable {H : OperatorWindow ip}
open FoldExit.Span
variable {B₀ : Bounds h a}
variable {α β : ℝ → ℝ}
variable {F₀ W₀ D₀ Z : ℝ} {z₀ : Contact}
variable {d : FactorsX B₀}
open FoldExit.Crossing FoldExit.AiryPole FoldExit.AiryAsymp
variable {τ ρ : ℝ} {e g ξ χ : ℕ → ℝ} {qs : ℕ → Run}
variable {ι : Type} {l : Filter ι} {S : ℝ} {hs : τ < S}
variable {N : ι → ℕ} {uT : ι → ℝ}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m} {y₀ : ℝ × X}
open FoldExit.Phase
variable {hS : S ∈ Ioo τ (contact p 0 m x).T}
open FoldExit.RegularArc

lemma last_velocity (P : Travel d x τ ρ A M K e g ξ qs) (J : Upper.Context h) (hγ : 0 < γ) :
    ∀ᶠ y : Moment in tailBand ip m x e ρ P.time.2,
      ∀ Q : Motion p 0 (e y.1) (reference m x e y.1) y.2 B₀.Y,
        ‖Q.V-(contact p 0 m x).V‖ ≤ γ := by
  let z := contact p 0 m x
  obtain ⟨C,hC,hb⟩ := h.shapes 4
  obtain ⟨D,hD,hd⟩ := positive_fields h.smooth P.level 4
  obtain ⟨δ,hδ,h₁⟩ := lap_small (p:=p) (add_pos hD hC) (half_pos hγ)
  have hv := (terminal_args P J).snd_nhds
  have hg := last_reaction P J
  have hz : lap p z.v (z.V-reaction ip z.v) := (input_red h.H 0 P.base).red.2.2.2.2.2.2.1
  filter_upwards [last_visits P,Metric.tendsto_nhds.mp hv δ hδ,
    Metric.tendsto_nhds.mp hg _ (half_pos hγ)] with y hy hy' hy'' Q
  let r := reference m x e y.1
  let f := G p 0 (e y.1) (r.u y.2) (r.v y.2)
  rw [dist_eq_norm] at hy' hy''
  have hs := hd 0 _ P.base _ hy.1.param _ hy.1.clock hy.1.late
  have h₂ := h₁ (sob_sub hs.slow (hb 0 x P.base).slow) (lap_subtract Q.lapV hz) hy'
  have h₃ : ‖f-reaction ip z.v‖ < γ/2 := hy''
  have he : Q.V-z.V = (Q.V-f-(z.V-reaction ip z.v))+(f-reaction ip z.v) := by abel
  change ‖Q.V-z.V‖ ≤ γ
  rw [he]
  exact (norm_add_le _ _).trans ((add_lt_add h₂ h₃).le.trans_eq (add_halves γ))

def closeSlow (r : Run) (ε t : ℝ) (w : X) (γ : ℝ) :=
  ∃ V, HasDerivWithinAt r.v (ε • V) (Iic t) t ∧ ‖V-w‖ ≤ γ

lemma last_drift (P : Travel d x τ ρ A M K e g ξ qs) (J : Upper.Context h) (hγ : 0 < γ) :
    ∃ t ∈ Ioo τ (contact p 0 m x).T, ∀ᶠ i in atTop, ∀ y ∈ Icc (t/e i) (last ip m x e ρ i),
      closeSlow (reference m x e i) (e i) y (contact p 0 m x).V γ := by
  rw [← eventually_band P.time.2 P.fine.positive
    (P:=fun y => closeSlow (reference m x e y.1) (e y.1) y.2 (contact p 0 m x).V γ)]
  filter_upwards [last_visits P,last_velocity P J hγ] with y hy hv
  obtain ⟨Q⟩ := hy.1.motion hy.2
  exact ⟨Q.V,Q.slow,hv Q⟩

end FoldExit.Shift
