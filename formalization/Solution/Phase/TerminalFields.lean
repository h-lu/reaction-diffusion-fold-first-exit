module

public import Solution.Phase.TerminalMean

@[expose] public section

/-! # Fast and slow error scales at a synchronized pre-pole point -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Phase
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

lemma endpoint_normal (P : Travel d x τ ρ A M K e g ξ qs) :
    Tendsto (fun i => (g i)⁻¹ • residualX ip (reference m x e i) (qs i) (ξ i)
      (last ip m x e ρ i)) atTop (𝓝 0) :=
  (error_limit (N:=id) P P.time.2 tendsto_id (last_time P)
    (P.live.mono fun _ hi => right_mem_Icc.mpr hi.order)).2

lemma norm_recover (P : Slab h a ε r q δ s T) (he : ReadyAt B₀ ε)
    (hs : 0 < σ) (ht : t ∈ Icc s T) :
    ‖σ⁻¹ • ux r q δ t‖ ≤ ‖σ⁻¹ • residualX ip r q δ t‖+
      B₀.K*(|scalar r q δ σ t|+‖σ⁻¹ • vx r q δ t‖) := by
  have hh := P.reconstruct he ht (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (abs_nonneg _))
  simp only [norm_smul,scalar,abs_mul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
  exact (mul_le_mul_of_nonneg_left hh (inv_pos.mpr hs).le).trans_eq (by ring)

abbrev EndU (ip : IncomingParams p) (m : Family) (x : Input) (e g ξ : ℕ → ℝ)
    (qs : ℕ → Run) (ρ : ℝ) (i : ℕ) := normU m x e g ξ qs i (last ip m x e ρ i)

theorem terminal_fields (P : Travel d x τ ρ A M K e g ξ qs) (J : Upper.Context h)
    (hv : Av p 0 (chart ip) (contact p 0 m x) v = 0)
    (hV : FinalControl (contact p 0 m x).T τ e (last ip m x e ρ) (normV m x e g ξ qs) v) :
    Tendsto (fun i => η (e i)*‖EndU ip m x e g ξ qs ρ i‖) atTop (𝓝 0) ∧
      Tendsto (EndV ip m x e g ξ qs ρ) atTop (𝓝 v) := by
  have hf := terminal_mean P J hv hV
  have hg := eta_at_zero.comp P.fine.eps
  have hu := P.at_edge hV
  have hh := (hg.mul (endpoint_normal P).norm).add
    ((hf.add (hg.mul hu.norm)).const_mul B₀.K)
  simp only [Function.comp_def,zero_mul,zero_add,mul_zero] at hh
  refine ⟨squeeze_zero' (P.fine.positive.mono fun _ hi => mul_nonneg (eta_positive hi).le
    (norm_nonneg _)) ?_ hh,hu⟩
  filter_upwards [P.path,P.fine.pos] with i hi hs
  have hb := norm_recover hi.slab hi.outer.small.1 hs (right_mem_Icc.mpr hi.slab.order)
  refine (mul_le_mul_of_nonneg_left hb (eta_positive hi.slab.eps).le).trans_eq ?_
  rw [mul_add,mul_left_comm _ B₀.K,mul_add _ (|_|)]
  rfl

end FoldExit.Phase
