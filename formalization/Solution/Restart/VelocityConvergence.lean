module

public import Solution.Restart.ContactRatio

@[expose] public section

/-! # Terminal velocity from convergence at contact -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Restart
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
variable {ρ' τ' : ℝ} {R₁ : Linearized W (down p x.2)}
variable {ys : ℕ → Input}
open FoldExit.Shift

lemma end_velocity {x : ι → X} (hw : Member W w) (ht : Tendsto (fun i => (orbit m (x i)).v) l (𝓝 (orbit m w).v))
    (hm : ∀ᶠ i in l, Member W (x i)) (hc : 0 < C) (hs : Sob p 4 (orbit m w).v C)
    (hb : ∀ᶠ i in l, Sob p 4 (orbit m (x i)).v C) :
    Tendsto (fun i => (orbit m (x i)).V) l (𝓝 (orbit m w).V) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hh := half_pos he
  obtain ⟨δ,hδ,hd⟩ := lap_small (p:=p) (add_pos hc hc) hh
  have hp := slow_H_pos ip.rp
  filter_upwards [hm,hb,ht.eventually (Metric.ball_mem_nhds _ hδ),
    ht.eventually (Metric.ball_mem_nhds _ (pow_pos (div_pos hh hp) 2))] with i hi hf h₁ h₂
  rw [dist_eq_norm] at h₁ h₂ ⊢
  have h₃ := hd (sob_sub hf hs)
    (lap_subtract hi.red.2.2.2.2.2.2.1 hw.red.2.2.2.2.2.2.1) h₁
  have h₄ : ‖reaction ip (orbit m (x i)).v-reaction ip (orbit m w).v‖ ≤ ε/2 :=
    (hi.reaction_holder hw (right_mem_Icc.mpr hi.time.1.le)).trans
      ((le_div_iff₀' hp).mp (Real.sqrt_le_iff.mpr ⟨(div_pos hh hp).le,h₂.le⟩))
  have heq : (orbit m (x i)).V-(orbit m w).V =
      ((orbit m (x i)).V-reaction ip (orbit m (x i)).v-((orbit m w).V-reaction ip (orbit m w).v))+
      (reaction ip (orbit m (x i)).v-reaction ip (orbit m w).v) := by abel
  rw [heq]
  exact (norm_add_le _ _).trans_lt ((add_lt_add_of_lt_of_le h₃ h₄).trans_eq (add_halves ε))


lemma contact_velocity (P : Seed h x ys τ e g v) (hw : B.δ < W.radius) :
    Tendsto (fun i => (contact p 0 m (ys i)).V) atTop (𝓝 (contact p 0 m x).V) := by
  obtain ⟨C,hC,hb⟩ := h.shapes 4
  exact end_velocity (x:=fun i => down p (ys i).2) (ball_member h.hh hw P.base)
    (contact_field P hw) (P.live.mono fun _ hi => ball_member h.hh hw hi.1) hC
    (hb 0 _ P.base).slow (P.live.mono fun _ hi => (hb 0 _ hi.1).slow)

lemma fold_low (hu : Member W u) :
    (chart ip).low (orbit m u).v = critical (chart ip) (orbit m u) :=
  hu.lower_terminal.2.2.2.2.2.1 hu.red.2.2.2.2.2.1

abbrev locus (ip : IncomingParams p) (m : Family) (x : Input) :=
  SmoothGraph.base ip.rp.fc 0 (contact p 0 m x)

lemma contact_locus (P : Seed h x ys τ e g v) (hw : B.δ < W.radius) :
    Tendsto (fun i => locus ip m (ys i)) atTop (𝓝 (locus ip m x)) := by
  have hm := ball_member h.hh hw P.base
  have ht := contact_field P hw
  have he := lower_limit (ip:=ip) hm.lower_terminal
    (P.live.mono fun _ hi => (ball_member h.hh hw hi.1).lower_terminal) ht
  rw [fold_low hm] at he
  refine (he.prodMk_nhds ht).congr' ?_
  exact P.live.mono fun i hi => Prod.ext (fold_low (ball_member h.hh hw hi.1)) rfl

end FoldExit.Restart
