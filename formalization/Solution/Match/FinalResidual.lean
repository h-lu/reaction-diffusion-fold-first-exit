module

public import Solution.Match.BridgeSequence

@[expose] public section

/-! # Vanishing of the normalized graph residual at the true exits -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Match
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
open FoldExit.Alignment
variable {o : ℝ → ℝ} {s' t' T' D' A' : ℝ}
open FoldExit.Restart
variable {y₁ y₂ G₁ G₂ V₁ V₂ : X} {Z₁ : ℝ → ℝ} {ζ κ₁ : ℝ}
variable {b₁ d₁ : ℝ}

def gainEnd (B₀ : Bounds h a) (C : ℝ) :=
  ((μ p 1/2*a)⁻¹*(1+B₀.K)+B₀.gain)*C

lemma gainEnd_pos (B₀ : Bounds h a) (hC : 0 < C) : 0 < gainEnd B₀ C := by
  have := B₀.level.1
  have := mu_pos ip.rp.fc.fb.hL one_pos
  have := one_pos.trans_le B₀.surface.one
  have := B₀.gain_pos
  unfold gainEnd
  positivity

lemma final_decay (P : Slab h a ε r q D s r.t) (he : ReadyAt B₀ ε)
    (hs : a ≤ ε*(r.t-s)) (hσ : 0 < σ)
    (H : Sustained p r q D s r.t (C*(γ*σ)/ε)) :
    ‖σ⁻¹ • residualX ip r q D r.t‖ ≤ gainEnd B₀ C*γ := by
  have hp := P.eps
  have hl := ip.rp.fc.fb.hL
  have hk := half_pos (mu_pos hl one_pos)
  have ha := B₀.level.1
  have hb := P.decay he H (right_mem_Icc.mpr P.order)
  have hh := mul_le_mul (decay_short hl ha hp hs) (P.initial he H.1)
    (norm_nonneg _) (by positivity)
  refine normalize hσ ((hb.trans (add_le_add hh le_rfl)).trans_eq ?_)
  unfold gainEnd
  rw [mul_div_cancel₀ _ hp.ne']
  field_simp

def remainderAt (ip : IncomingParams p) (m : Family) (x : Input) (ys : ℕ → Input)
    (e : ℕ → ℝ) (i : ℕ) :=
  residualX ip (reference m x e i) (Shift.perturbed m ys e i) (exitShift m x ys e i)
    (reference m x e i).t

lemma Passage.remainder (P : Passage h x ys e g τ c v) :
    Tendsto (fun i => (g i)⁻¹ • remainderAt ip m x ys e i) atTop (𝓝 0) := by
  obtain ⟨B₀⟩ := bounds_exists P.context P.seed.level
  obtain ⟨C,hC,hb⟩ := P.histories
  have hp := gainEnd_pos B₀ hC
  refine Metric.tendsto_nhds.mpr fun γ hγ => ?_
  let d := min (γ/gainEnd B₀ C/2) 1
  have hd : d ∈ Ioc (0:ℝ) 1 := ⟨lt_min (by positivity) one_pos,min_le_right _ _⟩
  have hh : gainEnd B₀ C*d < γ := (lt_div_iff₀' hp).mp
    ((min_le_left _ _).trans_lt (half_lt_self (div_pos hγ hp)))
  filter_upwards [hb d hd,P.seed.live,P.seed.fine.pos,P.seed.fine.eps.eventually B₀.eventually]
    with i hi hj hg he
  rw [dist_zero_right]
  have hf := hi.1.eps
  have ht := (div_le_iff₀' hf).mp hj.2.2.1
  exact (final_decay hi.1 he (by
    rw [mul_sub,mul_div_cancel₀ _ hf.ne']
    linarith only [ht,P.seed.time]) hg hi.2).trans_lt hh

end FoldExit.Match
