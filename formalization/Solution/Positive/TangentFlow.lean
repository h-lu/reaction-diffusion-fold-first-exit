module

public import Solution.Positive.SecantOperator

@[expose] public section

/-! # The positive parameter variation along a stopped trajectory -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Positive
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Packets
open FoldExit.Separation hiding mass
open FoldExit.Convolution FoldExit.LocalFlow FoldExit.Dual FoldExit.Leakage
open FoldExit.Tails MeasureTheory
variable {γ L A M T D : ℝ} {r₁ r₂ : Run} {u₀ v₀ : X} {U V f g₁ : ℝ → X}
  {P R Y Z : ℝ → ℝ} {J : Upper.Context h}
open FoldExit.Homogeneous
open FoldExit.Injection
variable {u' v' z z' ξ η : X} {u₁ v₁ : ℝ → X} {N₀ : ℕ} {τ : ℝ}
variable {D₀ : ℝ} {F₁ G₁ F₂ G₂ : ℝ → ℝ} {a₁ b₁ : ℝ → X} {y₀ : X}
open FoldExit.Impulse
open FoldExit.Deep FoldExit.SmoothInput
variable {σ : ℝ} {X₁ X₂ : ℝ → X}
variable {ys : ℕ → Input} {tr : ∀ i : ℕ, Kick.Trial p (e i) (τ/e i) w}
open FoldExit.Kick FoldExit.Recovery
variable {R₀ : ℝ} {ψ : Reaction}
open FoldExit.Regularize
variable {z₁ z₂ : ℝ → X}
variable {seqU : ℕ → ℝ → X}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m}
variable {lam : Option ℝ} {hl : 0 < p.L}
open FoldExit.Relaxation
variable {d₁ d₂ T₀ T₁ d₀ : ℝ} {a₀ b₀ : Input} {r₀ : Run}
  {Y₁ Y₂ F₀ G₀ : ℝ → Input} {A₀ A₁ : ℝ → Input →L[ℝ] Input}

abbrev state (r : Run) (s : ℝ) : Input := (r.u s,r.v s)

def stoppedState (r : Run) (s : ℝ) := state r (min s r.t)

def coefficient (hl : 0 < p.L) (ε : ℝ) (r : Run) (s : ℝ) :=
  op hl ε (stoppedState r s) (stoppedState r s)

structure Variation (hl : 0 < p.L) (ε : ℝ) (r : Run) (w : X) where
  path : ℝ → Input
  solution : PairMild p ε 0 (r.t+1) (0,w) (fun s => coefficient hl ε r s (path s)) path

lemma run_mild (h : Setup ip B m E b θ I) (hx : x ∈ ball p B) (he : ε ∈ Ioo 0 E) :
    let r := m.run 0 ε x
    PairMild p ε 0 r.t (down p x.1,down p x.2) (fun s => fields p ε (state r s)) (state r) := by
  have hi := h.H.entry 0 x hx ε he
  obtain ⟨hu,hv⟩ := hi.stopped.mild le_rfl
  obtain ⟨hf,hg⟩ := continuous_source hi
  simp only [proj_zero] at hu hv
  exact from_pair he.1 hi.stopped.pos.le (hf.prodMk hg) hu hv

lemma stopped_cont (hr : 0 ≤ r₁.t) (hc : ContinuousOn (state r₁) (Icc 0 r₁.t)) :
    ContinuousOn (stoppedState r₁) (Ici 0) :=
  hc.comp (by fun_prop : ContinuousOn (fun s : ℝ => min s r₁.t) (Ici 0))
    (fun _ hs => ⟨le_min hs hr,min_le_right _ _⟩)

lemma variation_exists (h : Setup ip B m E b θ I) (hl : 0 < p.L)
    (hx : x ∈ ball p B) (he : ε ∈ Ioo 0 E) (w : X) :
    Nonempty (Variation hl ε (m.run 0 ε x) w) := by
  let r := m.run 0 ε x
  have hh := run_mild h hx he
  have hr : 0 ≤ r.t := hh.time
  have hc : ContinuousOn (stoppedState r) (Icc 0 (r.t+1)) :=
    (stopped_cont hr hh.cont).mono Icc_subset_Ici_self
  have hd : ContinuousOn (coefficient hl ε r) (Icc 0 (r.t+1)) := by
    unfold coefficient
    simpa only [Function.comp_def] using (op_continuous hl).comp_continuousOn
      ((continuousOn_const (c:=ε)).prodMk (hc.prodMk hc))
  obtain ⟨Y,hY⟩ := linear_pair p he.1 (add_nonneg hr zero_le_one) (0,w) hd
  exact ⟨Y,hY⟩

end FoldExit.Positive
