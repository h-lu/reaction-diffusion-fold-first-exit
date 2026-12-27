module

public import Solution.Kick.LinkedTrial

@[expose] public section

/-! # A common comparison interval for all frequencies -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Kick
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
variable {ys : ℕ → Input} {tr : ∀ i : ℕ, Trial p (e i) (τ/e i) w}

structure Slice (J : Upper.Context h) (x : Input) (H : ℕ) (τ : ℝ) where
  L : ℝ
  N₀ : ℕ
  model : quadraticModel p
  short : τ ∈ Ioc 0 J.box.layer.scale.d
  localTime : τ ≤ θ
  matrix : uniformMatrix h x (H+5) L
  cut : Cut p L N₀
  absorb : τ * feedback (Deep.gain p N₀ (H+5) (dissipation p B.b)) L ≤ 1/2

theorem slice_exists (J : Upper.Context h) (hp : quadraticModel p) (hx : x ∈ ball p B)
    (hs : regularData p x) (H : ℕ) (hδ : 0 < δ) :
    ∃ τ ≤ δ, Nonempty (Slice J x H τ) := by
  obtain ⟨L,hm⟩ := matrix_exists hp h hx hs (H+5)
  obtain ⟨n,hc⟩ := cut_exists ip.rp.fc.fb.hL L
  obtain ⟨τ,hτ,ha⟩ := small_time (gain_positive p n (H+5) h.W.slope) (one_pos.trans_le hm.1)
    (lt_min hδ (lt_min J.box.layer.scale.hd h.time.1))
  obtain ⟨hd,h₁,h₂⟩ := (and_congr_right fun _ => le_min_iff).mp (le_min_iff.mp hτ.2)
  exact ⟨τ,hd,⟨L,n,hp,⟨hτ.1,h₁⟩,h₂,hm,hc,ha⟩⟩

structure Batch (h : Setup ip B m E b θ I) (x : Input) (H : ℕ) (α τ : ℝ) (ys : ℕ → Input)
    (N : ℕ → ℕ) (e : ℕ → ℝ) (w : X) : Prop where
  amp : 0 < α
  freq : Tendsto N atTop atTop
  live : ∀ᶠ i in atTop, Perturbation h x (ys i) (e i) (τ/e i) false H (N i) 1 α
  pulse : Tendsto (fun i => impulse p m x τ (N i) (e i)) atTop (𝓝 (lower p 2 w))

structure Accurate (m : Family) (x : Input) (tr : ∀ i : ℕ, Trial p (e i) (τ/e i) w) : Prop where
  initial : Tendsto (fun i => e i * ‖(tr i).ξ 0‖) atTop (𝓝 0)
  reaction : Tendsto (fun i => mass (e i) (τ/e i) ((tr i).defect (m.run 0 (e i) x))) atTop (𝓝 0)

lemma Batch.positive (P : Batch h x H α τ ys N e w) : ∀ᶠ i in atTop, 0 < e i :=
  P.live.mono fun _ hi => hi.param.1

def trialMass (m : Family) (x y : Input) (σ : ℝ) (D : Trial p ε T w) :=
  mass ε T (D.forcingError m x y σ)

lemma Batch.forcing (P : Batch h x H α τ ys N e w) (D : Accurate m x tr) :
    Tendsto (fun i => trialMass m x (ys i) (Separation.mass p H (N i) α) (tr i)) atTop (𝓝 0) := by
  have hl := (error_vanish P.live P.freq P.amp).add D.reaction
  rw [zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [P.live,P.freq.eventually (eventually_gt_atTop 0)] with i hi hn
  have hs := mass_pos ip.rp.fc.fb.hL hn P.amp H
  unfold trialMass Trial.forcingError
  rw [mass_add _ hi.time ((point_majorant hi.toMotion).left (inv_pos.mpr hs).le)
    ((tr i).regular hi.toMotion),mass_left,div_eq_inv_mul]

end FoldExit.Kick
