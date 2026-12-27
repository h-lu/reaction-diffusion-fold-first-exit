module

public import Solution.Relaxation.ActualLimit

@[expose] public section

/-! # Transfer of the pulse to the reduced variation in the original space -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Relaxation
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
variable {Ref : Reference p τ w}
variable {lam : Option ℝ} {hl : 0 < p.L}

structure InitialResponse (p : Model) (m : Family) (x : Input) (ys : ℕ → Input)
    (H : ℕ) (N : ℕ → ℕ) (α : ℝ) (e : ℕ → ℝ) (τ : ℝ) (Z : ℝ → X) : Prop where
  convergence : ∀ s ∈ Ioc 0 τ,
    Tendsto (fun i => deltaV p m x (ys i) H (N i) α (e i) (s/e i)) atTop (𝓝 (Z s))
  regularity : ∀ a > (0:ℝ), ∀ j, ∃ A > (0:ℝ), ∀ᶠ i in atTop,
    ∀ t ∈ Icc 0 (τ/e i), a ≤ e i*t →
      Fields p j (deltaU p m x (ys i) H (N i) α (e i) t)
        (deltaV p m x (ys i) H (N i) α (e i) t) A

lemma initial_response (S : Slice J x H τ) (P : Batch h x H α τ ys N e w)
    (D : Accurate m x tr) (hb : ∀ᶠ i in atTop, Bounded (tr i) C)
    (hz : ∀ s ∈ Ioc 0 τ, Tendsto (fun i => (tr i).η (s/e i)) atTop (𝓝 (U s))) :
    InitialResponse p m x ys H N α e τ U := by
  have hb' : ∀ᶠ i in atTop, ∀ t ∈ Icc 0 (τ/e i), ‖(tr i).η t‖ ≤ C :=
    hb.mono fun _ hi _ ht => (hi _ ht).2.1
  exact ⟨fun s hs => slow_convergence S P D hb' hs (hz s hs),
    fun _ ha j => slice_smoothing S P D hb' ha j⟩

lemma before_fold (S : Slice J x H τ) (hv : Member W (down p x.2)) :
    τ ∈ Ioo 0 (orbit m (down p x.2)).T := by
  have hb := h.H.hb.1
  exact ⟨S.short.1,(S.localTime.trans h.time.2).trans_lt
    ((by linarith only [hb] : B.b/2 < 3*B.b/4).trans_le hv.window.lo)⟩

theorem reduced_kick (S : Slice J x H τ) (P : Batch h x H α τ ys N e w)
    (he : Tendsto e atTop (𝓝[>] (0:ℝ))) (hv : Member W (down p x.2))
    (L₀ : Linearized W (down p x.2)) :
    InitialResponse p m x ys H N α e τ (L₀.path w) := by
  let R := tangent hv L₀ S.model (before_fold S hv) w
  obtain ⟨tr,htr⟩ := R.generate e
  have H₁ : ∀ᶠ i in atTop, Generated R (tr i) := P.positive.mono fun i hi => htr i hi
  have H₂ := P.live.mono fun _ hi => hi.toMotion
  obtain ⟨C,hC⟩ := Generated.bounded H₁
  have H₃ : Accurate m x tr := by
    refine accurate_of_matches S.short.1 H₂ hC (H₁.mono fun _ hi => hi.tracks.path.1) ?_
    intro s hs
    obtain ⟨hu,hy⟩ := strip_limit H₂ he hs (S.localTime.trans h.time.2) W hv
    exact Generated.matches H₁ he hs hu hy
  exact initial_response S P H₃ hC (fun s _ => Generated.eta H₁ s)

end FoldExit.Relaxation
