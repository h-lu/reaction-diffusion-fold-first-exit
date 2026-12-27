module

public import Solution.Background.MeanFreeDirection

@[expose] public section

/-! # Reduction to two source profiles with an exponential bound -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Background
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.LocalFlow FoldExit.Tails FoldExit.Dual FoldExit.Leakage
open FoldExit.Span FoldExit.Shift FoldExit.Sensitivity FoldExit.Injection
open FoldExit.Deep FoldExit.Kick FoldExit.Kernel FoldExit.Convolution MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {W : Sensitivity.Domain ip B m} {r : Run}
  {u v w z u₀ v₀ : X} {U V f g : ℝ → X} {R S : ℝ → ℝ}
  {e l h₁ : ℕ → ℝ} {ys : ℕ → Input} {N : ℕ → ℕ} {fast : Bool}
  {F G : ℕ → ℝ → X} {a₁ b₁ : ℝ → ℝ → X →L[ℝ] X}
  {P₁ P₂ : ℕ → ℝ → X →L[ℝ] X}
variable {D : Trial p ε T w}
  {tr : ∀ i, Trial p (e i) (τ/e i) w}
variable {err : ℕ → ℝ → ℝ}
open FoldExit.Probe
open FoldExit.Separation hiding mass
variable {R₁ : Linearized W (down p x.2)}
variable {hl : 0 < p.L}
open FoldExit.Coupling FoldExit.FirstVariation FoldExit.SmoothInput
variable {φ : Reaction} {lam : Option ℝ} {r₀ : ℝ} {ts : ℕ → ℝ}
variable {φ₀ : ℕ → ℕ}

structure Profiles (F G : ℕ → ℝ → X) (f g : ℝ → X) : Prop where
  control : ∃ C > (0:ℝ), ∀ᶠ i in atTop, Envelope C (F i) ∧ Envelope C (G i)
  top : ∀ r > (0:ℝ), Tendsto (fun i => F i r) atTop (𝓝 (f r))
  bottom : ∀ r > (0:ℝ), Tendsto (fun i => G i r) atTop (𝓝 (g r))

lemma measured (J : Upper.Context h) (P : Base h x j α fast)
    (hm : ∀ᶠ i in atTop, Motion h x (ys i) (e i) (τ/e i))
    (H : Scaling e l) (ha : FoldExit.allowed lam) (hr : approaches l lam)
    (hτ : 0 < τ) (hF : Profiles F G f g) :
    ∃ γ K : ℝ, Measured ip m x τ γ K e l F G
      (potential ip.rp.fc.fb.hL m x lam) (observer ip.rp.fc.fb.hL m x lam) f g := by
  obtain ⟨L,hL,hc⟩ := actual_control P 0
  have h₁ := hm.mono fun i hi => (actual_stable hi hL.le (hc hi)).1
  have h₂ := hm.mono fun i hi => (actual_stable hi hL.le (hc hi)).2
  have hb (s : ℝ) (hs : 0 < s) :=
    shift_bound J P.member P.regular H ha hr hτ hs h.W.slope hL.le h₁ h₂
  have ht (s : ℝ) (hs : 0 < s) := column_tests J P.member P.regular H ha hr hτ hs
  exact ⟨_,_,H,h₁,h₂,hF.control,fun s hs => (hb s hs).1,fun s hs => (hb s hs).2,
    fun s hs => (ht s hs).1,fun s hs => (ht s hs).2,hF.top,hF.bottom⟩

theorem profiles_trace (J : Upper.Context h) (P : Base h x j α fast)
    (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝[>] 0))
    (hw : B.δ < W.radius) (R₁ : Linearized W (down p x.2))
    (H : Scaling e l) (ha : FoldExit.allowed lam) (hr : approaches l lam)
    (hg : ∀ s, g s = QCLM (g s))
    (hF : ∀ τ ∈ Ioc 0 θ, ∃ F G : ℕ → ℝ → X, Profiles F G f g ∧
      accurate ip m x (waves p fast x j α ∘ N) τ (depth p d) e (unitSeq p fast d α N e) l F G) :
    Trace h x (waves p fast x j α ∘ N) e (unitSeq p fast d α N e) R₁
      (direction ip.rp.fc.fb.hL m x lam f g) := by
  refine trace_forcing (l:=l) P hn he rfl rfl hw R₁ (fixed_direction _ _ _ _ _ hg) ?_
  intro τ ht
  obtain ⟨F,G,hp,hb⟩ := hF τ ht
  obtain ⟨γ,K,hk⟩ := measured J P ((P.live hn he ht).mono fun _ hi => hi.toMotion)
    H ha hr ht.1 hp
  exact ⟨γ,K,F,G,hk,hb⟩

end FoldExit.Background
