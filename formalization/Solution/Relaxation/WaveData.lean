module

public import Solution.Relaxation.ReducedKick

@[expose] public section

/-! # The smooth input and the admissible consecutive slow modes -/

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

def addedInput (p : Model) (a : ℝ) (v : X) (H n : ℕ) : Input :=
  (flat a,v+wave p H n 1 1)

structure Background (h : Setup ip B m E b θ I) (a : ℝ) (v : X) : Prop where
  model : quadraticModel p
  base : (flat a,v) ∈ ball p B
  near : tiny p B.b b (flat a,v)
  regular : smooth p v
  room : SmoothInput.room p B a b v

lemma Background.interval (D : Background h a v) (J : Upper.Context h)
    (H : ℕ) (hδ : 0 < δ) : ∃ τ ≤ δ, Nonempty (Slice J (flat a,v) H τ) :=
  slice_exists J D.model D.base (regular_pair h.hh D.regular a) H hδ

lemma Background.motion (D : Background h a v) (S : Slice J (flat a,v) H τ)
    (hH : p.h < H) (hn : Tendsto N atTop atTop)
    (hi : ∀ᶠ i in atTop, e i ∈ Ioo 0 E ∧ e i < h.d₀) :
    ∀ᶠ i in atTop, Perturbation h (flat a,v) (addedInput p a v H (N i)) (e i) (τ/e i)
      false H (N i) 1 1 := by
  filter_upwards [hi,hn.eventually (D.room H hH),hn.eventually (large_eventually ip.rp.fc.fb.hL)]
    with i he h₁ h₂
  exact ⟨⟨D.base,h₁.1,D.near,h₁.2,he.1,he.2,he.1.2.le.trans J.unit.le,
    (div_pos S.short.1 he.1.1).le,(mul_div_cancel₀ _ he.1.1.ne').trans_le S.localTime⟩,
    rfl,h₂,zero_le_one⟩

lemma Background.singular (D : Background h a v) (S : Slice J (flat a,v) H τ)
    (hH : p.h < H) (hl : 0 < p.L) (hn : Tendsto N atTop atTop)
    (he : Tendsto e atTop (𝓝[>] (0:ℝ))) (ha : allowed lam)
    (hr : approaches (fun i => e i*μ p (N i)) lam) :
    Batch h (flat a,v) H 1 τ (addedInput p a v H ∘ N) N e
      (Sampling.signal hl (m.graph 0) a (down p v) lam) := by
  refine ⟨one_pos,hn,D.motion S hH hn ?_,
    singular_impulse hl J S.short D.base D.regular hn he ha hr⟩
  filter_upwards [he.eventually (Ioo_mem_nhdsGT h.H.hE),he.eventually (Ioo_mem_nhdsGT h.W.pos)]
    with _ h₁ h₂
  exact ⟨h₁,h₂.2⟩

lemma Background.positive (D : Background h a v) (S : Slice J (flat a,v) H τ)
    (hH : p.h < H) (hl : 0 < p.L) (hn : Tendsto N atTop atTop)
    (he : Tendsto e atTop (𝓝 t)) (ht : 0 < t)
    (hi : ∀ᶠ i in atTop, e i ∈ Ioo 0 E ∧ e i < h.d₀) :
    Batch h (flat a,v) H 1 τ (addedInput p a v H ∘ N) N e
      (Sampling.signal hl (m.graph 0) a (down p v) none) :=
  ⟨one_pos,hn,D.motion S hH hn hi,
    positive_impulse hl J S.short D.base D.regular hn he ht (hi.mono fun _ h => h.1)⟩

theorem Background.singular_response (D : Background h a v) (S : Slice J (flat a,v) H τ)
    (hH : p.h < H) (hl : 0 < p.L) (hn : Tendsto N atTop atTop)
    (he : Tendsto e atTop (𝓝[>] (0:ℝ))) (ha : allowed lam)
    (hr : approaches (fun i => e i*μ p (N i)) lam)
    (hw : B.δ < W.radius) (L₀ : Linearized W (down p v)) :
    InitialResponse p m (flat a,v) (addedInput p a v H ∘ N) H N 1 e τ
      (L₀.path (Sampling.signal hl (m.graph 0) a (down p v) lam)) :=
  reduced_kick S (D.singular S hH hl hn he ha hr) he (ball_member h.hh hw D.base) L₀

end FoldExit.Relaxation
