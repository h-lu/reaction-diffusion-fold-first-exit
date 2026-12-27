module

public import Solution.Expansion.EntryHessian

@[expose] public section

/-! # Localizing the solution segments to the neighborhood of the lower-order identities -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Expansion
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
open FoldExit.Background
variable {ψ : Reaction} {Z : X →L[ℝ] X}
open FoldExit.Principal
variable {z₀ : ℝ × ℝ} {u' v' ξ η : X}

def Segments (h : Setup ip B m E b θ I) :=
  ∃ δ > (0:ℝ), ∀ {x y : Input} {ε T : ℝ}, Motion h x y ε T → ε < δ →
    ∀ t ∈ Icc 0 T, let r := m.run 0 ε x
      let r' := m.run 0 ε y
      onSegment p (r.u t) (r.v t) (r'.u t) (r'.v t) (cancellation p B)

lemma shrink (J : Upper.Context h) :
    ∃ b' θ' : ℝ, ∃ h' : Setup ip B m E b' θ' I, Nonempty (Upper.Context h') ∧ Segments h' := by
  obtain ⟨A,hA,δ,hδ,_,hp⟩ := pair_interval h.H h.W.region h.heR h.hh h.smooth
    J.fast.le J.slow.le J.inside (cancel_near J.reg) one_pos
  let b' := min b δ
  have hL := h.W.bound.pos
  obtain ⟨θ',hw⟩ := width_exists h.W.slope hL (lt_min h.W.pos hδ)
  have hw' : Width (dissipation p B.b) h.L h.d₀ θ' :=
    ⟨hw.pos,hw.one,hw.window.trans (min_le_left _ _),hw.absorb⟩
  have hb : NearFolds ip h.D B m b' h.δ h.K :=
    ⟨lt_min h.near.pos hδ,h.near.patch,fun n x hx hx' =>
      h.near.inside n x hx (tiny_mono hx' (min_le_left _ _))⟩
  let h' : Setup ip B m E b' θ' I :=
    ⟨h.D,h.S,h.J,h.q₀,h.R,h.A,h.L,h.d₀,h.c,h.d,h.δ,h.K,h.hh,h.H,h.W,h.heR,h.smooth,
      hw',hb,(min_le_left _ _).trans h.shrink⟩
  refine ⟨b',θ',h',⟨⟨J.op,J.space,J.box,J.reg,J.idx,J.fast,J.slow,J.unit,J.inside⟩⟩,
    δ,hδ,?_⟩
  intro x y ε T H he t ht
  exact (hp 0 x H.base (tiny_mono H.localBase (min_le_right b δ))
    0 y H.perturbed (tiny_mono H.localPerturbed (min_le_right b δ)) ε H.param he t ht.1
    ((mul_le_mul_of_nonneg_left ht.2 H.param.1.le).trans
      (H.width.trans (hw.window.trans (min_le_right _ _))))).scalar

def LowerOn (p : Model) (φ : Reaction) (d : ℕ) (r r' : Run) (t : ℝ) :=
  onSegment p (r.u t) (r.v t) (r'.u t) (r'.v t) (Below φ d)

lemma lower_on (J : Upper.Context h) (H : Segments h) (hi : I.idx = some d)
    (hm : ∀ᶠ i in atTop, Motion h x (ys i) (e i) (τ/e i)) (he : Tendsto e atTop (𝓝[>] 0)) :
    ∀ᶠ i in atTop, ∀ t ∈ Icc 0 (τ/e i), let r := m.run 0 (e i) x
      let r' := m.run 0 (e i) (ys i)
      LowerOn p p.f d r r' t ∧ LowerOn p p.g d r r' t := by
  obtain ⟨δ,hδ,hp⟩ := H
  filter_upwards [hm,he.eventually (Ioo_mem_nhdsGT hδ)] with i h₁ h₂ t ht
  have h₃ := hp h₁ h₂.2 t ht
  exact ⟨fun a ha s hs => (h₃ a ha s hs d (J.idx.trans hi)).1,
    fun a ha s hs => (h₃ a ha s hs d (J.idx.trans hi)).2⟩

end FoldExit.Expansion
