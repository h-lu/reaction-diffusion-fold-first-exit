module

public import Solution.Positive.ParameterGap

@[expose] public section

/-! # A common positive parameter range and strict separation from the initial interval -/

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
variable {E' : ℝ} {rs rs' : ℕ → Run} {xs : ℕ → Input}

structure Live (J : Upper.Context h) (ε A : ℝ) : Prop where
  param : ε ∈ Ioo 0 E
  small : ε < h.d₀
  op : ε < J.op.E
  short : ε < θ/2
  bound : 0 < A
  control : SmoothInput.control h ε A

theorem live_range (J : Upper.Context h) (q : SmoothInput.Interval h E') :
    ∃ c ∈ Ioc 0 E', ∃ Y, ∀ ε ∈ Ioc 0 c, Live J ε Y := by
  obtain ⟨Y,hy,hc⟩ := q.control
  let d := min E' (min h.d₀ (min J.op.E (θ/2)))
  have hd : 0 < d := lt_min q.range.1 (lt_min h.W.pos (lt_min J.op.hE (half_pos h.time.1)))
  refine ⟨d/2,⟨half_pos hd,(half_le_self hd.le).trans (min_le_left _ _)⟩,Y,?_⟩
  intro ε he
  have ht : ε < d := he.2.trans_lt (half_lt_self hd)
  have h₁ := lt_min_iff.mp ht
  have h₂ := lt_min_iff.mp h₁.2
  have h₃ := lt_min_iff.mp h₂.2
  exact ⟨⟨he.1,h₁.1.trans_le q.range.2⟩,h₂.1,h₃.1,h₃.2,hy,hc _ ⟨he.1,h₁.1⟩⟩

lemma later (J : Upper.Context h) (he : ε ∈ Ioo 0 E) (hx : x ∈ ball p B) :
    θ/ε < (m.run 0 ε x).t := by
  let Q := J.box.layer
  have H := Q.window.entry 0 x hx ε he
  let C := lagConstants ip Q.D Q.J Q.S.hI.le Q.S.hY.le
  have hh := H.separation C (M:=trackingCut Q.S Q.J B.ρ) le_rfl
  have hd := Q.scale.separate ε ⟨he.1,he.2.trans_le Q.cutoff⟩
  rw [div_lt_iff₀' he.1]
  linarith only [hh,hd,H.red.lo,h.time.2]

lemma Live.pos (P : Live J ε A) (hx : x ∈ ball p B) : 0 < (m.run 0 ε x).t :=
  (div_pos h.time.1 P.param.1).trans (later J P.param hx)

lemma Live.separation (P : Live J ε A) (hx : x ∈ ball p B) :
    separates B.ρ (m.run 0 ε x) := P.control.1 0 x hx

lemma Live.hits (P : Live J ε A) (hx : x ∈ ball p B) :
    avg ((m.run 0 ε x).u (m.run 0 ε x).t) = B.ρ :=
  (P.control.2 0 _ hx).1

lemma Live.drift (P : Live J ε A) (hx : x ∈ ball p B)
    (ht : t ∈ Icc (θ/ε) (m.run 0 ε x).t) :
    let r := m.run 0 ε x
    ‖state r r.t-state r t‖ ≤ A*(r.t-t) := by
  obtain ⟨hu,hv⟩ := (P.control.2 0 _ hx).2.2 _ ht
  exact max_le hu hv

end FoldExit.Positive
