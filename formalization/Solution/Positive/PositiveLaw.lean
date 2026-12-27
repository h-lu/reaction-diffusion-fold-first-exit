module

public import Solution.Positive.PositiveExit

@[expose] public section

/-! # A single positive parameter response for all admissible wave exponents -/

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

lemma added_limit (hl : 0 < p.L) (hH : p.h < H) (hn : Tendsto N atTop atTop) (a : ℝ) (v : X) :
    Tendsto (addedInput p a v H ∘ N) atTop (𝓝 (flat a,v)) := by
  have hu := ((wave_small hl hH zero_le_one 1).comp hn).const_add v
  rw [add_zero] at hu
  exact (tendsto_const_nhds (x:=flat a)).prodMk_nhds hu

lemma added_approach (D : Background h a v) (hH : p.h < H)
    (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝 t)) (ht : Live J t A)
    (hi : ∀ᶠ i in atTop, Live J (e i) A) :
    Approach J (flat a,v) t A (addedInput p a v H ∘ N) e := by
  refine ⟨D.model,D.base,ht,he,added_limit ip.rp.fc.fb.hL hH hn _ _,?_⟩
  filter_upwards [hi,hn.eventually (D.room H hH)] with _ hi' hx
  exact ⟨hi',hx.1⟩

theorem added_positive (D : Background h a v) (hH : p.h < H)
    (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝 t)) (ht : Live J t A)
    (hi : ∀ᶠ i in atTop, Live J (e i) A)
    (V₀ : Variation hl t (m.run 0 t (flat a,v))
      (Sampling.signal hl (m.graph 0) a (down p v) none)) :
    Tendsto (fun i => added p m a H (N i) v (e i)) atTop (𝓝 V₀.response) := by
  obtain ⟨τ,_,⟨S⟩⟩ := D.interval J H one_pos
  exact positive_response S (D.positive S hH hl hn he ht.param.1
    (hi.mono fun _ h => ⟨h.param,h.small⟩)) (added_approach D hH hn he ht hi) V₀

def PositiveLaw (p : Model) (m : Family) (a : ℝ) (v : X) (c : ℝ) (P : ℝ → Exit) :=
  ∀ H > p.h, ∀ t ∈ Ioc 0 c, ∀ (N : ℕ → ℕ) (e : ℕ → ℝ), Tendsto N atTop atTop →
    (∀ᶠ i in atTop, e i ∈ Ioo 0 c) → Tendsto e atTop (𝓝 t) →
    Tendsto (fun i => added p m a H (N i) v (e i)) atTop (𝓝 (P t))

theorem positive_law (D : Background h a v) (hc : ∀ t ∈ Ioc 0 c, Live J t A) :
    ∃ P, PositiveLaw p m a v c P := by
  let hl := ip.rp.fc.fb.hL
  let w := Sampling.signal hl (m.graph 0) a (down p v) none
  have hv (t : ℝ) (ht : t ∈ Ioc 0 c) :=
    variation_exists h hl D.base (hc t ht).param w
  let P : ℝ → Exit := fun t => if ht : t ∈ Ioc 0 c then (hv t ht).some.response else 0
  refine ⟨P,?_⟩
  intro H hH t ht N e hn hi he
  rw [show P t = (hv t ht).some.response from dite_eq_left ht]
  exact added_positive D hH hn he (hc _ ht) (hi.mono fun _ hi => hc _ (Ioo_subset_Ioc_self hi))
    (hv t ht).some

end FoldExit.Positive
