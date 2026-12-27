module

public import Solution.Detection.CriteriaTransfer

@[expose] public section

/-! # Persistence of a nonzero response and transfer to polynomial backgrounds -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Detection
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Sensitivity FoldExit.Sampling FoldExit.Separation
variable {W : Domain ip B m} {J : Upper.Context h} {lam : Option ℝ} {hl : 0 < p.L}
  {z z' : ℕ → X} {uₙ : ℕ → X} {T M E' σ : ℝ} {R : ℕ → X → ℝ → Exit}
open FoldExit.SmoothInput
variable {D₁ : Box} {τ : ℕ → ℝ}

abbrev Direction := ℕ → Input → X

def visible (B : Box) (m : Family) (D : Direction) (p : Model) (j : ℕ) (x : Input) :=
  (derivative B m (down p x.2) (D j x)).1 ≠ 0

lemma visible.near {D : Direction} (hv : visible B m D p j x)
    (h : Setup ip B m E b θ I) (hr : B.δ < W.radius)
    (hx : x ∈ ball p D₁) (hs : ball p D₁ ⊆ ball p B)
    (hc : ContinuousWithinAt (D j) (ball p D₁) x) :
    ∀ᶠ y in 𝓝 x, interiorData p D₁ y → visible B m D p j y := by
  have ht : Tendsto id (𝓝[ball p D₁] x) (𝓝 x) := nhdsWithin_le_nhds
  have hi : ∀ᶠ y in 𝓝[ball p D₁] x, id y ∈ ball p B :=
    (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ hy => hs hy
  have hu := Curvature.ball_response_eventually h hr hi (hs hx) ht hc.tendsto
  have ho : ∀ᶠ y in 𝓝[ball p D₁] x, visible B m D p j y :=
    hu.fst_nhds.eventually (eventually_ne_nhds hv)
  exact (eventually_nhdsWithin_iff.mp ho).mono fun _ hy he => hy he.mem

structure WaveTest (p : Model) (B D₁ : Box) (m : Family)
    (fast : Bool) (d : ℕ) (N : ℕ → ℕ) (e : ℕ → ℝ) where
  kick : Direction
  response : ∀ j > 0, ∀ y, interiorData p D₁ y → finiteInput y →
    ∀ᶠ α in 𝓝[>] (0:ℝ), Tendsto (Separation.signal p m fast d j y α N e) atTop
      (𝓝 (derivative B m (down p y.2) (kick j y)).1)
  witness : ∃ j > 0, ∃ x, interiorData p D₁ x ∧
    ContinuousWithinAt (kick j) (ball p D₁) x ∧ visible B m kick p j x

lemma WaveTest.open_test (A : WaveTest p B D₁ m fast d N e) (h : Setup ip B m E b θ I)
    (hr : B.δ < W.radius) (hs : ball p D₁ ⊆ ball p B) :
    ∃ j > (0:ℕ), ∃ x, interiorData p D₁ x ∧
      ∀ᶠ y in 𝓝 x, interiorData p D₁ y → finiteInput y → responds p m fast d j N e y := by
  obtain ⟨j,hj,x,hx,hc,hv⟩ := A.witness
  refine ⟨j,hj,x,hx,?_⟩
  filter_upwards [hv.near h hr hx.mem hs hc] with y hy hi hf
  exact (A.response j hj y hi hf).mono fun _ ht => ⟨_,hy hi,ht⟩

theorem detection_of_waves (h : Setup ip B m E b θ I) (hr : B.δ < W.radius)
    (hw : ∀ r ∈ Ioc 0 (min B.r b), ∀ δ ∈ Ioc 0 (min B.δ b),
      ∀ (fast : Bool) (N : ℕ → ℕ) (e : ℕ → ℝ) (lam : Option ℝ),
        Tendsto N atTop atTop → Tendsto e atTop (𝓝[>] 0) → regime p fast d N e →
        allowed lam → approaches (fun i => e i*μ p (N i)) lam →
        Nonempty (WaveTest p B ⟨B.b,B.ρ,r,δ⟩ m fast d N e)) :
    detectsPairs p B m b d := by
  intro r hr' δ hd fast N e lam hn he hg ha hl'
  obtain ⟨A⟩ := hw r hr' δ hd fast N e lam hn he hg ha hl'
  exact A.open_test h hr (fun _ hx => subball (le_min_iff.mp hr'.2).1
    (le_min_iff.mp hd.2).1 hx)

end FoldExit.Detection
