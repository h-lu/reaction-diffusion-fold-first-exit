module

public import Solution.Background.SamplingSpeed

@[expose] public section

/-! # A canonical frozen solution for arbitrary initial fast data -/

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

def path (p : Model) (m : Family) (x : Input) :=
  Classical.epsilon (fun U => frozen p 0 (m.graph 0) (down p x.1) (down p x.2) U)

def rest (p : Model) (m : Family) (x : Input) :=
  (m.graph 0).lower (down p x.2)

structure BackgroundData (ip : IncomingParams p) (B : Box) (m : Family) (x : Input) : Prop where
  solution : frozen p 0 (m.graph 0) (down p x.1) (down p x.2) (path p m x)
  bound : ∀ t ≥ 0, ‖path p m x t‖ < ip.R_inc
  size : ‖down p x.2‖ < ip.R_inc
  rate : ∀ t ≥ 0, ‖path p m x t - rest p m x‖ ≤ Real.exp (-Real.sqrt B.b*t)*(B.ρ/4)
  regular : ContinuousAt (m.graph 0).lower (down p x.2)

lemma data (h : Setup ip B m E b θ I) (hx : x ∈ ball p B) : BackgroundData ip B m x := by
  obtain ⟨Z,hz,_,hr,hl₁⟩ := h.H.frozen_memory 0 hx
  obtain ⟨Y,hl₂,hb,_⟩ := (h.H.freeze 0 hx).limit
  have hw := (h.H.freeze 0 hx).hw
  simp only [proj_zero] at hr hw
  have hf : frozen p 0 (m.graph 0) (down p x.1) (down p x.2) (path p m x) :=
    Classical.epsilon_spec (p:=fun U => frozen p 0 (m.graph 0) (down p x.1) (down p x.2) U) ⟨Z,hz⟩
  have he := frozen_unique ip.rp.fc.fb.hL hf hz
  refine ⟨hf,?_,hw,?_,Sampling.lower_at_input h hx⟩
  · intro t ht
    have h₁ := (hl₁ t ht).tendsto_at (right_mem_Icc.mpr ht)
    have h₂ := (hl₂ t ht).tendsto_at (right_mem_Icc.mpr ht)
    rw [he t ht,tendsto_nhds_unique h₁ h₂]
    exact hb t ht
  intro t ht
  rw [he t ht]
  exact hr t ht

lemma BackgroundData.cont (H : BackgroundData ip B m x) :
    ContinuousOn (path p m x) (Ici 0) := H.solution.1.2.1

lemma BackgroundData.limit (H : BackgroundData ip B m x) :
    Tendsto (path p m x) atTop (𝓝 (rest p m x)) := by
  simpa only [proj_zero,rest] using H.solution.2.2

lemma BackgroundData.stationary (H : BackgroundData ip B m x) :
    ‖rest p m x‖ ≤ ip.R_inc :=
  le_of_tendsto H.limit.norm ((eventually_ge_atTop 0).mono fun t ht => (H.bound t ht).le)

end FoldExit.Background
