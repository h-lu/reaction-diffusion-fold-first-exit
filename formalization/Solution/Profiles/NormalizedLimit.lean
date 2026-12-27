module

public import Solution.Profiles.Amplitude

public section

/-! # Normalized density and Laplacian limits along compensated inputs -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Profiles

set_option autoImplicit false
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming
open FoldExit.Observation FoldExit.Estimate FoldExit.Regularity FoldExit.Smoothing
open FoldExit.ReducedError FoldExit.Tails FoldExit.LocalFlow FoldExit.Leakage FoldExit.Sensitivity FoldExit.Kernel
open FoldExit.Coupling FoldExit.Background FoldExit.Principal FoldExit.Detection

variable {p : Model} {B D : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {W : Sensitivity.Domain ip B m} {hl : 0 < p.L}
  {u v w z : X} {ys : ℕ → Input} {ts ss : ℕ → ℝ}
  {φ ψ : Reaction} {lam : Option ℝ} {fast : Bool} {Z Y : X →L[ℝ] X}


open FoldExit.Dual FoldExit.Stationary FoldExit.Homogeneous FoldExit.Curvature FoldExit.Density
variable {ι : Type} {l : Filter ι} {r : ι → ℝ} {vs : ι → X} {u' v' w' z' : X}

open FoldExit.Boundary FoldExit.ArcTest
variable {q₀ : Plane} {u₀ v₀ : ℝ} {ψ₀ : ℝ → ℝ}


lemma normalize_limit {us : ι → X} (ha : a ≠ 0)
    (ht : Tendsto (fun i => r i • us i) l (𝓝 (a • w))) :
    Tendsto (fun i => (a⁻¹*r i) • us i) l (𝓝 w) := by
  have hh := ht.const_smul a⁻¹
  rw [inv_smul_smul₀ ha] at hh
  simpa only [smul_smul] using hh

variable {R : SlowValue p B} (P : Compensation R (primary p j) (secondary p j))


lemma Compensation.normalized (ha : admissible p) (J : Upper.Context h) (hw : B.δ < W.radius)
    (hj : 0 < j) (he : amplitude ip B m R j ≠ 0) :
    let g := fun s => gradient p B m (down p (P.entry s))
    let c := fun s : ℝ => (amplitude ip B m R j)⁻¹ * s⁻¹
    Tendsto (fun s => c s • g s) (𝓝[≠] 0) (𝓝 (cosine p j)) ∧
    Tendsto (fun s => c s • laplace p (g s)) (𝓝[≠] 0) (𝓝 (-μ p j • cosine p j)) ∧
    ∀ᶠ s in 𝓝[≠] 0, FoldExit.lap p (c s • g s) (c s • laplace p (g s)) := by
  intro g c
  have hl := ip.rp.fc.fb.hL
  have hx := primary_shape p j
  have hy := secondary_shape hl j
  obtain ⟨A,hA,hi⟩ := P.bounds hl h.hh hx hy 6
  have hu := smul_lap (cosine_lap p j) (amplitude ip B m R j)
  obtain ⟨h₁,h₂,h₃⟩ := trace_limit ha J hw
    ((P.near hl h.hh hx hy).mono_left nhdsWithin_le_nhds)
    (P.scaled hl h.hh hx hy) hA (hi.filter_mono nhdsWithin_le_nhds)
    (density_mode ip B m R hj) hu
  exact ⟨normalize_limit (us:=g) he h₁,normalize_limit (us:=fun s => laplace p (g s)) he h₂,
    h₃.mono fun s hs => smul_lap hs (c s)⟩

end FoldExit.Profiles
