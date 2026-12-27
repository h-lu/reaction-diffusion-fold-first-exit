module

public import Solution.Boundary.TraceIdentity

public section

/-! # Separate the slow coefficient by comparing two profiles -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Boundary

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

variable {y₀ : State} {a₁ a₂ c₁ c₂ : ℝ}

lemma constrained.scale (hh : constrained p φ ψ y₀ a c) (s : ℝ) :
    constrained p φ ψ y₀ (s*a) (s*c) := by
  obtain ⟨b,he,hf⟩ := hh
  exact ⟨s*b,by linear_combination s*he,by linear_combination s*hf⟩

lemma constrained.separate (hh : constrained p φ ψ y₀ a₁ c₁)
    (hg : constrained p φ ψ y₀ a₂ c₂) (hd : a₁*c₂-a₂*c₁ ≠ 0) : ψ y₀ = 0 := by
  obtain ⟨b₁,he₁,hf₁⟩ := hh
  obtain ⟨b₂,he₂,hf₂⟩ := hg
  by_contra hs
  have hb : b₂*a₁-b₁*a₂ = 0 := by
    apply (mul_eq_zero.mp (show ψ y₀ * (b₂*a₁-b₁*a₂) = 0 from ?_)).resolve_left hs
    linear_combination b₂*he₁-b₁*he₂
  exact hd ((mul_eq_zero.mp (show ψ y₀ * (a₁*c₂-a₂*c₁) = 0 by
    linear_combination a₁*hf₂-a₂*hf₁-(slope p φ y₀-φ y₀*dx p.f y₀)*hb)).resolve_left hs)

end FoldExit.Boundary
