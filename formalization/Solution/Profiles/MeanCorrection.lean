module

public import Solution.Profiles.ImplicitMean

@[expose] public section

/-! # Choosing the compensating amplitude without changing the tangent field -/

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

def sectionMap (x y : Input) : Plane →L[ℝ] Input :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight x + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight y

lemma section_apply (x y : Input) (z : Plane) :
    sectionMap x y z = z.1 • x + z.2 • y := rfl

def adjusted (x y : Input) (f : ℝ → ℝ) (s : ℝ) := sectionMap x y (s,f s)

structure Compensation (R : SlowValue p B) (x y : Input) where
  amp : ℝ → ℝ
  zero : amp 0 = 0
  tangent : HasDerivAt amp 0 0
  mean : ∀ᶠ s in 𝓝 (0:ℝ), avg (applyLaw p R.law (adjusted x y amp s)) = 0

lemma mean_law (φ : Reaction) (x : Input) (hl : lap p x.1 (-x.2)) :
    avg (lawD φ x) = dx φ 0 * avg x.1 := by
  have hz : avg x.2 = 0 := by
    have hh := hl 0
    simp [μ] at hh
    exact hh
  rw [lawD_apply]
  change dx φ 0 * avg x.1 + dy φ 0 * avg x.2 = _
  rw [hz,mul_zero,add_zero]

lemma SlowValue.first_ne (R : SlowValue p B) (J : Upper.Context h) : dx R.law 0 ≠ 0 := by
  have hh := R.formula J.reg 1 0
  have hp := h.W.slope
  unfold dissipation at hp
  intro he
  simp only [he,mul_zero,mul_one,add_zero,state] at hh
  linarith only [hh,hp]

lemma compensate (R : SlowValue p B) (J : Upper.Context h)
    (hx : lap p x.1 (-x.2)) (hy : lap p y.1 (-y.2)) (hu : avg x.1 = 0) (hv : avg y.1 ≠ 0) :
    Nonempty (Compensation R x y) := by
  obtain ⟨L₀⟩ := local_of_near p R.smooth
  have hl := ip.rp.fc.fb.hL
  have hh : HasStrictFDerivAt (applyLaw p R.law) (lawD R.law) (sectionMap x y 0) := by
    rw [map_zero]; exact L₀.strict hl
  have hs := hh.comp (0:Plane) (sectionMap x y).hasStrictFDerivAt
  have hd := avgCLM.hasStrictFDerivAt.comp 0 hs
  obtain ⟨f,hf,he,ht⟩ := zero_correction (G:=avgCLM ∘ applyLaw p R.law ∘ sectionMap x y)
    (by simp only [Function.comp_apply,map_zero,L₀.zero hl R.law_zero]) hd
    (by
      change avg (lawD R.law (sectionMap x y (1,0))) = 0
      rw [section_apply,one_smul,zero_smul,add_zero,mean_law _ _ hx,hu,mul_zero])
    (by
      change avg (lawD R.law (sectionMap x y (0,1))) ≠ 0
      rw [section_apply,one_smul,zero_smul,zero_add,mean_law _ _ hy]
      exact mul_ne_zero (R.first_ne J) hv)
  exact ⟨⟨f,hf,he,ht⟩⟩

end FoldExit.Profiles
