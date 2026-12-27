module

public import Solution.Principal.SourceProfiles

@[expose] public section

/-! # Candidate effective direction with the slow multiplier inside the fast evolution -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Principal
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

def effective (hl : 0 < p.L) (m : Family) (fast : Bool) (d : ℕ) (lam : Option ℝ)
    (j : ℕ) (x : Input) :=
  let r := ratio fast d lam
  direction hl m x r (target p m x r (shape hl j) (weight p fast d p.f))
    (target p m x r (Sampling.mix hl j) (weight p fast d p.g))

def SourceLimit (ip : IncomingParams p) (m : Family) (fast : Bool) (d : ℕ) (x : Input)
    (j : ℕ) (α τ : ℝ) (N : ℕ → ℕ) (e : ℕ → ℝ) :=
  let l := rates p fast N e
  accurate ip m x (waves p fast x j α ∘ N) τ (depth p d) e (unitSeq p fast d α N e) l
    (samples p m x τ e l (shape ip.rp.fc.fb.hL j) (weight p fast d p.f))
    (samples p m x τ e l (Sampling.mix ip.rp.fc.fb.hL j) (weight p fast d p.g))

theorem responds (J : Upper.Context h) (P : Base h x j α fast)
    (hw : B.δ < W.radius) (R₁ : Linearized W (down p x.2))
    (H : ∀ {N : ℕ → ℕ} {e : ℕ → ℝ} {lam : Option ℝ}, Tendsto N atTop atTop →
      Tendsto e atTop (𝓝[>] 0) → regime p fast d N e →
      FoldExit.allowed lam → approaches (fun i => e i*μ p (N i)) lam →
      ∀ τ ∈ Ioc 0 θ, SourceLimit ip m fast d x j α τ N e) :
    Responds P R₁ d (fun lam => effective ip.rp.fc.fb.hL m fast d lam j x) := by
  intro N e lam hn he hg _ ha hr
  have hl := ip.rp.fc.fb.hL
  have h₁ := scales hl hn he fast
  have h₂ := ratio_allowed ha fast d
  have h₃ := ratios hl hn he hg hr
  refine profiles_trace J P hn he hw R₁ h₁ h₂ h₃ (target_Q _ _ _ _ _ _) ?_
  intro τ ht
  have hm := (P.live hn he ht).mono fun _ hi => hi.toMotion
  have hf := weight_regular h.W.region h.W.region.fast fast d
  have hg' := weight_regular h.W.region h.W.region.slow fast d
  exact ⟨_,_,source_profiles J P.member P.regular hm h₁ h₂ h₃ ht.1 hf hg'
    (shape hl j) (Sampling.mix hl j),H hn he hg ha hr τ ht⟩

end FoldExit.Principal
