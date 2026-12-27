module

public import Solution.Principal.PrincipalWeights

@[expose] public section

/-! # Slow and fast principal source profiles -/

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

def shape (hl : 0 < p.L) (j : ℕ) := mulXCLM p hl (Sampling.pattern p j)

def pulseProfile (Z : X →L[ℝ] X) (U : ℝ → X) (s : ℝ) := Real.exp (-2*s) • Z (U s)

lemma pulse_envelope (Z : X →L[ℝ] X) (hc : Continuous U) (hb : ∀ s, ‖U s‖ ≤ A)
    (hK : ‖Z‖ * A ≤ K) : Envelope K (pulseProfile Z U) := by
  refine ⟨by unfold pulseProfile; fun_prop,?_⟩
  intro s _
  rw [pulseProfile,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (((Z.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))).trans hK) (Real.exp_pos _).le

def samples (p : Model) (m : Family) (x : Input) (τ : ℝ) (e l : ℕ → ℝ)
    (Z : X →L[ℝ] X) (φ : Reaction) (i : ℕ) :=
  pulseProfile Z (along p φ (e i) (m.run 0 (e i) x) (τ/e i) (l i))

def target (p : Model) (m : Family) (x : Input) (lam : Option ℝ)
    (Z : X →L[ℝ] X) (φ : Reaction) :=
  pulseProfile Z (limitField p φ m x lam)

lemma source_profiles (J : Upper.Context h) (hx : x ∈ ball p B) (hs : regularData p x)
    (hm : ∀ᶠ i in atTop, Motion h x (ys i) (e i) (τ/e i))
    (H : Scaling e l) (ha : FoldExit.allowed lam) (hr : approaches l lam) (hτ : 0 < τ)
    (hf : regularOn φ h.R) (hg : regularOn ψ h.R) (A B : X →L[ℝ] X) :
    Profiles (samples p m x τ e l A φ) (samples p m x τ e l B ψ)
      (target p m x lam A φ) (target p m x lam B ψ) := by
  obtain ⟨a,ha',h₁⟩ := along_bound h hf
  obtain ⟨b,hb',h₂⟩ := along_bound h hg
  have point (Z : X →L[ℝ] X) {φ : Reaction} (hf : regularOn φ h.R) (s : ℝ) (hs' : 0 < s) :=
    ((Z.continuous.tendsto _).comp (along_limit J hx hs H ha hr hτ hs' hf)).const_smul
      (Real.exp (-2*s))
  refine ⟨⟨max 1 (max (‖A‖*a) (‖B‖*b)),zero_lt_one.trans_le (le_max_left _ _),?_⟩,
    point A hf,point B hg⟩
  filter_upwards [hm] with i hi
  exact ⟨pulse_envelope A (along_cont hi hf _) (h₁ hi _) (le_max_of_le_right (le_max_left _ _)),
    pulse_envelope B (along_cont hi hg _) (h₂ hi _) (le_max_of_le_right (le_max_right _ _))⟩

lemma target_Q (hl : 0 < p.L) (m : Family) (x : Input) (lam : Option ℝ) (j : ℕ) (φ : Reaction)
    (s : ℝ) :
    target p m x lam (Sampling.mix hl j) φ s = QCLM (target p m x lam (Sampling.mix hl j) φ s) := by
  rw [target,pulseProfile,map_smul]
  exact congrArg _ (fixed_Q _)

end FoldExit.Principal
