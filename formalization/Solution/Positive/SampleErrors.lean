module

public import Solution.Positive.TerminalSampling

@[expose] public section

/-! # An interior sequence where both normalized comparison errors vanish -/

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

def sampleError (D : Trial p ε T w) (m : Family) (x y : Input) (σ : ℝ) (k : ℕ) (t : ℝ) :=
  Convolution.component p k (D.errU m x y σ) t + Convolution.component p k (D.errV m x y σ) t

lemma sample_majorant (D : Trial p ε T w) (P : Motion h x y ε T) (σ : ℝ) (k : ℕ) :
    Majorant T (sampleError D m x y σ k) ∧
    mass ε T (sampleError D m x y σ k) = sizeSum p k ε T (D.errU m x y σ) (D.errV m x y σ) := by
  have hu : ContinuousOn (D.errU m x y σ) (Icc 0 T) :=
    ((directions P).1.const_smul σ⁻¹).sub D.fast.2.1
  have h₁ := majorant_norm hu p k
  have h₂ := majorant_norm (D.contV P σ) p k
  exact ⟨h₁.plus h₂,mass_add _ P.time h₁ h₂⟩

lemma sample_errors (S : Slice J x H τ) (P : Batch h x H α τ ys N e w)
    (hd : Accurate m x tr) :
    ∃ g : ℕ → ℝ, (∀ᶠ i in atTop, g i ∈ Icc 0 (τ/e i)) ∧
      Tendsto (fun i => e i*g i) atTop (𝓝 τ) ∧
      Tendsto (fun i => lower p (H+5) (deltaU p m x (ys i) H (N i) α (e i) (g i) -
        (tr i).ξ (g i))) atTop (𝓝 0) ∧
      Tendsto (fun i => lower p (H+5) (deltaV p m x (ys i) H (N i) α (e i) (g i) -
        (tr i).η (g i))) atTop (𝓝 0) := by
  let σ := fun i => Separation.mass p H (N i) α
  let Z := fun i => sampleError (tr i) m x (ys i) (σ i) (H+5)
  have h₀ := P.live.mono fun i hi => sample_majorant (tr i) hi.toMotion (σ i) (H+5)
  have h₁ : Tendsto (fun i => mass (e i) (τ/e i) (Z i)) atTop (𝓝 0) :=
    (S.integral P hd).congr' (h₀.mono fun _ hi => hi.2.symm)
  obtain ⟨g,hg,ht,hl⟩ := terminal_sample S.short.1 (P.positive.and (h₀.mono fun _ hi => hi.1)) h₁
  refine ⟨g,hg,ht,tendsto_zero_iff_norm_tendsto_zero.mpr ?_,
    tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  · exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => le_add_of_nonneg_right (norm_nonneg _)) hl
  · exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => le_add_of_nonneg_left (norm_nonneg _)) hl

end FoldExit.Positive
