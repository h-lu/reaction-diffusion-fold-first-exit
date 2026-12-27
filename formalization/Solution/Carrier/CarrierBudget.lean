module

public import Solution.Carrier.CarrierField

@[expose] public section

/-! # A common small factor for the two side frequencies and the varying multiplier -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Carrier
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
open FoldExit.Principal
variable {z₀ : ℝ × ℝ} {u' v' ξ η : X}
variable {w' : X} {c₀ : ℝ}
open FoldExit.Expansion
variable {D₀ : ℝ}
variable {A₀ : Damped.Constants h x}
open FoldExit.Damped FoldExit.Homogeneous
open FoldExit.Packets hiding packet
variable {hγ : 0 < γ} {z₁ : ℕ → X}

def fixedLoss (hl : 0 < p.L) (hγ : 0 < γ) (w : X) (n j : ℕ) (α ε : ℝ) :=
  ‖beat hl hγ n 0 w‖ + ‖beat hl hγ n j w‖ + (μ p n)⁻¹ + ε*μ p n + waveAmp p n α

def allowance (A : Damped.Constants h x) (n j : ℕ) (α ε T s : ℝ) :=
  fixedLoss ip.rp.fc.fb.hL h.W.slope (settled p m x) n j α ε +
    variation A.L (multiplier p m x n ε T s) (settled p m x)

def decay (A : Damped.Constants h x) (n j : ℕ) (α ε T s : ℝ) :=
  allowance A n j α ε T s * Real.exp (-s)

lemma fixed_nn (hl : 0 < p.L) (hγ : 0 < γ) (w : X) (n j : ℕ) (ha : 0 ≤ α) (he : 0 ≤ ε) :
    0 ≤ fixedLoss hl hγ w n j α ε := by
  have hm := mu_nonneg p n
  have hh : 0 ≤ waveAmp p n α := height_nn p p.h n ha
  unfold fixedLoss; positivity

lemma allowance_nn (P : Perturbation h x y ε T false p.h n j α) (A : Damped.Constants h x)
    (s : ℝ) : 0 ≤ allowance A n j α ε T s :=
  add_nonneg (fixed_nn _ _ _ _ _ P.amp P.param.1.le) (variation_nn _ _ _)

lemma decay_major (P : Perturbation h x y ε T false p.h n j α) (A : Damped.Constants h x) :
    Continuous (decay A n j α ε T) ∧ ∀ s, 0 ≤ decay A n j α ε T s := by
  refine ⟨?_,fun s => mul_nonneg (allowance_nn P A s) (Real.exp_pos _).le⟩
  have ht := multiplier_cont P.toMotion n
  unfold decay allowance variation
  fun_prop

lemma fixed_limit (hl : 0 < p.L) (hγ : 0 < γ) (hw : Sob p 3 w C) (hh : 1 ≤ p.h)
    (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝[>] 0))
    (hg : regime p false d N e) (hd : 0 < d) (j : ℕ) (α : ℝ) :
    Tendsto (fun i => fixedLoss hl hγ w (N i) j α (e i)) atTop (𝓝 0) := by
  have h₁ := ((beat_limit hl hγ hw 0).comp hn).norm
  have h₂ := ((beat_limit hl hγ hw j).comp hn).norm
  have h₃ := ((Curvature.frequency_limit hl).comp hn).inv_tendsto_atTop
  have h₄ := Damped.mu_zero p he hg (k:=1) hd
  simp only [pow_one] at h₄
  simpa only [fixedLoss,waveAmp,Function.comp_def,Pi.inv_apply,norm_zero,add_zero] using ((((h₁.add h₂).add h₃).add h₄).add
    (height_zero hl hh hn α))

lemma decay_limit (J : Upper.Context h) (P : Base h x j α false)
    (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝[>] 0))
    (hg : regime p false d N e) (hd : 0 < d) (ht : τ ∈ Ioc 0 θ)
    (A : Damped.Constants h x) (hs : 0 < s) :
    Tendsto (fun i => decay A (N i) j α (e i) (τ/e i) s) atTop (𝓝 0) := by
  have hw := settled_sob J P hn he hg hd ht A
  have hf := fixed_limit ip.rp.fc.fb.hL h.W.slope hw h.hh hn he hg hd j α
  have hm := tendsto_iff_norm_sub_tendsto_zero.mp (multiplier_limit J P hn he hg hd ht.1 hs)
  simpa only [decay,allowance,variation,mul_zero,Real.sqrt_zero,zero_add,zero_mul] using
    (hf.add ((hm.const_mul (A.L+A.L)).sqrt)).mul_const (Real.exp (-s))

end FoldExit.Carrier
