module

public import Solution.Defect.ProductScale

@[expose] public section

/-! # A sequence in the slowly perturbed regime of positive index -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Defect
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
open FoldExit.Carrier
variable {H₀ : Coupling.Columns} {ξ₀ η₀ ρ₀ : X} {a₀ c₁ D₁ D₂ : ℝ}
variable {Y₁ Y₂ : ℕ → ℝ → ℝ} {ω₀ : ℕ → ℝ}

def units (p : Model) (N : ℕ → ℕ) (α : ℝ) (i : ℕ) := Separation.mass p p.h (N i) α

structure Series (A : Damped.Constants h x) (j d : ℕ) (α τ : ℝ) (N : ℕ → ℕ)
    (e : ℕ → ℝ) : Prop where
  context : Nonempty (Upper.Context h)
  base : Base h x j α false
  high : Tendsto N atTop atTop
  zero : Tendsto e atTop (𝓝[>] 0)
  slow : regime p false d N e
  pos : 0 < d
  le : d ≤ 2
  time : τ ∈ Ioc 0 θ
  ready : ∀ᶠ i in atTop, Prepared A (waves p false x j α (N i)) (e i) (τ/e i) d (N i) j α

lemma series (J : Upper.Context h) (H : Segments h) (P : Base h x j α false)
    (hi : I.idx = some d) (hd : 0 < d) (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝[>] 0))
    (hg : regime p false d N e) (ht : τ ∈ Ioc 0 θ) (hs : A₀.short τ) :
    Series A₀ j d α τ N e :=
  ⟨⟨J⟩,P,hn,he,hg,hd,Nat.le_of_lt_succ (Entry.index_lt_three (J.idx.trans hi)),ht,
    prepared J H P hi hd hn he hg ht hs⟩

lemma Series.scale (P : Series A₀ j d α τ N e) : ScaleAt τ e (units p N α) := by
  refine ⟨P.time.1,?_⟩
  filter_upwards [P.ready,P.high.eventually (eventually_gt_atTop 0)] with i hi hi'
  exact ⟨hi.wave.param.1,Separation.mass_pos ip.rp.fc.fb.hL hi' P.base.pos _⟩

lemma Series.mul (P : Series A₀ j d α τ N e) :
    Tendsto (fun i => e i * μ p (N i)) atTop (𝓝 0) := by
  simpa only [pow_one] using (Damped.mu_zero p P.zero P.slow (k:=1) P.pos)

lemma Series.inv (P : Series A₀ j d α τ N e) :
    Tendsto (fun i => (μ p (N i))⁻¹) atTop (𝓝 0) :=
  ((Curvature.frequency_limit ip.rp.fc.fb.hL).comp P.high).inv_tendsto_atTop

lemma amp_pos (p : Model) (n : ℕ) (ha : 0 < α) : 0 < waveAmp p n α :=
  div_pos ha (Real.sqrt_pos.mpr (pow_pos (q_pos p n) _))

lemma amp_sq (hh : 1 ≤ p.h) (n : ℕ) (α : ℝ) :
    μ p n * waveAmp p n α ^ 2 ≤ α^2 := by
  have h₁ := pow_pos (q_pos p n) p.h
  have h₂ : μ p n ≤ q p n ^ p.h := (le_add_of_nonneg_left
    (a:=μ p n) zero_le_one).trans (le_self_pow₀ (q_ge_one p n) (by omega))
  refine (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)).trans_eq ?_
  rw [waveAmp,height,div_pow,Real.sq_sqrt h₁.le,mul_div_cancel₀ _ h₁.ne']

end FoldExit.Defect
