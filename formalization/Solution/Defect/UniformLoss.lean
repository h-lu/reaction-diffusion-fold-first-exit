module

public import Solution.Defect.SlowFamily

public section

/-! # Vanishing constant terms at the pulse scale -/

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

lemma constant_small (H : ScaleAt τ e ω₀) (hf : ∀ᶠ i in atTop, 0 ≤ l i)
    (hl : Tendsto (fun i => (ω₀ i)⁻¹ * (l i)^2) atTop (𝓝 0)) :
    Vanishing τ e ω₀ (fun i _ => l i) := by
  have ht := hl.const_mul τ
  rw [mul_zero] at ht
  refine ⟨hf.mono (fun i hi => ⟨continuousOn_const,fun _ _ => hi⟩),ht.congr' ?_⟩
  filter_upwards [H.ready] with i hi
  rw [rms2,mass,intervalIntegral.integral_const,sub_zero,smul_eq_mul,← mul_assoc (e i),
    mul_div_cancel₀ _ hi.1.ne']
  ring

lemma Series.first (P : Series A₀ j d α τ N e) :
    Vanishing τ e (units p N α) (fun i _ => waveAmp p (N i) α / μ p (N i)) := by
  refine constant_small P.scale (Eventually.of_forall fun _ =>
    div_nonneg (height_nn _ _ _ P.base.pos.le) (mu_nonneg _ _)) (P.inv.congr' ?_)
  filter_upwards [P.ready] with i hi
  have hm := one_pos.trans_le hi.wave.large.full
  have ha := amp_pos p (N i) P.base.pos
  dsimp only [units,Separation.mass]
  change (μ p (N i))⁻¹ = (waveAmp p (N i) α ^ 2 / μ p (N i))⁻¹ * _
  field_simp

lemma Series.second (P : Series A₀ j d α τ N e) :
    Vanishing τ e (units p N α) (fun i _ => (e i*μ p (N i))*waveAmp p (N i) α ^ 2) := by
  refine constant_small P.scale (P.ready.mono fun i hi =>
    mul_nonneg (mul_nonneg hi.wave.param.1.le (mu_nonneg _ _)) (sq_nonneg _)) ?_
  have ht := (P.mul.pow 2).mul_const (α^2)
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at ht
  refine squeeze_zero' (P.scale.ready.mono fun _ hi =>
    mul_nonneg (inv_pos.mpr hi.2).le (sq_nonneg _)) ?_ ht
  filter_upwards [P.ready] with i hi
  have hm := one_pos.trans_le hi.wave.large.full
  have ha := amp_pos p (N i) P.base.pos
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (amp_sq h.hh (N i) α)
    (sq_nonneg (e i * μ p (N i))))
  change (waveAmp p (N i) α ^ 2 / μ p (N i))⁻¹ * _ = _
  field_simp

lemma Series.steady (P : Series A₀ j d α τ N e) :
    Vanishing τ e (units p N α) (fun i _ => steadyTerm A₀ (N i) α (e i)) := by
  have h₁ := P.second.mul (mul_nonneg (multiplierC_pos A₀).le (sq_nonneg (heightC A₀)))
  have h₂ := P.first.mul (floorC_pos A₀ P.base.pos.le).le
  simpa only [steadyTerm,uniformTerm,mul_assoc,← mul_div_assoc] using h₁.add h₂ P.scale

end FoldExit.Defect
