module

public import Solution.Damped.SlowGain

@[expose] public section

/-! # Resolvent action on the two side frequencies of a high cosine -/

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

def discrepancy (p : Model) (hγ : 0 < γ) (n : ℕ) : X →L[ℝ] X :=
  (lower p 1).comp ((μ p n) • dampInv p hγ - ContinuousLinearMap.id ℝ X)

lemma discrepancy_apply (p : Model) (hγ : 0 < γ) (n : ℕ) (w : X) :
    discrepancy p hγ n w = lower p 1 ((μ p n) • dampInv p hγ w - w) := rfl

lemma on_tone (p : Model) (hγ : 0 < γ) (n k : ℕ) :
    discrepancy p hγ n (tone p k) = (μ p n / (γ + μ p k) - 1) • axis k := by
  have he : dampInv p hγ (tone p k) = (γ + μ p k)⁻¹ • tone p k := by
    ext i
    rw [dampInv_apply]
    simp only [tone,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,axis_apply]
    split
    · subst i; rfl
    simp
  rw [discrepancy_apply,he,smul_smul,map_sub,map_smul,lower_tone_one,div_eq_mul_inv,
    sub_smul,one_smul]

lemma back_rate (hl : 0 < p.L) (j k : ℕ) :
    Tendsto (fun n => μ p (n+j-k) / μ p n) atTop (𝓝 1) := by
  have h₀ : Tendsto (fun n => n+j-k) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (b+k)).mono fun i hi => by omega
  have hh := (shifted_rate hl j).div ((shifted_rate hl k).comp h₀) one_ne_zero
  rw [div_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop k] with n hn
  simp only [Pi.div_apply,Function.comp_apply]
  rw [Nat.sub_add_cancel (by omega)]
  have h₁ := mu_pos hl (show 0 < n+j by omega)
  have h₂ := mu_pos hl (show 0 < n+j-k by omega)
  have h₃ := mu_pos hl (show 0 < n by omega)
  field_simp

lemma tone_limit (hl : 0 < p.L) (hγ : 0 < γ)
    (hr : Tendsto (fun n => μ p (N n) / μ p n) atTop (𝓝 1)) :
    Tendsto (fun n => discrepancy p hγ n (tone p (N n))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [on_tone,norm_smul,axis_norm,mul_one]
  have hh := (((Curvature.frequency_limit hl).const_div_atTop γ).add hr)
  rw [zero_add] at hh
  have ht := (hh.inv₀ one_ne_zero).sub_const 1
  rw [inv_one,sub_self] at ht
  have ht' := ht.norm
  rw [norm_zero] at ht'
  refine ht'.congr' ?_
  exact Eventually.of_forall fun n => by simp only [← add_div,inv_div]

end FoldExit.Carrier
