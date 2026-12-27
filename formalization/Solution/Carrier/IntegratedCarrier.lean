module

public import Solution.Carrier.CarrierIntegral

@[expose] public section

/-! # Time rescaling of the error on the carrier -/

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

def transientError (A : Damped.Constants h x) (n j : ℕ) (α ε T t : ℝ) :=
  waveAmp p n α * decay A n j α ε T (ε*μ p n*t)

lemma transient_major (P : Perturbation h x y ε T false p.h n j α) (A : Damped.Constants h x) :
    Majorant T (transientError A n j α ε T) :=
  ⟨(continuous_const.mul ((decay_major P A).1.comp
      (continuous_const.mul continuous_id))).continuousOn,
    fun _ _ => mul_nonneg (height_nn _ _ _ P.amp) ((decay_major P A).2 _)⟩

lemma transient_sq (P : Perturbation h x y ε T false p.h n j α)
    (hw : Sob p 3 (settled p m x) A₀.L)
    (hk : fixedLoss ip.rp.fc.fb.hL h.W.slope (settled p m x) n j α ε ≤ 1) :
    mass ε T (fun t => transientError A₀ n j α ε T t ^ 2) ≤ Separation.mass p p.h n α *
      ∫ s in Ici (0:ℝ), decay A₀ n j α ε T s ^ 2 := by
  let f := fun s => decay A₀ n j α ε T s ^ 2
  have hi : IntegrableOn f (Ici 0) := (Sampling.exp_envelope ((1+(A₀.L+A₀.L))^2)).mono'
    (((decay_major P A₀).1.pow 2).continuousOn.aestronglyMeasurable measurableSet_Ici)
    (ae_of_all _ (decay_sq_major P hw hk))
  have hm := one_pos.trans_le P.large.full
  have he := P.param.1
  have hd := mul_pos he hm
  have heq : mass ε T (fun t => transientError A₀ n j α ε T t ^ 2) =
      Separation.mass p p.h n α * ∫ s in (0:ℝ)..(ε*μ p n*T), f s := by
    simp only [transientError,mul_pow,mass,Separation.mass,waveAmp]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left f hd.ne',
      mul_zero,smul_eq_mul]
    field_simp
  rw [heq,intervalIntegral.integral_of_le (mul_nonneg hd.le P.time)]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hi (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall
      fun _ hs => hs.1.le)) (div_nonneg (sq_nonneg _) hm.le)

end FoldExit.Carrier
