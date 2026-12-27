module

public import Solution.PositiveIndex.ScaledTaylor

public section

/-! # The normalized integral of the Hessian error vanishes -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.PositiveIndex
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
open FoldExit.Defect
variable {r' : Run}

lemma loss_limit (P : Series A₀ j d α τ N e) :
    Tendsto (fun i => lossFactor d (e i) (μ p (N i)) (weakMod A₀ (N i) α)) atTop (𝓝 0) := by
  have hl := ip.rp.fc.fb.hL
  have ht := Real.tendsto_sqrt_atTop.comp ((q_top hl).comp P.high)
  have h₁ := height_zero hl h.hh P.high α
  have h₂ := ((h₁.div_atTop ht).const_mul (rough h A₀.K)).add (h₁.const_mul 2)
  rw [mul_zero,mul_zero,add_zero] at h₂
  have h₃ := modulus_zero hl (ip.R_inc+ip.R_inc) h₂
  have h₄ := Damped.mu_zero p P.zero P.slow (le_refl d)
  simpa only [lossFactor,weakMod,totalSize,remainderSize,Function.comp_def,add_zero] using
    ((h₄.add P.inv).add h₃)

lemma price_limit (P : Series A₀ j d α τ N e) :
    Negligible τ e (units p N α) (fun i t =>
      4 * price p A₀.C (lossFactor d (e i) (μ p (N i)) (weakMod A₀ (N i) α))
        (errors A₀ j α τ N e i t) (sums A₀ j α τ N e i t)) := by
  have h₁ := P.bound.tiny P.scale (loss_limit P) (P.ready.mono fun i hi =>
    loss_nn d hi.wave.param.1.le (mu_nonneg p _) (modulus_nn ip.rp.fc.fb.hL _ _))
  have h₂ := (P.small.cross P.bound P.scale).scale (by norm_num : (0:ℝ) ≤ 2)
  have h₃ := (h₁.add h₂ (P.ready.mono fun _ hi => hi.wave.time)).scale
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (mul_pos (cost_pos p 0) A₀.fast.pos).le)
  apply h₃.mono
  exact Eventually.of_forall fun i t _ => le_of_eq (by unfold price; ring)

lemma unit_back (hl : 0 < p.L) (hn : Tendsto N atTop atTop) (e : ℕ → ℝ)
    (H : Negligible τ e (units p N α) (fun i t => μ p (N i)^d * Y₁ i t)) :
    Negligible τ e (unitSeq p false d α N e) Y₁ := by
  obtain ⟨Y,hY,h₁⟩ := H
  have hm := hn.eventually (eventually_gt_atTop 0)
  refine ⟨fun i t => (μ p (N i)^d)⁻¹ * Y i t,?_,h₁.congr' ?_⟩
  · filter_upwards [hY,hm] with i hi hi'
    have hp := pow_pos (mu_pos hl hi') d
    exact ⟨hi.1.left (inv_pos.mpr hp).le,fun t ht => (le_inv_mul_iff₀ hp).mpr (hi.2 t ht)⟩
  filter_upwards [hm] with i hi
  have hp := pow_pos (mu_pos hl hi) d
  simp only [mass_left,unitSeq,unitChange,units,Bool.false_eq_true,ite_false,inv_div]
  rw [div_eq_mul_inv (μ p (N i)^d),← mul_assoc,mul_right_comm (μ p (N i)^d),mul_inv_cancel₀ hp.ne',one_mul]

end FoldExit.PositiveIndex
