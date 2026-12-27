module

public import Solution.Carrier.CarrierBudget

public section

/-! # Dominated convergence for the squared carrier error -/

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

lemma decay_sq_major (P : Perturbation h x y ε T false p.h n j α)
    (hw : Sob p 3 (settled p m x) A₀.L)
    (hk : fixedLoss ip.rp.fc.fb.hL h.W.slope (settled p m x) n j α ε ≤ 1) (s : ℝ) :
    ‖decay A₀ n j α ε T s ^ 2‖ ≤ Real.exp (-2*s) * (1+(A₀.L+A₀.L))^2 := by
  have hh := add_le_add hk (variation_bound (multiplier_sob P.toMotion A₀ n s) hw)
  rw [Real.norm_of_nonneg (sq_nonneg _),decay,mul_pow,← Real.exp_nat_mul,
    show (↑(2:ℕ):ℝ)*(-s) = -2*s by ring,mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (allowance_nn P A₀ s) hh 2) (Real.exp_pos _).le

lemma decay_integral (J : Upper.Context h) (P : Base h x j α false)
    (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝[>] 0))
    (hg : regime p false d N e) (hd : 0 < d) (ht : τ ∈ Ioc 0 θ)
    (A : Damped.Constants h x) :
    Tendsto (fun i => ∫ s in Ici (0:ℝ), decay A (N i) j α (e i) (τ/e i) s ^ 2)
      atTop (𝓝 0) := by
  have hw := settled_sob J P hn he hg hd ht A
  have hf := fixed_limit ip.rp.fc.fb.hL h.W.slope hw h.hh hn he hg hd j α
  have hp := P.live hn he ht
  have h0 : (0:ℝ) = ∫ _ in Ici (0:ℝ), (0:ℝ) := (integral_zero _ _).symm
  conv_rhs => rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s => Real.exp (-2*s) * (1+(A.L+A.L))^2) ?_ ?_ (Sampling.exp_envelope _) ?_
  · exact hp.mono fun i hi => ((decay_major hi A).1.pow 2).continuousOn.aestronglyMeasurable
      measurableSet_Ici
  · filter_upwards [hp,hf.eventually (gt_mem_nhds one_pos)] with i hi h₁
    exact ae_of_all _ (decay_sq_major hi hw h₁.le)
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_
  simpa only [zero_pow (by decide : 2 ≠ 0)] using (decay_limit J P hn he hg hd ht A hs).pow 2

end FoldExit.Carrier
