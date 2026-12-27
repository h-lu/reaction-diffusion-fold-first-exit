module

public import Solution.Defect.DominantError

@[expose] public section

/-! # An integrated estimate including the full initial discrepancy -/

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

structure Prepared (A : Damped.Constants h x) (y : Input) (ε T : ℝ) (d n j : ℕ) (α : ℝ) : Prop
    extends Damped.Pulse A y ε T d n j α where
  fixed : Sob p 3 (settled p m x) A.L
  drift : μ p (n+j)/μ p n ≤ 2
  light : Defect.light A n α
  loss : fixedLoss ip.rp.fc.fb.hL h.W.slope (settled p m x) n j α ε ≤ 1

lemma prepared (J : Upper.Context h) (H : Segments h) (P : Base h x j α false)
    (hi : I.idx = some d) (hd : 0 < d) (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝[>] 0))
    (hg : regime p false d N e) (ht : τ ∈ Ioc 0 θ) (hs : A₀.short τ) :
    ∀ᶠ i in atTop, Prepared A₀ ((waves p false x j α ∘ N) i) (e i) (τ/e i) d (N i) j α := by
  have hw := settled_sob J P hn he hg hd ht A₀
  have hl := ip.rp.fc.fb.hL
  have hf := fixed_limit hl h.W.slope hw h.hh hn he hg hd j α
  filter_upwards [pulses J H P hi hd hn he hg ht hs, light_eventually A₀ hn α,
    ((shifted_rate hl j).comp hn).eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),
    hf.eventually (gt_mem_nhds one_pos)] with i hp hs' hr hf'
  exact ⟨hp,hw,hr.le,hs',hf'.le⟩

lemma Prepared.point (P : Prepared A₀ y ε T d n j α) (ht : t ∈ Icc 0 T) :
    Snapshot A₀ y ε T d n j α t := ⟨P.toPulse,P.fixed,P.drift,ht⟩

lemma Prepared.energy (P : Prepared A₀ y ε T d n j α) :
    mass ε T (fun t => diffSize ip.rp.fc.fb.hL m x y n j α ε t ^ 2) ≤
      4 * (ε * ((dissipation p B.b)⁻¹ * (waveAmp p n α * pairCost p A₀.L) ^ 2)) +
        16 * mass ε T (fun t => totalTerm A₀ n j α ε T t ^ 2) := by
  have hl := ip.rp.fc.fb.hL
  let w := settled p m x
  have hu := mild_scalar (μ p n) (Regularize.actual_mild P.wave.toMotion).1
  have hh := compare_mass h.W.slope P.wave.time P.wave.param.1.le hu
    (P.wave.toMotion.free.2.2.const_smul (μ p n))
    (signal_cont hl w n j α ε).continuousOn (velocity_cont hl w n j α ε).continuousOn
    (fun t _ => signal_deriv hl w n j α ε t) (total_major P.wave A₀)
    (fun _ ht => deviation_bound (P.point ht) P.light)
  refine hh.trans (add_le_add ?_ le_rfl)
  have h₁ := hu.1
  dsimp only at h₁ ⊢
  rw [h₁,P.toPulse.initial,smul_zero,zero_sub,l2,map_neg,norm_neg]
  have he := P.wave.param.1
  have hγ := h.W.slope
  have h₂ := (P.point (left_mem_Icc.mpr P.wave.time)).initial
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)
      (inv_pos.mpr hγ).le) he.le) (by norm_num)

end FoldExit.Defect
