module

public import Solution.Defect.ResponseCost

@[expose] public section

/-! # Absorption of the nonlinear coefficient on the renormalized scale -/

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

def gainC (_h : Setup ip B m E b θ I) := 1 + (dissipation p B.b)⁻¹
def multiplierC (A : Damped.Constants h x) := gainC h * (cost p 0 * A.C)
def heightC (A : Damped.Constants h x) := rough h A.K + 2

lemma gainC_pos (h : Setup ip B m E b θ I) : 0 < gainC h :=
  add_pos one_pos (inv_pos.mpr h.W.slope)

lemma multiplierC_pos (A : Damped.Constants h x) : 0 < multiplierC A :=
  mul_pos (gainC_pos h) (mul_pos (cost_pos _ _) A.fast.pos)

lemma heightC_pos (A : Damped.Constants h x) : 0 < heightC A :=
  add_pos (rough_pos h A.smooth) (by norm_num)

def light (A : Damped.Constants h x) (n : ℕ) (α : ℝ) :=
  3*multiplierC A * heightC A * waveAmp p n α ≤ 1/4

lemma light_eventually (A : Damped.Constants h x) (hn : Tendsto N atTop atTop) (α : ℝ) :
    ∀ᶠ i in atTop, light A (N i) α := by
  have ht := (height_zero ip.rp.fc.fb.hL h.hh hn α).const_mul (3*multiplierC A * heightC A)
  rw [mul_zero] at ht
  exact (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))).mono fun _ hi => hi.le

lemma bulk_algebra {Y u X V Z H D : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (he : 0 ≤ ε) (hH : 0 ≤ H)
    (hy : 0 ≤ Y) (hy' : Y ≤ H*a) (hx : 0 ≤ X) (hv : 0 ≤ V)
    (hu : M*u ≤ X + V) (hz : a*V ≤ D*Z) (hs : 3*K*H*a ≤ 1/4) :
    K*(M*((ε*Y+3*u)*Y)) ≤
      1/4*X + (K*H^2*(ε*M)*a^2 + 3*K*H*D*Z) := by
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hy' 2) (mul_nonneg he hM)
  have h₂ := mul_le_mul hu hy' hy (add_nonneg hx hv)
  have h₃ := mul_le_mul_of_nonneg_left hz hH
  have h₄ := mul_le_mul_of_nonneg_right hs hx
  linarith only [h₄,mul_le_mul_of_nonneg_left h₁ hK,
    mul_le_mul_of_nonneg_left h₂ hK,mul_le_mul_of_nonneg_left h₃ hK]

def uniformTerm (A : Damped.Constants h x) (n : ℕ) (α ε : ℝ) :=
  multiplierC A * heightC A^2 * (ε*μ p n) * waveAmp p n α ^ 2

def transientC (A : Damped.Constants h x) :=
  3*multiplierC A*heightC A*pairCost p A.L

lemma scaled_remainder (P : Snapshot A₀ y ε T d n j α t) (hs : light A₀ n α) :
    let hl := ip.rp.fc.fb.hL
    gainC h * (μ p n * ‖lower p 3 (remainF hl m x y ε t)‖) ≤
      1/4 * diffSize hl m x y n j α ε t + (uniformTerm A₀ n α ε +
        transientC A₀ * transientError A₀ n j α ε T t) := by
  intro hl
  have hz := P.toPulse.force P.time A₀.fast (P.lower t P.time).1
  rw [actual_f]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (mu_nonneg _ _))
    (gainC_pos h).le).trans ?_
  have hh := bulk_algebra (multiplierC_pos A₀).le (mu_nonneg p n) P.wave.param.1.le
    (heightC_pos A₀).le ((shell_major P.wave).nn t P.time) (shell_bound P.wave A₀.smooth P.time)
    (show 0 ≤ diffSize hl m x y n j α ε t from norm_nonneg _) (norm_nonneg _)
    (fast_upper hl m x y n j α ε t) P.weighted hs
  refine le_trans (le_of_eq ?_) hh
  unfold multiplierC bulk
  ring

end FoldExit.Defect
