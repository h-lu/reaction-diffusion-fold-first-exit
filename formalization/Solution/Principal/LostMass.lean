module

public import Solution.Principal.SquareRemainder

@[expose] public section

/-! # Weak oscillatory remainder after undoing the time rescaling -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Principal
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

def spill (p : Model) (n j : ℕ) (ε a t : ℝ) := (a/ε) * loss p n j (a*t)

lemma spill_majorant (hl : 0 < p.L) (n j : ℕ) (he : 0 < ε) (ha : 0 < a) (T : ℝ) :
    Majorant T (spill p n j ε a) :=
  ⟨(continuous_const.mul ((loss_cont hl n j).comp
    (continuous_const.mul continuous_id))).continuousOn,
    fun _ _ => mul_nonneg (div_pos ha he).le (norm_nonneg _)⟩

lemma spill_bound (hl : 0 < p.L) (hn : 0 < n) (hj : 0 < j)
    (he : 0 < ε) (ha : 0 < a) (ht : 0 ≤ T) :
    mass ε T (spill p n j ε a) ≤ ∫ s in Ici (0:ℝ), loss p n j s := by
  have hh : mass ε T (spill p n j ε a) = ∫ s in (0:ℝ)..(a*T), loss p n j s := by
    rw [mass,show spill p n j ε a = fun t => (a/ε) • loss p n j (a*t) from rfl,
      intervalIntegral.integral_smul,intervalIntegral.integral_comp_mul_left (loss p n j) ha.ne',
      mul_zero,smul_eq_mul,smul_eq_mul]
    field_simp
  rw [hh,intervalIntegral.integral_of_le (mul_nonneg ha.le ht)]
  exact setIntegral_mono_set (loss_int hl hn hj) (ae_of_all _ fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ hs => hs.1.le)

lemma spill_limit (hl : 0 < p.L) (hj : 0 < j) (hn : Tendsto N atTop atTop)
    (H : Scaling e l) (hτ : 0 < τ) :
    Tendsto (fun i => mass (e i) (τ/e i) (spill p (N i) j (e i) (l i))) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (integral_loss hl hj hn)
  · filter_upwards [H.positive,H.pos] with i hi hi'
    exact mass_nn hi.le (div_pos hτ hi).le (spill_majorant hl _ _ hi hi' _)
  filter_upwards [H.positive,H.pos,hn.eventually (eventually_gt_atTop 0)] with i he hl' hN
  exact spill_bound hl hN hj he hl' (div_pos hτ he).le

lemma freeze_defect (hl : 0 < p.L) (hu : ‖u‖ ≤ A) (hk : 2 ≤ k) (n j : ℕ) (s : ℝ) :
    ‖lower p k (mulX p u (Packets.square p n j s) -
      Real.exp (-2*s) • shape hl j u)‖ ≤ cost p 0*A*loss p n j s := by
  have he : shape hl j u = mulX p u (Sampling.pattern p j) := by
    rw [shape,mulXCLM_apply,mulX_comm p]
  rw [he,← mulXCLM_apply p hl u,← mulXCLM_apply p hl u,← map_smul,← map_sub,mulXCLM_apply]
  exact (Correction.lower_antitone p hk _).trans ((Packets.weak_multiply hl _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (cost_pos p 0).le) (norm_nonneg _)))

end FoldExit.Principal
