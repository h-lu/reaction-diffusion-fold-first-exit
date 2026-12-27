module

public import Solution.FirstVariation.FittedTrials

@[expose] public section

/-! # Relative frequency scales for the three probe regimes -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Background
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

def frequency (p : Model) (fast : Bool) (n : ℕ) (ε : ℝ) := Injection.speed fast ε * μ p n

def rates (p : Model) (fast : Bool) (N : ℕ → ℕ) (e : ℕ → ℝ) (i : ℕ) :=
  frequency p fast (N i) (e i)

def ratio (fast : Bool) (d : ℕ) (lam : Option ℝ) : Option ℝ :=
  if fast then none else if d = 0 then lam else some 0

lemma ratio_allowed (ha : FoldExit.allowed lam) (fast : Bool) (d : ℕ) :
    FoldExit.allowed (ratio fast d lam) := by
  unfold ratio
  split_ifs
  · exact trivial
  · exact ha
  · exact le_rfl

lemma scales (hl : 0 < p.L) (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝[>] 0))
    (fast : Bool) : Scaling e (rates p fast N e) := by
  have hm : Tendsto (fun i => μ p (N i)) atTop atTop := (Curvature.frequency_limit hl).comp hn
  have hp := he.eventually self_mem_nhdsWithin
  refine ⟨he,?_,?_⟩
  · filter_upwards [hp,hm.eventually (eventually_gt_atTop 0)] with i hi hm'
    exact mul_pos (by unfold Injection.speed; split <;> [exact one_pos; exact hi]) hm'
  cases fast with
  | false =>
    refine hm.congr' ?_
    filter_upwards [hp] with i hi
    change 0 < e i at hi
    change μ p (N i) = e i*μ p (N i)/e i
    rw [mul_div_cancel_left₀ _ hi.ne']
  | true =>
    apply tendsto_atTop_mono' _ _ hm
    filter_upwards [hp,he.eventually (Ioo_mem_nhdsGT one_pos),
      hm.eventually (eventually_gt_atTop 0)] with i hi hi' hm'
    simp only [rates,frequency,Injection.speed,ite_true,one_mul]
    exact le_div_self hm'.le hi'.1 hi'.2.le

lemma vanishing_ratio (hl : 0 < p.L) (hn : Tendsto N atTop atTop)
    (he : Tendsto e atTop (𝓝[>] 0)) (hg : regime p false d N e) (hd : 0 < d) :
    Tendsto (fun i => e i * μ p (N i)) atTop (𝓝 0) := by
  change Tendsto (fun i => e i * q p (N i)^d) atTop (𝓝 0) at hg
  have hp := he.eventually self_mem_nhdsWithin
  have hm := hn.eventually (eventually_gt_atTop 0)
  refine squeeze_zero' ((hp.and hm).mono fun i hi =>
    (mul_pos hi.1 (mu_pos hl hi.2)).le) ?_ hg
  filter_upwards [hp,hm] with i he' hn'
  have hq : 1 ≤ q p (N i) := le_add_of_nonneg_right (mu_pos hl hn').le
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ hq hd.ne')) (le_of_lt he')

lemma ratios (hl : 0 < p.L) (hn : Tendsto N atTop atTop)
    (he : Tendsto e atTop (𝓝[>] 0)) (hg : regime p fast d N e)
    (hr : approaches (fun i => e i*μ p (N i)) lam) :
    approaches (rates p fast N e) (ratio fast d lam) := by
  cases fast with
  | true =>
    change Tendsto (fun i => (1:ℝ)*μ p (N i)) atTop atTop
    simp only [one_mul]
    exact (Curvature.frequency_limit hl).comp hn
  | false =>
    by_cases hd : d = 0
    · subst d; exact hr
    simp only [ratio,hd,Bool.false_eq_true,ite_false]
    exact vanishing_ratio hl hn he hg (Nat.pos_of_ne_zero hd)

end FoldExit.Background
