module

public import Solution.Carrier.FiniteCarrier

public section

/-! # Resolvent convergence for a smooth spatial multiplier -/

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

lemma tone_strong (hl : 0 < p.L) (hw : Sob p 1 w C) (n : ℕ) :
    l2 p (mulX p w (tone p n)) ≤ cost p 1 * C := by
  rw [Dual.mul_eq hl]
  simpa only [l2,lower_tone_one,axis_norm,mul_one] using
    Dual.product_bound hl hw (by decide : 1 ≤ 1+2) (tone p n)

lemma tone_weak (hl : 0 < p.L) (hw : Sob p 1 w C) (n j : ℕ) :
    μ p n * ‖lower p 3 (mulX p w (tone p (n+j)))‖ ≤ cost p 1 * C := by
  rw [Dual.mul_eq hl]
  have hh := Dual.product_bound hl hw (by decide : 2+1 ≤ 1+2) (tone p (n+j))
  rw [tone_negative,Real.sqrt_sq (q_pos p _).le] at hh
  have h₁ : μ p n ≤ q p (n+j) :=
    (mu_mono p (by omega : n ≤ n+j)).trans (le_add_of_nonneg_left zero_le_one)
  refine (mul_le_mul h₁ hh (norm_nonneg _) (q_pos _ _).le).trans_eq ?_
  have hq := q_pos p (n+j)
  field_simp

lemma beat_le (hl : 0 < p.L) (hγ : 0 < γ) (hw : Sob p 1 w C) (n j : ℕ) :
    ‖beat hl hγ n j w‖ ≤ (2+γ⁻¹) * cost p 1 * C := by
  rw [beat_apply,discrepancy_apply,map_sub,map_smul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (mu_nonneg p n)]
  have hh := mul_le_mul_of_nonneg_left (dampInv_weak p hγ (mulX p w (tone p (n+j))))
    (mu_nonneg p n)
  rw [mul_left_comm] at hh
  have h₁ := hh.trans (mul_le_mul_of_nonneg_left (tone_weak hl hw n j) (by positivity))
  exact (add_le_add h₁ (tone_strong hl hw (n+j))).trans_eq (by ring)

lemma beat_limit (hl : 0 < p.L) (hγ : 0 < γ) (hw : Sob p 3 w C) (j : ℕ) :
    Tendsto (fun n => beat hl hγ n j w) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero,Metric.tendsto_nhds]
  intro δ hδ
  have ht := ((q_top hl).const_div_atTop C).const_mul ((2+γ⁻¹) * cost p 1)
  rw [mul_zero] at ht
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds (half_pos hδ)))).exists
  have h₀ := (beat_finite hl hγ j w hk).norm
  rw [norm_zero] at h₀
  filter_upwards [h₀.eventually (gt_mem_nhds (half_pos hδ))] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  have hh := beat_le hl hγ (gain_tail (k:=1) (l:=1) hw k) n j
  rw [pow_one,high,map_sub] at hh
  exact (norm_le_norm_sub_add _ _).trans_lt
    ((add_lt_add (hh.trans_lt hk') hn).trans_eq (add_halves δ))

lemma intermediate (hw : Sob p 2 w C) : Sob p 1 w (Real.sqrt (C * ‖w‖)) := by
  have hc := hw.nn
  refine ⟨Real.sqrt_nonneg _,fun n => ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun j => q p j * w j) (fun j => w j)
  simp only [mul_pow,mul_assoc,← sq] at hh
  rw [mul_pow]
  have hb := ((sob_zero (p:=p)).mpr (le_refl ‖w‖)).finite n
  simp only [weights,pow_zero,one_mul] at hb
  simp only [weights,pow_one]
  exact hh.trans (mul_le_mul (hw.finite n) hb (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (sq_nonneg _))

end FoldExit.Carrier
