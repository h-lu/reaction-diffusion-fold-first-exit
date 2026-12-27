module

public import Solution.Density.AdjointFormula

public section

/-! # Recovering the entire field, including its mean, from all frequency tests -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Density

set_option autoImplicit false
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming
open FoldExit.Observation FoldExit.Estimate FoldExit.Regularity FoldExit.Smoothing
open FoldExit.ReducedError FoldExit.Tails FoldExit.LocalFlow FoldExit.Leakage FoldExit.Sensitivity FoldExit.Kernel
open FoldExit.Coupling FoldExit.Background FoldExit.Principal FoldExit.Detection

variable {p : Model} {B D : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {W : Sensitivity.Domain ip B m} {hl : 0 < p.L}
  {u v w z : X} {ys : ℕ → Input} {ts ss : ℕ → ℝ}
  {φ ψ : Reaction} {lam : Option ℝ} {fast : Bool} {Z Y : X →L[ℝ] X}


open FoldExit.Dual FoldExit.Stationary
variable {G : ℝ → X →L[ℝ] X} {U V f g : ℝ → X}
  {P : Evolution p T K G} {H : Correction.Patch h}


open FoldExit.Homogeneous FoldExit.Sampling

lemma pattern_pair (p : Model) (u : X) (j : ℕ) :
    pairing p (pattern p j) u = u 0 + u j / Real.sqrt (q p j) / Real.sqrt 2 := by
  have h₀ : flat 1 = axis 0 := by ext i; rw [flat_apply,axis_apply]
  have he (c : ℝ) (w : X) : pairing p (c • w) u = c * pairing p w u := by
    simp only [pairing,L2Inner_eq_inner_invQ,map_smul,real_inner_smul_left]
  rw [pattern,add_pair,he,h₀,axis_pair,axis_pair,q_zero,div_one,Sampling.factor]
  congr 1
  have hp := Real.sqrt_pos.mpr (q_pos p j)
  have hq := q_pos p j
  field_simp
  rw [Real.sq_sqrt hq.le,mul_comm]

lemma pattern_limit (hl : 0 < p.L) (u : X) :
    Tendsto (fun j => pairing p (pattern p j) u) atTop (𝓝 (u 0)) := by
  have hq : Tendsto (q p) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) (Curvature.frequency_limit hl)
  have hv : Tendsto (fun j => u j / Real.sqrt (q p j)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) ?_
      ((Real.tendsto_sqrt_atTop.comp hq).const_div_atTop ‖u‖)
    intro j
    rw [norm_div,Real.norm_eq_abs (Real.sqrt _),abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (lp.norm_apply_le_norm (by norm_num) u j) (Real.sqrt_nonneg _)
  simp_rw [pattern_pair]
  simpa only [zero_div,add_zero] using (hv.div_const (Real.sqrt 2)).const_add (u 0)

lemma patterns_total (hl : 0 < p.L)
    (hb : ∀ j > 0, pairing p (pattern p j) u = 0) : u = 0 := by
  have h₀ : u 0 = 0 := tendsto_nhds_unique_of_eventuallyEq (pattern_limit hl u)
    tendsto_const_nhds ((eventually_gt_atTop 0).mono hb)
  ext j
  rw [lp.coeFn_zero,Pi.zero_apply]
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · exact h₀
  have he := hb j hj
  rw [pattern_pair,h₀,zero_add] at he
  have hq := Real.sqrt_pos.mpr (q_pos p j)
  by_contra hh
  exact (div_ne_zero (div_ne_zero hh hq.ne') (by positivity)) he

end FoldExit.Density
