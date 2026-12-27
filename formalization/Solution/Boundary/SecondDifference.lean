module

public import Solution.Boundary.NeumannTrace

@[expose] public section

/-! # One-sided second differences of the continuous Neumann representative -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Boundary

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


open FoldExit.Dual FoldExit.Stationary FoldExit.Homogeneous FoldExit.Curvature FoldExit.Density
variable {ι : Type} {l : Filter ι} {r : ι → ℝ} {vs : ι → X} {u' v' w' z' : X}

lemma sinc_identity (x : ℝ) :
    Real.cos (2*x) - 1 = -2*x^2 * Real.sinc x^2 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Real.cos_two_mul',Real.sinc_of_ne_zero hx,div_pow,Real.sin_sq]
  field_simp
  ring

def phase (p : Model) (j : ℕ) (t : ℝ) := j * Real.pi / p.L * t / 2

lemma mode_difference (p : Model) (j : ℕ) (t : ℝ) :
    mode p j (edge p+t) - mode p j (edge p) =
      t^2/2 * (-μ p j) * mode p j (edge p) * (Real.sinc (phase p j t))^2 := by
  rcases j.eq_zero_or_pos with rfl|hj
  · simp [mode,μ]
  have he : (j:ℝ) * Real.pi * (edge p + t + p.L/2) / p.L = 2*phase p j t := by
    unfold edge phase
    ring
  simp only [mode,ite_eq_right hj.ne',he,show edge p + p.L/2 = 0 from neg_add_cancel _,
    mul_zero,zero_div,Real.cos_zero,mul_one]
  rw [← mul_sub_one, sinc_identity]
  unfold phase μ
  ring

lemma mode_sum (hl : 0 < p.L) (u : X) (x : ℝ) :
    Summable fun j => coef p u j * mode p j x :=
  Summable.of_norm (((summable_abs_coef hl u).mul_right (Real.sqrt 2)).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun j => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (mode_abs_le p j x) (abs_nonneg _))

def second (f : ℝ → ℝ) (a : ℝ) :=
  Tendsto (fun t => 2/t^2 * (f t - f 0)) (𝓝[>] (0:ℝ)) (𝓝 a)

lemma second_trace (hl : 0 < p.L) (hu : lap p u v) :
    second (fun t => value p u (edge p+t)) (atLeft hl v) := by
  let g := fun j => coef p v j * mode p j (edge p)
  have hh : Tendsto (fun t => ∑' j, g j * Real.sinc (phase p j t)^2)
      (𝓝[>] (0:ℝ)) (𝓝 (∑' j, g j)) := by
    refine tendsto_tsum_of_dominated_convergence (mode_sum hl v (edge p)).norm ?_
      (Eventually.of_forall fun t j => ?_)
    · intro j
      have hc : Continuous (fun t => g j * Real.sinc (phase p j t)^2) :=
        continuous_const.mul ((Real.continuous_sinc.comp (by unfold phase; fun_prop)).pow 2)
      simpa only [phase,mul_zero,zero_div,Real.sinc_zero,one_pow,mul_one] using
        (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    rw [norm_mul,norm_pow,Real.norm_eq_abs (Real.sinc _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _))
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [add_zero,value,value,← (mode_sum hl u _).tsum_sub (mode_sum hl u _),← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [← mul_sub,mode_difference]
  unfold g coef
  rw [hu j]
  field_simp

end FoldExit.Boundary
