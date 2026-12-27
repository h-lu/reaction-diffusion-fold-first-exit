module

public import Solution.Profiles.QuarterWave

@[expose] public section

/-! # An auxiliary smooth profile supported outside the observed arc -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Profiles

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

open FoldExit.Boundary FoldExit.ArcTest
variable {q₀ : Plane} {u₀ v₀ : ℝ} {ψ₀ : ℝ → ℝ}


def cutoff (z : State) := Real.smoothTransition (-2*z.1-1)

lemma cutoff_regular (C : ℝ) : regularOn cutoff C := by
  intro z _
  exact Real.smoothTransition.contDiffAt.comp z
    ((contDiffAt_const.mul contDiffAt_fst).sub contDiffAt_const)

def bump (p : Model) (j : ℕ) := react p cutoff 0 (cosine p j) 0

lemma bump_smooth (hl : 0 < p.L) (j : ℕ) : smooth p (bump p j) := by
  intro k
  have hv := SmoothInput.smooth_order (primary_shape p j).1 k
  obtain ⟨M,_,hM⟩ := tame_reaction hl (cutoff_regular (embedding p * ‖cosine p j‖)) k
    (norm_nonneg (cosine p j)) le_rfl
  have hh : |(0:ℝ)| ≤ embedding p * ‖cosine p j‖ := by
    rw [abs_zero]; exact mul_nonneg (embedding_nn _) (norm_nonneg _)
  exact (hM hh le_rfl (by rw [norm_zero]; exact norm_nonneg _) hv (zero_sob p k hv.nn)).summable

lemma bump_value (hl : 0 < p.L) (j : ℕ) (ht : t ∈ domK p) :
    value p (bump p j) t = Real.smoothTransition (-2*value p (cosine p j) t - 1) := by
  have hh : Range p (embedding p * ‖cosine p j‖) ‖cosine p j‖ 0 (cosine p j) 0 := by
    refine ⟨le_rfl,?_,le_rfl,?_⟩
    · rw [abs_zero]; exact mul_nonneg (embedding_nn _) (norm_nonneg _)
    · rw [norm_zero]; exact norm_nonneg _
  exact react_value hl (cutoff_regular _) hh ht

lemma bump_mean (hl : 0 < p.L) (hj : 0 < j) : avg (bump p j) ≠ 0 := by
  have hg : ∃ c ∈ domK p, 0 < value p (bump p j) c := by
    have hm := arc_mem hl hj (right_mem_Icc.mpr Real.pi_pos.le)
    refine ⟨_,hm,?_⟩
    rw [bump_value hl _ hm,cosine_value hl hj,Real.cos_pi]
    exact Real.smoothTransition.pos_of_pos (by norm_num)
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f:=fun _ => 0) (g:=value p (bump p j)) (by linarith : -(p.L/2)<p.L/2)
    continuousOn_const (continuous_value hl _).continuousOn
    (fun a ha => by rw [bump_value hl _ (Ioc_subset_Icc_self ha)]
                    exact Real.smoothTransition.nonneg _) hg
  simp only [intervalIntegral.integral_zero] at hi
  rw [avg,← analysis_value_eq hl,analysis]
  simp only [mode,↓reduceIte,mul_one]
  exact (div_pos (mul_pos (Real.sqrt_pos.mpr (q_pos _ _)) hi) hl).ne'

def secondary (p : Model) (j : ℕ) : Input := (bump p j,-laplace p (bump p j))

lemma secondary_shape (hl : 0 < p.L) (j : ℕ) : shape p (secondary p j) := by
  have hb := bump_smooth hl j
  have hd := lap_of_sob (SmoothInput.smooth_order hb 2)
  refine ⟨hb,?_,by simpa only [secondary,neg_neg] using hd⟩
  intro k
  simpa only [secondary,lp.coeFn_neg,Pi.neg_apply,neg_sq] using
    (lap_estimate (SmoothInput.smooth_order hb (k+2)) hd).summable

end FoldExit.Profiles
