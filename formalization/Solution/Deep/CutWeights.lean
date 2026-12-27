module

public import Solution.Impulse.CumulativeLimits

@[expose] public section

/-! # Two frequency ranges of a negative Sobolev norm -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Deep
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Packets
open FoldExit.Separation hiding mass
open FoldExit.Convolution FoldExit.LocalFlow FoldExit.Dual FoldExit.Leakage
open FoldExit.Tails MeasureTheory
variable {γ L A M T D : ℝ} {r₁ r₂ : Run} {u₀ v₀ : X} {U V f g₁ : ℝ → X}
  {P R Y Z : ℝ → ℝ} {J : Upper.Context h}
open FoldExit.Homogeneous
open FoldExit.Injection
variable {u' v' z z' ξ η : X} {u₁ v₁ : ℝ → X} {N₀ : ℕ} {τ : ℝ}
variable {D₀ : ℝ} {F₁ G₁ F₂ G₂ : ℝ → ℝ} {a₁ b₁ : ℝ → X} {y₀ : X}
open FoldExit.Impulse

def scale (p : Model) (n k : ℕ) := Real.sqrt (q p n ^ k)
def lo (n : ℕ) (w : X) := ‖proj n w‖
def hi (p : Model) (n k : ℕ) (w : X) := scale p n k * ‖lower p k (high n w)‖

lemma scale_pos (p : Model) (n k : ℕ) : 0 < scale p n k :=
  Real.sqrt_pos.mpr (pow_pos (q_pos p n) k)

lemma scale_mono (p : Model) (k : ℕ) (hn : i ≤ n) : scale p i k ≤ scale p n k :=
  Real.sqrt_le_sqrt (pow_le_pow_left₀ (q_pos p i).le (q_mono p hn) _)

lemma lo_nn (n : ℕ) (w : X) : 0 ≤ lo n w := norm_nonneg _
lemma hi_nn (p : Model) (n k : ℕ) (w : X) : 0 ≤ hi p n k w :=
  mul_nonneg (scale_pos _ _ _).le (norm_nonneg _)

lemma lo_strong (n : ℕ) (w : X) : lo n w ≤ ‖w‖ := norm_proj_le _ _

lemma hi_strong (p : Model) (n k : ℕ) (w : X) : hi p n k w ≤ ‖w‖ := by
  have hs := scale_pos p n k
  rw [hi,← Real.norm_of_nonneg hs.le,← norm_smul]
  apply Analytic.compare_norm
  intro j
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,lower_apply,high_mode]
  split
  · simp
  next hj =>
    rw [abs_mul,abs_of_pos hs,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),← mul_div_assoc]
    exact (div_le_iff₀ (scale_pos p j k)).mpr (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (scale_mono p k (by omega)) (abs_nonneg _))

lemma lo_weak (p : Model) (hn : 0 < n) (k : ℕ) (w : X) :
    lo n w ≤ scale p n k * ‖lower p k w‖ := by
  have hs := scale_pos p n k
  rw [lo,← Real.norm_of_nonneg hs.le,← norm_smul]
  apply Analytic.compare_norm
  intro j
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,lower_apply,proj_apply]
  split
  next hj =>
    rw [abs_mul,abs_of_pos hs,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),← mul_div_assoc]
    exact (le_div_iff₀ (scale_pos p j k)).mpr (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (scale_mono p k (by omega)) (abs_nonneg _))
  rw [abs_zero]; exact abs_nonneg _

lemma hi_weak (p : Model) (n k : ℕ) (w : X) :
    hi p n k w ≤ scale p n k * ‖lower p k w‖ := by
  rw [hi,lower_high]
  exact mul_le_mul_of_nonneg_left (high_norm _ _) (scale_pos _ _ _).le

lemma split_weak (p : Model) (n k : ℕ) (w : X) :
    ‖lower p k w‖ ≤ lo n w + hi p n k w := by
  have h₀ := Correction.lower_antitone p (Nat.zero_le k) (proj n w)
  rw [lower_zero] at h₀
  have h₁ : 1 ≤ scale p n k := Real.one_le_sqrt.mpr (one_le_pow₀ (q_ge_one _ _))
  apply le_trans _ (add_le_add h₀ (le_mul_of_one_le_left (norm_nonneg _) h₁))
  exact (norm_add_le (lower p k (proj n w)) (lower p k (high n w))).trans' (by
    rw [← map_add,high,add_sub_cancel])

end FoldExit.Deep
