module

public import Solution.Profiles.ArcValues

@[expose] public section

/-! # Nonzero amplitude of the linearized density -/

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


def SlowValue.gain (R : SlowValue p B) (j : ℕ) :=
  dx R.law 0 + dy R.law 0 * μ p j

lemma SlowValue.gain_ne (R : SlowValue p B) (J : Upper.Context h) (j : ℕ) : R.gain j ≠ 0 := by
  have he := R.formula J.reg 1 (μ p j)
  simp only [mul_one] at he
  have hp := h.W.slope
  unfold dissipation at hp
  intro hn
  unfold gain at hn
  rw [hn,mul_zero,add_zero,state] at he
  linarith only [he,hp,show 0 ≤ μ p j from sq_nonneg _]

lemma SlowValue.law_primary (R : SlowValue p B) (j : ℕ) :
    lawD R.law (primary p j) = R.gain j • cosine p j := by
  simp only [lawD_apply,primary,smul_smul,gain,add_smul]

def amplitude (ip : IncomingParams p) (B : Box) (m : Family) (R : SlowValue p B) (j : ℕ) :=
  symbol ip B m j * R.gain j

lemma amplitude_ne (J : Upper.Context h) (R : SlowValue p B) :
    ∀ᶠ j in atTop, amplitude ip B m R j ≠ 0 := by
  filter_upwards [weight_nonzero ip.rp.fc.fb.hL ip B m] with j hj
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hj)) (R.gain_ne J j)

lemma density_mode (ip : IncomingParams p) (B : Box) (m : Family) (R : SlowValue p B)
    (hj : 0 < j) (i : ℕ) :
    (amplitude ip B m R j • cosine p j : X) i =
      symbol ip B m i * Q (lawD R.law (primary p j)) i := by
  rw [R.law_primary,cosine,← QCLM_eq_Q,map_smul,map_smul,QCLM_eq_Q,axis_Q hj]
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,axis_apply,amplitude]
  split
  · subst i; ring
  simp

end FoldExit.Profiles
