module

public import Solution.FiniteValue.SampleRestriction

@[expose] public section

/-! # The logarithmic loss and the remaining-time cutoff -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.FiniteValue
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}
open FoldExit.Remaining
variable {err : Moment h a → ℝ}
variable {Y Y' : Moment h a → ℕ → X} {g₁ g₂ : Moment h a → ℕ → ℝ}
variable {i : Trial h}
open FoldExit.Resolvent
variable {Q : Selection h f} {F₀ : Upper.Context h}

def loss (p : Model) := 1+2*((p.h:ℝ)+1)

lemma loss_pos (p : Model) : 0 < loss p := by unfold loss; positivity

lemma fine_one (p : Model) (n : ℕ) : fine p n ≤ 1 :=
  (div_le_one (pow_pos (q_pos p n) _)).mpr (one_le_pow₀ (q_ge_one p n))

lemma fine_log (p : Model) (n : ℕ) :
    fine p n * logWeight (fine p n ^ 2) ≤ loss p * Correction.scale p n := by
  have hq := q_pos p n
  have h₁ := q_ge_one p n
  have hh : logWeight (fine p n ^ 2) ≤ loss p * q p n := by
    rw [logWeight,Real.log_pow,fine,one_div,Real.log_inv,Real.log_pow,
      mul_neg,abs_neg,abs_of_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (Real.log_nonneg h₁))),loss]
    push_cast
    nlinarith only [h₁,mul_le_mul_of_nonneg_left
      ((Real.log_le_sub_one_of_pos hq).trans (sub_le_self _ zero_le_one))
      (by positivity : 0 ≤ 2*((p.h:ℝ)+1))]
  refine (mul_le_mul_of_nonneg_left hh (fine_pos p n).le).trans_eq ?_
  rw [fine,Correction.scale,pow_succ]
  field_simp

abbrev stop (i : Trial h) := i.finish - i.precision^2

lemma stop_valid (ha : Slice H a) (i : Trial h) (hd : i.precision^2 ≤ B.b/4) :
    B.b/4 ≤ stop i ∧ stop i ∈ Ico a i.finish := by
  have hp : 0 < i.precision := fine_pos _ _
  have ht : B.b/4 ≤ stop i := by unfold stop; linarith only [i.endpoints.1,hd]
  exact ⟨ht,(ha.stop.trans H.time).trans ht,sub_lt_self _ (by positivity)⟩

lemma stop_remaining (i : Trial h) (k : ℕ) :
    (i.z k).T-i.atRank k (stop i) = i.precision^2 := by rw [i.remaining,stop,sub_sub_cancel]

lemma stop_range (i : Trial h) (hd : i.precision^2 ≤ B.b/4) (hk : i.active k) :
    i.atRank k (stop i) ∈ Ico (B.b/4) (i.z k).T := by
  have hp : 0 < i.precision := fine_pos _ _
  have he := stop_remaining i k
  have ht : B.b/4 ≤ stop i := by unfold stop; linarith only [i.endpoints.1,hd]
  exact ⟨ht.trans (offset_bounds (sub_le_self _ (sq_nonneg _)) (i.valid hk)).1,
    sub_pos.mp (he.symm ▸ sq_pos_of_pos hp)⟩

end FoldExit.FiniteValue
