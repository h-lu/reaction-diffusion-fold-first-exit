module

public import Solution.Resolvent.StableField

@[expose] public section

/-! # Comparison of the contractive parts at two projected ranks -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Resolvent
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

lemma stable_gap (s : Moment h a) (hu : proj s.rank u = u) (v : X) :
    ‖stable s s.rank u-stable s 0 v‖ ≤ 2*(μ p 1)⁻¹*
      ‖rhs s s.rank u (stable s 0 v)-rhs s 0 v (stable s 0 v)‖ := by
  let D := stable s s.rank u-stable s 0 v
  let J := rhs s s.rank u (stable s 0 v)-rhs s 0 v (stable s 0 v)
  let N := negLapInv p ip.rp.fc.fb.hL
  have he : D = -N (transverse s s.rank (linear s s.rank D)) + -N J := by
    have h₁ := stable_fixed s s.left hu
    have h₂ := stable_fixed s s.right (proj_zero v)
    calc
      D = -N (rhs s s.rank u (stable s s.rank u)) - -N (rhs s 0 v (stable s 0 v)) :=
        congrArg₂ (· - ·) h₁ h₂
      _ = _ := by simp only [D,J,rhs,map_add,map_sub]; abel
  have h₃ : ‖N J‖ ≤ (μ p 1)⁻¹*‖J‖ :=
    (N.le_opNorm J).trans (mul_le_mul_of_nonneg_right (norm_negLapInv_le _) (norm_nonneg _))
  have ht := (congrArg norm he).le.trans (norm_add_le _ _)
  rw [norm_neg,norm_neg] at ht
  have h₄ : ‖N (transverse s s.rank (linear s s.rank D))‖ ≤ 1/2*‖D‖ :=
    stable_contract s s.left D
  change ‖D‖ ≤ 2*(μ p 1)⁻¹*‖J‖
  linarith

def projected (Y : Moment h a → ℕ → X) :=
  ∀ (s : Moment h a) {k}, s.active k → proj k (Y s k) = Y s k

lemma stable_compare (q : Aligned H a err) (hu : Close err Y) (hp : projected Y) :
    Close err (fun s k => stable s k (Y s k)) := by
  have hr := stable_regular q hu hp
  have hv := hr.repeat_full q
  obtain ⟨C,hC,hb⟩ := ((hu.neg.add (hv.linear q)).transverse q).pair
  have := mu_pos ip.rp.fc.fb.hL one_pos
  refine hr.both (by positivity : 0 < 2*(μ p 1)⁻¹*C) ?_
  intro s
  rw [mul_assoc]
  exact (stable_gap s (hp s s.left) _).trans (mul_le_mul_of_nonneg_left (hb s).2.2 (by positivity))

end FoldExit.Resolvent
