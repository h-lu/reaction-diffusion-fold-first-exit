module

public import Solution.Correction.MemorySob

@[expose] public section

/-! # The two negative norms of the omitted stationary field -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Correction
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
variable {H : Patch h}

def scale (p : Model) (n : ℕ) := 1/q p n^p.h

lemma scale_pos (p : Model) (n : ℕ) : 0 < scale p n :=
  one_div_pos.mpr (pow_pos (q_pos _ _) _)

lemma tail_weak (hh : 1 ≤ p.h) (hu : Sob p (order p) u C) (n : ℕ) :
    weak p (order p) (high n u) ≤ scale p n*C := by
  have h₁ := weak_high (high_bound hu n)
  rwa [show order p+1=p.h by unfold order; omega] at h₁

lemma lower_antitone (p : Model) (hjk : k ≤ j) (u : X) :
    ‖lower p j u‖ ≤ ‖lower p k u‖ := by
  apply Analytic.compare_norm
  intro i
  have hp := q_pos p i
  rw [lower_apply,lower_apply,abs_div,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (Real.sqrt_le_sqrt (pow_le_pow_right₀ (q_ge_one p i) hjk))

lemma lap_identity (hl : lap p u (-v)) (k : ℕ) :
    lower p k u = lower p (k+2) (u+v) := by
  have he : invQCLM p (u+v) = u := by
    ext i
    have hh := hl i
    rw [lp.coeFn_neg,Pi.neg_apply,neg_mul,neg_inj] at hh
    rw [invQCLM_apply,lp.coeFn_add,Pi.add_apply,hh,div_eq_iff (q_pos p i).ne',q]
    ring
  rw [lower_add,lower_two,he]

lemma stationary_tail (hh : 1 ≤ p.h) (hl : lap p u (-v)) (hu : Sob p (order p) u A)
    (hv : Sob p (order p) v C) (hj : order p ≤ j) (n : ℕ) :
    ‖lower p j (high n u)‖ ≤ scale p n*(A+C) := by
  refine (lower_antitone p hj _).trans ?_
  rw [lower_high,lap_identity hl,← lower_high]
  exact tail_weak hh (sob_add hu hv) n

lemma lap_projected (hl : lap p u (-v)) (hl' : lap p u' (-v')) (n : ℕ) :
    lap p (proj n u'-u) (-(proj n v'-v)) := by
  intro i
  have hh := hl i
  have hh' := hl' i
  simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_neg,Pi.neg_apply,proj_apply] at *
  split <;> linarith only [hh,hh']

lemma projected_inverse (hγ : 0 < γ) (hl : lap p u (-proj n v))
    (hl' : lap p u' (-v')) (hp : proj n u = u) (j : ℕ) :
    γ*‖lower p j (u'-u)‖ ≤ ‖lower p j (v'-v-(-γ) • (u'-u))‖ + γ*‖lower p j (high n u')‖ := by
  have he := energy_inverse hγ (lap_projected hl hl' n) j
  have hi : proj n v'-proj n v-(-γ) • (proj n u'-u) = proj n (v'-v-(-γ) • (u'-u)) := by
    rw [← projCLM_eq_proj n (_- _ • _),map_sub,map_smul,map_sub,map_sub]
    simp only [projCLM_eq_proj,hp]
  rw [hi,lower_proj] at he
  have ht := he.trans (norm_proj_le _ _)
  conv_lhs => rw [show u'-u = (proj n u'-u)+high n u' by unfold high; abel,map_add]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) hγ.le).trans
    (by rw [mul_add]; exact add_le_add ht le_rfl)

end FoldExit.Correction
