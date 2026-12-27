module

public import Solution.FiniteValue.ModeCutoff

@[expose] public section

/-! # Summable mode bounds for regularized limits -/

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
variable {d₀ : RangeData h}

def totalMass (p : Model) := ∑' n, (q p n)⁻¹

lemma mass_nonneg (p : Model) : 0 ≤ totalMass p :=
  tsum_nonneg fun _ => inv_nonneg.mpr (q_pos _ _).le

lemma sum_modes (hL : 0 < p.L) (hA : 0 ≤ A) (hb : ∀ n, |w n| ≤ A/q p n^(j+1)) :
    Sob p j w (Real.sqrt (A^2*totalMass p)) := by
  refine ⟨Real.sqrt_nonneg _,?_⟩
  intro N
  rw [Real.sq_sqrt (mul_nonneg (sq_nonneg A) (mass_nonneg p))]
  have ht : ∑ n ∈ Finset.range N, (q p n)⁻¹ ≤ totalMass p :=
    (summable_inv_q hL).sum_le_tsum _ (fun _ _ => inv_nonneg.mpr (q_pos _ _).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (sq_nonneg A))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro n _
  have he := (hb n).trans (div_le_self hA (one_le_pow₀ (q_ge_one p n)))
  have hh := mul_le_mul (hb n) he (abs_nonneg _) (div_nonneg hA (pow_pos (q_pos _ _) _).le)
  rw [← sq,sq_abs] at hh
  refine (mul_le_mul_of_nonneg_left hh (pow_pos (q_pos p n) j).le).trans_eq ?_
  have := q_pos p n
  rw [pow_succ]
  field_simp

lemma regular_limit {ι : Type} {u : ι → X} {y : ι → ℝ → X}
    (hL : 0 < p.L) (hc : c ∈ Ioc 0 1) (hC : 0 ≤ C)
    (he : ∀ i r, r ∈ Ioc 0 c → ‖y i r-u i‖ ≤ C*Real.sqrt r*logWeight r)
    (hh : ∀ j, ∃ A > (0:ℝ), ∀ i r, r ∈ Ioc 0 c → Sob p j (y i r) (A*logWeight r)) :
    regularFamily p u := by
  apply regular_of
  intro j
  obtain ⟨A,hA,hb⟩ := hh ((j+1)*2*2)
  let D := (A+C)*4/c
  have hd : 0 ≤ D := by have := hc.1; unfold D; positivity
  refine ⟨Real.sqrt (D^2*totalMass p)+1,by positivity,?_⟩
  intro i
  refine (sum_modes hL hd ?_).mono (le_add_of_nonneg_right zero_le_one)
  exact cutoff_coordinate hc hA.le hC (fun r hr => ⟨y i r,hb i r hr,he i r hr⟩)

end FoldExit.FiniteValue
