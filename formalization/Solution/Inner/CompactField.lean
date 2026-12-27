module

public import Solution.Inner.CompactMean

@[expose] public section

/-! # Remove the first variation of the slow field on fixed windows -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}
variable {a b s Y : ℝ} {V : X} {A : OperatorWindow ip} {H : SpatialWindow ip}
open FoldExit.AiryPole FoldExit.AiryAsymp
variable {R σ L U P : ℝ} {ψ : X}

def compactSlow (L P U : ℝ) := 1+P+(4+4*L)*U

lemma compact_slow (he : 0 < e) (h₀ : 1 ≤ ell e) (hw : ‖w‖ ≤ P) (hq : ‖ψ‖ ≤ U)
    (hb : |b| ≤ (4+4*L)*ell e)
    (hd : ‖v-((η e^2*s) • V+e • (w+b • ψ))‖/e ≤ 1) :
    ‖v-(η e^2*s) • V‖ ≤ compactSlow L P U*e*ell e := by
  have hp := (norm_nonneg _).trans hw
  have h₁ := (div_le_iff₀ he).mp hd
  rw [← sub_sub] at h₁
  have h₂ : ‖e • (w+b • ψ)‖ ≤ e*(P+(4+4*L)*ell e*U) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos he]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hw ?_)) he.le
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hb hq (norm_nonneg _) ((abs_nonneg _).trans hb)
  refine (norm_le_norm_sub_add _ (e • (w+b • ψ))).trans ((add_le_add h₁ h₂).trans ?_)
  unfold compactSlow
  linarith only [mul_le_mul_of_nonneg_left h₀ he.le,
    mul_le_mul_of_nonneg_left h₀ (mul_nonneg he.le hp)]

lemma compact_displacement (he : 0 < e) (hs : |s| ≤ L) (hv : ‖V‖ ≤ M)
    (hd : ‖v-(η e^2*s) • V‖ ≤ C*e*ell e) (hc : 0 ≤ C) :
    ‖v‖ ≤ (C+L*M)*η e^2 := by
  have h₁ := (norm_le_norm_sub_add v ((η e^2*s) • V)).trans (add_le_add hd le_rfl)
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_left (eps_log he) hc,
    mul_le_mul_of_nonneg_left (mul_le_mul hs hv (norm_nonneg _) ((abs_nonneg _).trans hs))
      (sq_nonneg (η e))]

end FoldExit.Inner
