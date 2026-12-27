module

public import Solution.Regularity.IntermediateNorm

public section

/-! # Uniform derivative bounds for projected inputs -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Regularity
open FoldExit.Spectral

open MeasureTheory
variable {p : Model} {f g u v : ℝ → ℝ} {w y : X} {D A B C M R K L t s : ℝ}
    {k i j n N : ℕ} {b : Bool}
variable {r : Reaction} {e : ℝ}
variable {c : ℕ → ℝ}

lemma poly_value (hn : 0 < N) (p : Model) (w : X) :
    value p (proj N w) = poly p false N (coef p w) :=
  funext (value_proj_eq p w hn)

lemma projection_jets (hL : 0 < p.L) (hw : ‖w‖ ≤ C) (hh : Sob p k w (C*D^k))
    (hd : 1 ≤ D) (hn : 0 < N) :
    Differentiable ℝ (value p (proj N w)) ∧
    SupJet k (value p (proj N w)) (embedding p*(2*C)) D ∧
    EnergyJet p k (deriv (value p (proj N w))) (2*C) D := by
  have hC := mul_nonneg two_pos.le ((norm_nonneg _).trans hw)
  have ht := projection_weights hw hh hd N
  rw [poly_value hn]
  exact ⟨poly_diff _ _ _ _,poly_sup_jet hL false hC hd ht,poly_deriv_jet hL false hC hd ht⟩

lemma domain_of_bound (hL : 0 < p.L) (hw : ‖w‖ ≤ C) (hy : ‖y‖ ≤ C)
    (hc : embedding p*C ≤ R) (he : |e| ≤ R) :
    inDomain (value p w) (value p y) e R := by
  intro x
  rw [domain,Metric.mem_closedBall,dist_zero_right,arg,Prod.norm_def,Prod.norm_def,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
  have hm := fun (v : X) (hv : ‖v‖ ≤ C) =>
    (value_abs_le hL v x).trans ((mul_le_mul_of_nonneg_left hv (embedding_nn p)).trans hc)
  exact max_le (hm _ hw) (max_le (hm _ hy) he)

lemma top_energy (hL : 0 < p.L) (hf : Continuous f) (hb : topBound f B) :
    squareBound p f B := by
  have hx : ∀ x, f x ^ 2 ≤ B^2 := fun x => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
  have hi := intervalIntegral.integral_mono_on (μ := volume)
    (by linarith only [hL] : -(p.L/2) ≤ p.L/2) ((hf.pow 2).intervalIntegrable _ _)
    (intervalIntegrable_const (c := B^2)) (fun x _ => hx x)
  rw [intervalIntegral.integral_const,smul_eq_mul,show p.L/2 - -(p.L/2) = p.L by ring,
    mul_comm p.L] at hi
  exact (div_le_iff₀ hL).mpr hi

end FoldExit.Regularity
