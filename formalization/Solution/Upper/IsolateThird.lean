module

public import Solution.Upper.SharpTransfer
public import Solution.Estimate.Finite

public section

/-! # Isolating the bounded coefficient at one positive parameter -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Upper
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.AiryAsymp
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError FoldExit.Transport
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T e σ L c r δ : ℝ} {x : Input} {U : Set Input}
  {i j n N l d : ℕ} {h : Setup ip B m E b θ I} {P : Paths h l e σ}
  {G₀ : SpatialWindow ip} {H : OperatorWindow ip} {f : ℕ → Input → Exit} {A₀ : Airy}

lemma lower_terms (a b : Terms) (he : e ∈ Ioc (0:ℝ) 1) :
    size ((a.approx e-b.approx e)-e • (a.E3-b.E3)) ≤ leading a b := by
  have h₂ : η e^2 ≤ 1 := by
    rw [Estimate.eta_sq he.1]
    exact Real.rpow_le_one he.1.le he.2 (by norm_num)
  have hu : (a.approx e-b.approx e)-e • (a.E3-b.E3) =
      (a.E0-b.E0)+η e^2 • (a.E2-b.E2)+(e*ell e) • (a.Elog-b.Elog) := by
    simp only [Terms.approx,smul_sub]
    abel
  rw [hu]
  simpa only [one_mul,leading] using (Estimate.triangle _ _).trans (add_le_add
    ((Estimate.triangle _ _).trans (add_le_add le_rfl (Estimate.smul_le (sq_nonneg _) h₂ _)))
    (Estimate.smul_le (Estimate.log_nonneg he) ((eps_log he.1).trans h₂) _))

lemma isolate_third {a b : Terms} {u v : Exit} (he : e ∈ Ioc (0:ℝ) 1)
    (hu : size (u-a.approx e) ≤ C*e^(17/16:ℝ))
    (hv : size (v-b.approx e) ≤ C*e^(17/16:ℝ)) :
    e*size (a.E3-b.E3) ≤ size (u-v)+leading a b+2*C*e^(17/16:ℝ) := by
  have hi : e • (a.E3-b.E3) = ((u-v)-((a.approx e-b.approx e)-e • (a.E3-b.E3))) -
      ((u-a.approx e)-(v-b.approx e)) := by abel
  conv_lhs => rw [← abs_of_pos he.1,← Estimate.smul,hi]
  exact (Estimate.sub_triangle _ _).trans (add_le_add
    ((Estimate.sub_triangle _ _).trans (add_le_add le_rfl (lower_terms a b he)))
    ((Estimate.sub_triangle _ _).trans ((add_le_add hu hv).trans_eq (by ring))))

lemma weight_power (hs : 0 < s) (ha : A ∈ Ioc (0:ℝ) 1) (he : e = A*s^16) :
    e^(17/16:ℝ) ≤ e*s := by
  have hp : 0 < e := he.symm ▸ mul_pos ha.1 (pow_pos hs _)
  have hr : e^(1/16:ℝ) ≤ s := by
    refine (Real.rpow_le_rpow hp.le (he.trans_le
      (mul_le_of_le_one_left (pow_pos hs 16).le ha.2)) (by norm_num : (0:ℝ) ≤ 1/16)).trans_eq ?_
    rw [← Real.rpow_natCast_mul hs.le]
    norm_num
  rw [show (17/16:ℝ)=1+1/16 by norm_num,Real.rpow_add hp,Real.rpow_one]
  exact mul_le_mul_of_nonneg_left hr hp.le

end FoldExit.Upper
