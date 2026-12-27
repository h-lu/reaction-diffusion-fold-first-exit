module

public import Solution.Incoming.DriftWindow

@[expose] public section

/-! # Uniform terminal expansion at the precision used for inner matching -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {n : ℕ}
    {v w : X} {b c σ M θ s t d : ℝ} {z : Contact} {J : LagRates}

def reducedCost (A : OperatorWindow ip) (J : LagRates) (b M : ℝ) :=
  let G := 4 * psiSize A M
  let L := driftBounded A J M
  arcCost (b/4) G L (4*(A.Gbound*(5/4))) + (L+G)

theorem UniformPath.expansion (u : UniformPath ip b M)
    (h : ReducedWindow ip D n b c σ z w) (q : RootTube ip D n b z J)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) (A : OperatorWindow ip)
    (hb : 0 < b) (hT : z.T ≤ 1) (ht : t ∈ Icc (b/4) z.T) :
    let g := buildChart ip.rp.fc n
    let d := z.T-t
    ‖z.path t-z.v+d • z.V - cubicPrimitive d • driftAmplitude p n g z‖ ≤
      reducedCost A J b M * d^(7/4:ℝ) := by
  obtain ⟨V,he,hd,hv⟩ := u.velocity_arc h q hc A hb hT
  have hp : 0 < b/4 := by positivity
  have hm : 0 ≤ driftBounded A J M := u.pos.le.trans (le_max_left _ _)
  have h₁ := hv.primitive hp (by linarith only [h.lo])
    ((sub_le_self _ hp.le).trans hT) hm
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (u.amplitude h q hc A hb).1 ht
    (h.red.2.1.2.1.mono (Icc_subset_Icc_left hp.le)) hd
  rw [he] at h₁
  exact h₁

lemma overlap_exponent {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    (r^(15/8:ℝ))^(7/4:ℝ)/r^3 = r^(9/32:ℝ) ∧
    r^(9/32:ℝ) ≤ r^(3/16:ℝ) := by
  refine ⟨?_,Real.rpow_le_rpow_of_exponent_ge hr hr' (by norm_num)⟩
  rw [← Real.rpow_mul hr.le,← Real.rpow_natCast,← Real.rpow_sub hr]
  norm_num

end FoldExit.Incoming
