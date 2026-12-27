module

public import Solution.Incoming.UniformRoot

@[expose] public section

/-! # Rank-independent bounds for the inhomogeneous term -/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {n : ℕ}
    {v : X} {b c σ r : ℝ} {z : Contact} {w : X} {B : Box}

def OperatorWindow.Rbound (A : OperatorWindow ip) :=
  invLinearBound ip.rp.fc * (lowerBoundCoeff ip * A.size + A.size)

def OperatorWindow.Kbound (A : OperatorWindow ip) := A.size * A.Rbound + A.size

def OperatorWindow.linear (A : OperatorWindow ip) := A.size * (lowerBoundCoeff ip + 1)

lemma OperatorWindow.Rbound_nonneg (A : OperatorWindow ip) : 0 ≤ A.Rbound :=
  mul_nonneg (pole_coefficients ip).1 (add_nonneg
    (mul_nonneg (pole_coefficients ip).2.2 A.positive.le) A.positive.le)

lemma OperatorWindow.Kbound_pos (A : OperatorWindow ip) : 0 < A.Kbound :=
  add_pos_of_nonneg_of_pos (mul_nonneg A.positive.le A.Rbound_nonneg) A.positive

lemma OperatorWindow.linear_pos (A : OperatorWindow ip) : 0 < A.linear :=
  mul_pos A.positive (add_pos_of_nonneg_of_pos (pole_coefficients ip).2.2 one_pos)

lemma RootField.Rbound (h : RootField ip n v) (A : OperatorWindow ip)
    (hr : 0 < r) (hr1 : r ≤ 1) (hH : r/4 ≤ (buildChart ip.rp.fc n).height v) :
    ‖incomingR ip.rp.fc n v‖ ≤ A.Rbound / r := by
  have hs := Real.sqrt_pos.mpr hr
  have hf := h.bounds A
  have hc := (pole_coefficients ip).2.2
  have hi := (pole_coefficients ip).1
  have hu := ((duNeg1 ip.rp.fc n v).le_opNorm _).trans
    (mul_le_mul (h.du_bound hr hr1 hH) hf.drift (norm_nonneg _) (by positivity))
  have hv := hf.fast.trans (le_div_self A.positive.le hs (Real.sqrt_le_one.mpr hr1))
  have h₁ := (norm_sub_le _ _).trans (add_le_add hu hv)
  refine (solveLin_sqrt _ _ h.lower hr hr1 hH _).trans
    ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq ?_)
  rw [div_mul_eq_mul_div (lowerBoundCoeff ip) _ A.size,← add_div,div_mul_div_comm,Real.mul_self_sqrt hr.le]
  rfl

lemma RootField.Kbound (h : RootField ip n v) (A : OperatorWindow ip)
    (hr : 0 < r) (hr1 : r ≤ 1) (hH : r/4 ≤ (buildChart ip.rp.fc n).height v) :
    ‖incomingK ip.rp.fc n v‖ ≤ A.Kbound / r := by
  have hf := h.bounds A
  have hG := hf.slow.trans (le_div_self A.positive.le hr hr1)
  have hR := h.Rbound A hr hr1 hH
  rw [OperatorWindow.Kbound,add_div,mul_div_assoc]
  refine (norm_add_le _ _).trans (add_le_add ?_ hG)
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul hf.fastDirection hR (norm_nonneg _) A.positive.le)

lemma ReducedWindow.initial_source (h : ReducedWindow ip D n b c σ z w)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) (A : OperatorWindow ip)
    (hb : b ∈ Ioo 0 ip.rp.b_max)
    (t : ℝ) (ht : t ∈ Icc 0 (b/2)) {u : X} (hp : proj n u = u) :
    ‖fderiv ℝ (slow p n (buildChart ip.rp.fc n)) (z.path t) u +
      incomingK ip.rp.fc n (z.path t)‖ ≤
        A.linear / Real.sqrt b * ‖u‖ + A.Kbound / b := by
  have ht' : t ∈ Icc 0 z.T := ⟨ht.1,by linarith only [ht.2,h.lo,hb.1]⟩
  have hb' := hb.2.le.trans ip.rp.hb_max_one
  have hf := h.field t ht'
  have hH : b/4 ≤ (buildChart ip.rp.fc n).height (z.path t) := by
    linarith only [(h.strip t ht).2.1,hb.1]
  have h₁ := slow_derivative_sqrt (D := D) hc hf.lower (h.path t ht').1
    ((h.path t ht').2.trans (half_lt_self D.hR)) hb.1 hb' hH hp (hf.bounds A).joint
  rw [div_mul_eq_mul_div]
  exact (norm_add_le _ _).trans (add_le_add h₁ (hf.Kbound A hb.1 hb' hH))

end FoldExit.Incoming
