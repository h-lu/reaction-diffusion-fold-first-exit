module

public import Solution.Incoming.OperatorWindow

@[expose] public section

/-! # A common bound for the first correction on both incoming paths -/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {n : ℕ} {v : X}
    {b c σ r : ℝ} {z : Contact} {w : X}

structure RootField (ip : IncomingParams p) (n : ℕ) (v : X) : Prop where
  lower : onLower p n (buildChart ip.rp.fc n) v
  small : ‖v‖ < ip.R_inc
  graph : ‖(buildChart ip.rp.fc n).lower v‖ < ip.R_inc

lemma RootField.mean (h : RootField ip n v) :
    |(buildChart ip.rp.fc n).low v| < ip.R_inc := by
  have hh := lag_by_distance ip n 0 v h.small
  dsimp only at hh
  rw [show avg 0 = 0 from rfl,zero_sub,abs_neg,zero_sub,norm_neg] at hh
  exact hh.trans_lt h.graph

lemma ReducedWindow.field (h : ReducedWindow ip D n b c σ z w) (t : ℝ) (ht : t ∈ Icc 0 z.T) :
    RootField ip n (z.path t) :=
  ⟨h.red.2.2.1 t ht,(h.path t ht).1.trans_le D.hinc,
    D.graph n ((h.path t ht).2.trans (half_lt_self D.hR)) (h.path t ht).1⟩

def OperatorWindow.size (A : OperatorWindow ip) :=
  ip.R_inc + slowSize ip + A.Fbound + A.Gbound

lemma OperatorWindow.positive (A : OperatorWindow ip) : 0 < A.size := by
  have := ip.hR_inc_pos
  have := slowSize_pos ip
  have := A.hF
  have := A.hG
  unfold size
  positivity

lemma RootField.bounds (h : RootField ip n v) (A : OperatorWindow ip) :
    PathBound ip n v A.size := by
  have h₁ : ip.R_inc + slowSize ip ≤ A.size := by
    unfold OperatorWindow.size
    linarith only [A.hF,A.hG]
  have h₂ : A.Fbound ≤ A.size := by
    unfold OperatorWindow.size
    linarith only [ip.hR_inc_pos,slowSize_pos ip,A.hG]
  have h₃ : A.Gbound ≤ A.size := by
    unfold OperatorWindow.size
    linarith only [ip.hR_inc_pos,slowSize_pos ip,A.hF]
  refine ⟨?_,(norm_partial_parameter (A.fast n) h.graph h.small).trans h₂,
    (norm_partial_parameter (A.slow n) h.graph h.small).trans h₃,
    (norm_partial_fast (A.slow n) h.graph h.small).trans h₃,
    ((A.slow n).bound _ (joint_zero_mem h.graph h.small)).trans h₃⟩
  exact (norm_add_le _ _).trans ((add_le_add ((norm_lapToNeg1_le p v).trans h.small.le)
    ((norm_invQCLM_le _ _).trans (slowSize_bound ip n
      ⟨le_rfl,ip.he_safe_pos.le⟩ h.graph h.small))).trans h₁)

lemma compare_root_height {H A C : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hH : r/4 ≤ H) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    (A + C * Real.sqrt H) / Real.sqrt H ≤ (2*A + C) / Real.sqrt r := by
  have hs := Real.sqrt_pos.mpr hr
  have hH' := Real.sqrt_pos.mpr ((by positivity : 0 < r/4).trans_le hH)
  have hh : Real.sqrt r ≤ 2 * Real.sqrt H := by
    refine (Real.sqrt_le_sqrt (show r ≤ 4 * H by linarith only [hH])).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num),show Real.sqrt 4 = 2 by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
      norm_num]
  rw [add_div,mul_div_cancel_right₀ _ hH'.ne',add_div]
  refine add_le_add ?_ (le_div_self hC hs (Real.sqrt_le_one.mpr hr1))
  rw [div_le_div_iff₀ hH' hs]
  linarith only [mul_le_mul_of_nonneg_left hh hA]

lemma RootField.du_bound (h : RootField ip n v)
    (hr : 0 < r) (hr1 : r ≤ 1) (hH : r/4 ≤ (buildChart ip.rp.fc n).height v) :
    ‖duNeg1 ip.rp.fc n v‖ ≤ lowerBoundCoeff ip / Real.sqrt r := by
  have hv := ip.hFv_bd n _ v h.mean h.small h.graph
  have h' := norm_duNeg1_le ip.rp.fc n h.lower
    ((by positivity : 0 < r/4).trans_le hH) ip.hM_fv_nn hv
  have := mu_pos ip.rp.fc.fb.hL one_pos
  have := ip.rp.fc.fb.gp.hC₁_pos
  have := ip.rp.fc.fb.gp.hR_pos
  have := ip.hM_fv_nn
  exact h'.trans (compare_root_height hr hr1 hH (by positivity) (by positivity))

end FoldExit.Incoming
