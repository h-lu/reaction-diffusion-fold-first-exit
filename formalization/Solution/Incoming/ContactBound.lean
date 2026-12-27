module

public import Solution.Incoming.ContactInverse

@[expose] public section

/-! # Uniform bounds on the stable correction and the fast readout -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {n : ℕ}
    {v w : X} {b c σ M θ s t d : ℝ} {z : Contact} {J : LagRates}

def stableCost (A : OperatorWindow ip) (M : ℝ) :=
  invStableBound p * (A.Fbound + ip.rp.fc.fb.gp.C_v * M)

def readoutCost (A : OperatorWindow ip) (M : ℝ) :=
  A.Fbound * stableCost A M + A.Fbound

lemma ReducedWindow.contact_parameter (h : ReducedWindow ip D n b c σ z w)
    (A : OperatorWindow ip) :
    ‖F₁ p n (resting (buildChart ip.rp.fc n) z) z.v‖ ≤ A.Fbound := by
  have he := norm_partial_parameter (v := z.v) (A.fast n) h.contact_graph
    (h.field z.T (right_mem_Icc.mpr h.red.1.le)).small
  dsimp only [jointFast] at he
  exact he

lemma ReducedWindow.stable_bound (h : ReducedWindow ip D n b c σ z w)
    (A : OperatorWindow ip) (hV : ‖z.V‖ ≤ M) :
    ‖stableValue ip.rp.fc n z‖ ≤ stableCost A M := by
  let g := buildChart ip.rp.fc n
  have hf := h.field z.T (right_mem_Icc.mpr h.red.1.le)
  have hv := (fluct_derivative ip.rp.fc n (critical g z) hf.graph_radius z.V).2.2
  have hw : ‖forcingAt p n g z‖ ≤ A.Fbound + ip.rp.fc.fb.gp.C_v*M :=
    (norm_sub_le _ _).trans (add_le_add (h.contact_parameter A)
      (hv.trans (mul_le_mul_of_nonneg_left hV ip.rp.fc.fb.gp.hC_v_pos.le)))
  obtain ⟨ha,hb⟩ := h.contact_domain
  exact (solveStableNeg1_bound ip.rp.fc.fb.hL ip.rp.fc.fb.gp n ha hb _).trans
    (mul_le_mul_of_nonneg_left ((norm_invQCLM_le p _).trans hw)
      (by have := mu_nonneg p 1; positivity))

lemma ReducedWindow.readout_bound (h : ReducedWindow ip D n b c σ z w)
    (A : OperatorWindow ip) (hV : ‖z.V‖ ≤ M) :
    |readout p n (buildChart ip.rp.fc n) z (stableValue ip.rp.fc n z)| ≤ readoutCost A M := by
  have hf := h.field z.T (right_mem_Icc.mpr h.red.1.le)
  have h₁ := A.fast_derivative (v := z.v) n h.contact_graph hf.small (h.stable_bound A hV)
  have h₂ := h.contact_parameter A
  have hm (x : X) : |avg x| ≤ ‖x‖ :=
    lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) x 0
  exact (hm _).trans ((norm_add_le _ _).trans (add_le_add h₁ h₂))

end FoldExit.Incoming
