module

public import Solution.Incoming.DriftDerivative

@[expose] public section

/-! # Uniform coefficient bounds for the reduced velocity -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {n : ℕ}
    {v w : X} {b c σ M θ s t d : ℝ} {z : Contact} {J : LagRates}

lemma UniformPath.amplitude (u : UniformPath ip b M)
    (h : ReducedWindow ip D n b c σ z w) (q : RootTube ip D n b z J)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) (A : OperatorWindow ip) (hb : 0 < b) :
    let g := buildChart ip.rp.fc n
    let Y := driftAmplitude p n g z
    ‖Y‖ ≤ 4*(A.Gbound*(5/4)) ∧
    ∀ d, 0 ≤ d → ‖heat p d Y - Y‖ ≤ Real.sqrt d * (4 * psiSize A M) := by
  intro g Y
  have ht := h.field z.T (right_mem_Icc.mpr h.red.1.le)
  have h₀ : |rootSlope p n g z| ≤ 4 := by
    rw [abs_of_nonneg (show 0 ≤ rootSlope p n g z from Real.sqrt_nonneg _)]
    exact u.root_slope h q
  constructor
  · unfold Y driftAmplitude
    rw [norm_smul,Real.norm_eq_abs,← h.contact_slope hc]
    exact mul_le_mul h₀ (ht.slope_norm A hc) (norm_nonneg _) (by norm_num)
  intro d hd
  have h₁ := (norm_heat_sub_self_of_X2 (h.psi_summable hc) hd).trans
    (mul_le_mul_of_nonneg_left (h.psi_bound hc A (u.terminal h hb)) (Real.sqrt_nonneg _))
  unfold Y driftAmplitude
  rw [← heatCLM_eq_heat p d hd,map_smul,← smul_sub,norm_smul,Real.norm_eq_abs,heatCLM_eq_heat]
  exact (mul_le_mul h₀ h₁ (norm_nonneg _) (by norm_num)).trans_eq (by ring)

def driftBounded (A : OperatorWindow ip) (J : LagRates) (M : ℝ) :=
  max M (sourceRate A J M)

lemma UniformPath.velocity_arc (u : UniformPath ip b M)
    (h : ReducedWindow ip D n b c σ z w) (q : RootTube ip D n b z J)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) (A : OperatorWindow ip)
    (hb : 0 < b) (hT : z.T ≤ 1) :
    let g := buildChart ip.rp.fc n
    ∃ V : ℝ → X, V z.T = z.V ∧
      (∀ y ∈ Ioo (b/4) z.T, HasDerivWithinAt z.path (V y) (Iic y) y) ∧
      VelocityArc p V (driftAmplitude p n g z) (b/4) z.T (4*psiSize A M) (driftBounded A J M) := by
  intro g
  have hv := fun t ht => ((u.near h).2 t ht).2
  choose! V hV using hv
  have ht := right_mem_Icc.mpr (show b/4 ≤ z.T by linarith only [hb,h.lo])
  have he := ((hV z.T ht).2.2.1.derivWithin (uniqueDiffWithinAt_Iic z.T)).symm.trans
    (h.red.2.2.2.2.2.2.2.derivWithin (uniqueDiffWithinAt_Iic z.T))
  have hd := fun y (hy : y ∈ Ioo (b/4) z.T) => (hV y (Ioo_subset_Icc_self hy)).2.2.1
  have hs : Icc (b/4) z.T ⊆ Icc 0 z.T := Icc_subset_Icc_left (by positivity : (0:ℝ) ≤ b/4)
  refine ⟨V,he,hd,FoldExit.Incoming.velocity_arc (h.red.2.1.2.1.mono hs)
    (h.slow_continuous.mono hs) (fun y hy => (hV y hy).2.1)
    (fun y hy => (hV y hy).2.2.2.trans (le_max_left _ _)) hd
    (u.amplitude h q hc A hb).2 ?_⟩
  intro y hy
  obtain ⟨R,hr,hd⟩ := u.source_rate h q hc A hb hT hy
  exact ⟨R,hr.trans (le_max_right _ _),hd⟩

end FoldExit.Incoming
