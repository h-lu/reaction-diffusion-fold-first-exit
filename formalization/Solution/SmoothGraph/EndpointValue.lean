module

public import Solution.ReducedError.DataEstimate

@[expose] public section

/-! # A sharp uniform point evaluation bound for the graph cutoff -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.SmoothGraph
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails MeasureTheory
variable {p : Model} {k i j n N l : ℕ} {d s t T C L A K M R e a η : ℝ}
    {w y v : X} {gp : GraphParams p}
open scoped BoundedContinuousFunction

def endEval (p : Model) (hL : 0 < p.L) : X →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (⟨-(p.L/2),left_mem_Icc.mpr (by linarith)⟩ : domK p)).comp
    (valueCLM p hL)

lemma end_pos (hL : 0 < p.L) : 0 < ‖endEval p hL‖ := by
  have h := (endEval p hL).le_opNorm (flat 1)
  change ‖value p (flat 1) (-(p.L/2))‖ ≤ _ at h
  rw [Spectral.value_flat, norm_one, Spectral.norm_flat, abs_one, mul_one] at h
  exact one_pos.trans_le h

lemma end_bound (hL : 0 < p.L) (w : X) (x : ℝ) :
    |value p w x| ≤ ‖endEval p hL‖ * ‖w‖ := by
  let m : ℕ → ℝ := fun i => Real.cos (i * Real.pi * (x+p.L/2) / p.L)
  have hm : ∀ i, |m i| ≤ 1 := fun i => Real.abs_cos_le_one _
  let D := diagCLM m 1 zero_le_one hm
  have hD : ‖D w‖ ≤ ‖w‖ := by
    simpa using (D.le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (norm_diagCLM_le m 1 zero_le_one hm) (norm_nonneg w))
  have he : value p w x = endEval p hL (D w) := by
    change _ = value p (D w) (-(p.L/2))
    unfold value
    apply tsum_congr
    intro i
    simp only [coef,D,diagCLM_apply,mode,m,neg_add_cancel,mul_zero,zero_div,Real.cos_zero]
    split
    · subst i
      simp
    · ring
  rw [he,← Real.norm_eq_abs]
  exact ((endEval p hL).le_opNorm _).trans (mul_le_mul_of_nonneg_left hD (norm_nonneg _))

lemma realized (hL : 0 < p.L) (hc : 0 < C) (ha : |a| < ‖endEval p hL‖ * C) :
    ∃ w : X, ‖w‖ < C ∧ value p w (-(p.L/2)) = a := by
  obtain ⟨w,hw,he⟩ := (endEval p hL).exists_lt_apply_of_lt_opNorm ((div_lt_iff₀ hc).mpr ha)
  change |a| / C < ‖value p w (-(p.L/2))‖ at he
  rw [Real.norm_eq_abs] at he
  have hp := (div_nonneg (abs_nonneg a) hc.le).trans_lt he
  refine ⟨(a/value p w (-(p.L/2))) • w, ?_, ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_div]
    exact (mul_le_of_le_one_right (by positivity) hw.le).trans_lt
      ((div_lt_iff₀ hp).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hc).mp he))
  · rw [value_smul,div_mul_cancel₀ _ (abs_pos.mp hp)]

def stretch (p : Model) : Reaction := fun x => p.f (x.1,x.2.1 / 4,0)

lemma stretch_regular (hL : 0 < p.L) (gp : GraphParams p) :
    regularOn (stretch p) (‖endEval p hL‖ * (2 * gp.R_g)) := by
  intro z hz
  rw [domain,Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs] at hz
  obtain ⟨ha,hb⟩ := max_le_iff.mp hz
  have hr := gp.hR_pos
  have hp := mul_pos (end_pos hL) hr
  obtain ⟨w,hw,hw'⟩ := realized hL (show 0 < 3 * gp.R_g by positivity)
    (ha.trans_lt (by linarith only [hp]))
  obtain ⟨y,hy,hy'⟩ := realized (a := z.2.1 / 4) hL hr (by
    rw [abs_div,abs_of_pos (show (0:ℝ) < 4 by norm_num)]
    linarith only [(max_le_iff.mp hb).1,hp])
  have hs := ((gp.hsafe w y hw hy).1 _ (left_mem_Icc.mpr (by linarith))).1
  rw [hw',hy'] at hs
  exact (contDiffAt_f_reaction hs).comp z
    (f := fun x : ℝ × ℝ × ℝ => (x.1,x.2.1/4,(0:ℝ))) (by fun_prop)

end FoldExit.SmoothGraph
