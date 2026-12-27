module

public import Solution.SmoothGraph.HistoryResidual

@[expose] public section

/-! # Superalgebraic comparison of graph values at the same extended input -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.SmoothGraph
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails MeasureTheory
variable {p : Model} {k i j n N l : ℕ} {d s t T C L A K M R e a η : ℝ}
    {w y v : X} {gp : GraphParams p}
open scoped BoundedContinuousFunction

def opBound (p : Model) (gp : GraphParams p) := max gp.η₀⁻¹ (μ p 1 - gp.ηmax)⁻¹

lemma op_pos (gp : GraphParams p) : 0 < opBound p gp :=
  lt_max_of_lt_left (inv_pos.mpr gp.hη₀_pos)

lemma residual_comparison (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ) (a : ℝ)
    (hv : ‖v‖ < gp.R_g) (hc : 0 ≤ C)
    (h : ∀ t ≤ 0, ‖high n (cutoffNonlin p gp.R_g 0 (past p hL gp 0 a v t,v))‖ ≤ C) :
    ‖graphFluct p hL gp n a v - graphFluct p hL gp 0 a v‖ ≤
      2 * ((μ p 1)⁻¹ * ‖high n v‖ + opBound p gp * C) := by
  have hη := hηmax_mem gp
  have hη0 := gp.hη₀_pos.trans_le hη.1
  have hη1 : gp.ηmax < μ p 1 := by linarith [gp.hηmax_eq, mu_pos hL one_pos]
  let K := lpOp p hL gp.ηmax hη0 hη1
  let L := fun n => lpInit p hL gp.ηmax hη0 n (a,v)
  let W := fun n => histFix p hL gp n (a,v) gp.ηmax
  let f := fun n (w : Hist (ℝ × X)) =>
    compHistP gp.ηmax gp.ηmax (histNonlin p gp n) (w,(a,v))
  have hw : ∀ i, W i = L i + K (f i (W i)) := fun i => histFix_eq hL gp i (q := (a,v)) hv hη
  have he : W n - W 0 = L n - L 0 + K (f n (W n) - f 0 (W 0)) := by
    rw [map_sub]
    conv_lhs => rw [hw n,hw 0]
    abel
  have hf : ‖f n (W n) - f 0 (W 0)‖ ≤ (2 * gp.C₁ * gp.R_g)*‖W n-W 0‖ + C :=
    (norm_sub_le_norm_sub_add_norm_sub _ (f n (W 0)) _).trans
      (add_le_add (source_lipschitz gp n hη0.le _ _ (q := (a,v)) hv)
        (forcing_residual hL gp n a hv hc h))
  have hb := (norm_add_le (L n - L 0) (K (f n (W n) - f 0 (W 0)))).trans
    (add_le_add (initial_residual hL hη0 n a v) ((K.le_opNorm _).trans
      (mul_le_mul (lp_norm_K_le hL gp hη) hf (norm_nonneg _) (op_pos gp).le)))
  rw [← he] at hb
  have hh : ‖graphFluct p hL gp n a v - graphFluct p hL gp 0 a v‖ ≤ ‖W n - W 0‖ :=
    (norm_snd_le ((W n - W 0) zeroIic)).trans
      (BoundedContinuousFunction.norm_coe_le_norm (W n - W 0) zeroIic)
  apply hh.trans
  unfold opBound
  linarith only [hb,mul_le_mul_of_nonneg_right gp.hK_small (norm_nonneg (W n-W 0))]

lemma graph_comparison (hL : 0 < p.L) (gp : GraphParams p) (l : ℕ) (A : ℝ) (ha : 0 ≤ A) :
    ∃ K ≥ (0:ℝ), ∀ n a (v : X), ‖v‖ ≤ gp.R_g / 2 → Sob p (2*l) v A →
      ‖graphFluct p hL gp n a v - graphFluct p hL gp 0 a v‖ ≤ K / q p n ^ l := by
  obtain ⟨M,hm,h⟩ := past_tails hL gp l A ha
  have hp := mu_pos hL one_pos
  have ho := op_pos gp
  refine ⟨2*((μ p 1)⁻¹*A + opBound p gp*M),by positivity,?_⟩
  intro n a v hv hy
  have hq := q_pos p n
  have ht : ‖high n v‖ ≤ A / q p n ^ l :=
    (gain_tail (k := 0) (l := l) (by simpa using hy) n).norm
  refine (residual_comparison hL gp n a (by linarith [gp.hR_pos])
    (by positivity) (h n a v hv hy)).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ht (by positivity)) le_rfl) (by norm_num)).trans_eq (by ring)

end FoldExit.SmoothGraph
