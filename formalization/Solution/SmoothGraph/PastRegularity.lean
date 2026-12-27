module

public import Solution.SmoothGraph.PastBoost

public section

/-! # Spatial regularity without a time weight along the cutoff histories -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.SmoothGraph
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails MeasureTheory
variable {p : Model} {k i j n N l : ℕ} {d s t T C L A K M R e a η : ℝ}
    {w y v : X} {gp : GraphParams p}
open scoped BoundedContinuousFunction

lemma past_regular (hL : 0 < p.L) (gp : GraphParams p) (k : ℕ) (A : ℝ) (ha : 0 ≤ A) :
    ∃ K ≥ (1:ℝ), ∀ n a (v : X), ‖v‖ ≤ gp.R_g / 2 → Sob p k v A →
      ∀ t ≤ 0, Sob p k (cutoffNonlin p gp.R_g n (past p hL gp n a v t,v)) K := by
  have hr := gp.hR_pos
  induction k with
  | zero =>
    obtain ⟨K,hk,h⟩ := cutoff_spatial hL gp 0 (A+2*gp.R_g) (by positivity)
    refine ⟨K,hk,fun n a v hv hy t _ => h hv (hy.mono (by linarith only [hr])) ?_ n⟩
    intro hw
    exact sob_zero.mpr (by linarith only [ha,hw])
  | succ k ih =>
    obtain ⟨M,hm,h⟩ := ih
    have he := Real.sqrt_nonneg ((∑' i, (q p i)⁻¹)*modeSize p gp A M ^2)
    obtain ⟨K,hk,h'⟩ := cutoff_spatial hL gp (k+1) (A + extra p (modeSize p gp A M))
      (add_nonneg ha he)
    refine ⟨K,hk,fun n a v hv hy t ht => h' hv (hy.mono (le_add_of_nonneg_right he)) ?_ n⟩
    intro hw
    have hv' := hy.drop (Nat.le_succ _)
    exact (past_boost hL gp n a (by linarith only [hv,hr]) hv' (h n a v hv hv') ht hw).mono
      (le_add_of_nonneg_left ha)

lemma past_tails (hL : 0 < p.L) (gp : GraphParams p) (l : ℕ) (A : ℝ) (ha : 0 ≤ A) :
    ∃ K ≥ (1:ℝ), ∀ n a (v : X), ‖v‖ ≤ gp.R_g / 2 → Sob p (2*l) v A →
      ∀ t ≤ 0, ‖high n (cutoffNonlin p gp.R_g 0 (past p hL gp 0 a v t,v))‖ ≤ K / q p n ^ l := by
  obtain ⟨K,hk,h⟩ := past_regular hL gp (2*l) A ha
  refine ⟨K,hk,fun n a v hv hy t ht => ?_⟩
  exact (gain_tail (k := 0) (l := l) (by simpa using h 0 a v hv hy t ht) n).norm

end FoldExit.SmoothGraph
