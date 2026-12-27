module

public import Solution.Accuracy.SameRank

public section

/-! # Continuity of first-hit times and of their differences on the closed entrance ball -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Accuracy
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate MeasureTheory
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t s T C c K E : ℝ} {n k : ℕ} {x y : Input} {m : Family} {z z' : Contact}
    {r r' : Run} {v w : X} {u u' f g : ℝ → X} {d : ℝ → ℝ}

lemma time_continuous (hh : 1 ≤ p.h) (h : IncomingBox ip B m E D S J q₀)
    (he : e ∈ Ioo 0 E) (hs : riseWindow p B m e)
    (hw : ∀ n, ∀ x ∈ ball p B, avg ((m.run n e x).u (m.run n e x).t) = B.ρ)
    (n : ℕ) : ContinuousOn (fun x => (m.run n e x).t) (ball p B) := by
  intro x hx
  have hp := rise_pos h.hρ
  have ht : Tendsto (fun y => amplification ip B.b e * ‖y-x‖) (𝓝[ball p B] x) (𝓝 0) := by
    simpa using (((continuous_id.sub (continuous_const (y:=x))).norm.const_mul (amplification ip B.b e)
      ).continuousWithinAt (s:=ball p B) (x:=x)).tendsto
  rw [ContinuousWithinAt,Metric.tendsto_nhds]
  intro ε hε
  have h₀ := mul_pos hp (lt_min one_pos hε)
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds h₀)] with y hy hb
  have h₁ := common_time hh (h.entry n y hy e he) (h.entry n x hx e he)
    (hs n y hy) (hs n x hx) (hw n y hy) (hw n x hx)
  have h₂ := lt_of_mul_lt_mul_left (h₁.trans_lt hb) hp.le
  rw [Real.dist_eq]
  exact lt_of_not_ge fun hge => h₂.not_ge (min_le_min le_rfl hge)

lemma time_error_continuous (hh : 1 ≤ p.h) (h : IncomingBox ip B m E D S J q₀)
    (he : e ∈ Ioo 0 E) (hs : riseWindow p B m e)
    (hw : ∀ n, ∀ x ∈ ball p B, avg ((m.run n e x).u (m.run n e x).t) = B.ρ)
    (n : ℕ) : ContinuousOn (discrepancy p n m .time e) (ball p B) :=
  ((continuousOn_const.mul (time_continuous hh h he hs hw n)).sub
    (continuousOn_const.mul (time_continuous hh h he hs hw 0))).abs

theorem passage_time_continuous (P : Inner.PassageBox ip B m E) (hh : 1 ≤ p.h)
    (H : Inner.SpatialWindow ip) (A : OperatorWindow ip) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), riseWindow p B m e ∧
      ∀ n, ContinuousOn (discrepancy p n m .time e) (ball p B) := by
  obtain ⟨E',he',hw⟩ := P.crosses hh H A
  filter_upwards [physical_rise P hh H A,Ioo_mem_nhdsGT he'.1] with e hs he
  exact ⟨hs,time_error_continuous hh P.layer.window ⟨he.1,he.2.trans_le he'.2⟩ hs
    (fun n _ hx => (hw n _ hx e he).1)⟩

end FoldExit.Accuracy
