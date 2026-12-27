module

public import Solution.Entry.Vanishing
public import Solution.Entry.LocalAffine

@[expose] public section

/-! # The affine exception and the least successful test -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Entry
open FoldExit.Spectral FoldExit.Geometry

variable {p : Model} {B : Box} {g f : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {i j n : ℕ}
    {a b c r δ t : ℝ}

def point (p : Model) (b : ℝ) := (center p b,b)

structure RegularPoint (p : Model) (b : ℝ) : Prop where
  smooth : ∀ᶠ y in 𝓝 (point p b), regular p (y.1,y.2,0)
  strict : 0 < du (du (fast p)) (point p b)

lemma regular_point (ha : admissible p) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), center p b ∈ Ioo (-(2*Real.sqrt b)) (-(Real.sqrt b/2)) →
      RegularPoint p b := by
  have hr : ∀ᶠ y : ℝ × ℝ in 𝓝 0, regular p (y.1,y.2,0) := by
    have ht : Tendsto (fun y : ℝ × ℝ => (y.1,y.2,(0:ℝ))) (𝓝 0) (𝓝 0) :=
      continuous_fst.continuousAt.tendsto.prodMk_nhds
        (continuous_snd.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds)
    exact ht.eventually (ha.2.2.choose_spec.2.mono fun _ h => h.1)
  have hf := du_smooth (du_smooth (fast_smooth hr.self_of_nhds))
  have hp := hf.continuousAt.eventually (lt_mem_nhds (show 0 < du (du (fast p)) 0 by
    rw [fast_uu ha]; norm_num))
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp ((eventually_eventually_nhds.mpr hr).and hp)
  have ht : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hs := ht.sqrt.const_mul 2
  rw [Real.sqrt_zero,mul_zero] at hs
  filter_upwards [Ioo_mem_nhdsGT hδ,hs.eventually (gt_mem_nhds hδ)] with b hb hs' hc
  have hmem : point p b ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
    change max ‖center p b‖ ‖b‖ < δ
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hb.1]
    exact max_lt (abs_lt.mpr ⟨(neg_lt_neg hs').trans hc.1,hc.2.trans
      (by have := Real.sqrt_nonneg b; linarith)⟩) hb.2
  exact ⟨(h hmem).1,(h hmem).2⟩

lemma RegularPoint.fast_active (h : RegularPoint p B.b) : active p B (testD 2 (fast p)) := by
  intro he
  exact h.strict.ne' (show du (du (fast p)) (point p B.b) = 0 from he.self_of_nhds)

lemma none_iff : index p B = none ↔
    ¬ detects p B 0 ∧ ¬ detects p B 1 ∧ ¬ detects p B 2 := by
  unfold index
  split_ifs <;> simp_all

theorem RegularPoint.affine (h : RegularPoint p B.b) :
    index p B = none ↔ affineEntry p B := by
  refine ⟨fun hi => ?_,affine_none⟩
  obtain ⟨h₀,_,h₂⟩ := none_iff.mp hi
  have hu : ¬ active p B (du (slow p)) := fun h' => h₂ (.inr ⟨h.fast_active,h'⟩)
  have hv : ¬ active p B (dv (dv (slow p))) := fun h' => h₀ (.inl h')
  exact affine_germ (h.smooth.mono fun _ hy => slow_smooth hy) (not_not.mp hu) (not_not.mp hv)

lemma index_lt_three (h : index p B = some i) : i < 3 := by
  unfold index at h
  split_ifs at h <;> simp_all <;> omega

end FoldExit.Entry
