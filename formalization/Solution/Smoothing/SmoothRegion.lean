module

public import Solution.Smoothing.InteriorTime
public import Solution.Wave.PositiveInterval

@[expose] public section

/-! # Common domains for scalar curvature and arbitrary spatial orders -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Smoothing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner
variable {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
  {J : LagRates} {q₀ E : ℝ} {x : Input} {r : Run} {z : Contact} {m : Family}

structure Region (ip : IncomingParams p) (R : ℝ) : Prop where
  pos : 0 < R
  cover : embedding p * ip.R_inc ≤ R
  small : ip.R_inc ≤ R
  regular : ∀ z ∈ domain R, FoldExit.regular p z
  wave : ∃ M, Wave.WorkingWindow ip R M

lemma Region.fast (h : Region ip R) : regularOn p.f R :=
  fun x hx => contDiffAt_f_reaction (h.regular x hx).1

lemma Region.slow (h : Region ip R) : regularOn p.g R :=
  fun x hx => (h.regular x hx).2

lemma region_radius (ip : IncomingParams p) (h : Wave.ScalarWindow p R M) :
    ∃ s > (0:ℝ), ∃ hs : s ≤ ip.R_inc, ∀ h' : 0 < s, Region (ip.withRadius h' hs) (R/2) := by
  have hr := half_pos h.pos
  have hd := add_pos_of_pos_of_nonneg one_pos (embedding_nn p)
  let s := min (R/2/(1+embedding p)) ip.R_inc
  have hs : 0 < s := lt_min (div_pos hr hd) ip.hR_inc_pos
  have he : (1+embedding p)*s ≤ R/2 := (le_div_iff₀' hd).mp (min_le_left _ _)
  have hu : s ≤ R/2 := by linarith only [he,mul_nonneg (embedding_nn p) hs.le]
  have hv : embedding p * s ≤ R/2 := by linarith only [he,hs]
  have hsmall := half_lt_self h.pos
  refine ⟨s,hs,min_le_right _ _,fun h' => ⟨hr,hv,hu,?_,M,?_,?_⟩⟩
  · intro z hz
    rw [Regularity.domain,Metric.mem_closedBall,dist_zero_right] at hz
    exact h.diff _ (hz.trans_lt hsmall)
  · exact ⟨hr,h.one,fun z hz => h.diff z (hz.trans hsmall),fun z hz => h.fast z (hz.trans hsmall),
      fun z hz => h.slow z (hz.trans hsmall),fun z hz => h.bound z (hz.trans hsmall),
      fun z hz => h.positive z (hz.trans hsmall)⟩
  intro u hx
  change ‖u‖ < s at hx
  have hi := (mul_lt_mul_of_pos_left hx hd).trans_le he
  refine ⟨(Observation.mean_le _).trans_lt (hx.trans_le hu),fun y =>
    (value_abs_le ip.rp.fc.fb.hL _ _).trans_lt ?_⟩
  change embedding p*‖u‖ < R/2
  linarith only [hi,norm_nonneg u]

theorem regular_family (ha : admissible p) :
    ∃ ip : IncomingParams p, ∃ _ : OperatorWindow ip, ∃ _ : SpatialWindow ip,
      ∃ R, Region ip R ∧ small p fun B E => ∃ m, Nonempty (PassageBox ip B m E) := by
  obtain ⟨ip,⟨A⟩,⟨H⟩,l,hl,h⟩ := spatial_window ha
  obtain ⟨R,M,hc⟩ := Wave.scalar_window ha
  obtain ⟨s,hs,hs',hw⟩ := region_radius ip hc
  obtain ⟨H'⟩ := Wave.spatial_restrict H hs hs'
  refine ⟨ip.withRadius hs hs',A.restrict hs hs',H',R/2,hw hs,passage_box_at ha _ ⟨l,hl,?_⟩⟩
  intro b hb
  obtain ⟨K,u⟩ := h b hb
  exact ⟨K,uniform_restrict u hs hs'⟩

end FoldExit.Smoothing
