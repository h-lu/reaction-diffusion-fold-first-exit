module

public import Solution.CoeffError.ContactSamples

public section

/-! # Paired critical directions, velocities and slopes -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.CoeffError
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.Recovery
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
variable {h : Setup ip B m E b θ I}

lemma sample_velocities (h : Setup ip B m E b θ I) (l : ℕ) :
    paired Sample.scale (fun i : Sample h l => i.z.V) (fun i => i.z'.V) ∧
    regularFamily p (fun i : Sample h l => i.z'.V) := by
  obtain ⟨K,hK,hb⟩ := sample_data h l
  obtain ⟨A,hA,ha⟩ := h.velocities 0
  refine ⟨pair_of hA (fun i => ⟨(ha i.n i.x i.member.2).norm,(ha 0 i.x i.member.2).norm⟩)
    hK (fun i => (norm_sub_rev _ _).trans_le (hb i).velocity.norm),regular_of ?_⟩
  intro j
  obtain ⟨A,hA,ha⟩ := h.velocities j
  exact ⟨A,hA,fun i => ha 0 i.x i.member.2⟩

lemma sample_null (h : Setup ip B m E b θ I) (l : ℕ) :
    paired Sample.scale (fun i : Sample h l => nullAt ip i.n i.z)
      (fun i => nullAt ip 0 i.z') := by
  have hb := surface_control ip.rp.fc.fb.hL ip.rp.fc.fb.gp
  have hp := surface_comparison ip.rp.fc.fb.hL ip.rp.fc.fb.gp
  have hh := (sample_inputs h l).value (sample_floor h l) (by decide : 0 < 3)
    hb.vary_step (variation_bound hb) (hp.vary_step hb (by decide))
  exact hh.congr (fun i => (null_direction i.left.domain).symm)
    (fun i => (null_direction i.right.domain).symm)

lemma sample_slope (h : Setup ip B m E b θ I) (H : OperatorWindow ip) (l : ℕ) :
    paired Sample.scale (fun i : Sample h l => slopeAt ip i.n i.z) (fun i => slopeAt ip 0 i.z') ∧
    regularFamily p (fun i : Sample h l => slopeAt ip 0 i.z') := by
  obtain ⟨A,hA,ha⟩ := smooth_slope h 0
  obtain ⟨K,hK,hb⟩ := sample_data h l
  obtain ⟨L,hL,hf⟩ := sample_null h l
  obtain ⟨D,hD,hd⟩ := slope_gap H h l
  have hg := H.hG
  refine ⟨pair_of hA (fun i => ⟨(ha i.n i.x i.member.2).2.norm,(ha 0 i.x i.member.2).2.norm⟩)
    (D := H.Gbound*L+H.Gbound*K*(5/4)+D) (by positivity) ?_,regular_of ?_⟩
  · intro i
    refine (hd i.n i.x i.member.2 (hb i) (hf i).2.2).trans ?_
    exact (add_le_add le_rfl ((sample_floor h l).cost hD.le i)).trans_eq (by ring)
  intro j
  obtain ⟨A,hA,ha⟩ := smooth_slope h j
  exact ⟨A,hA,fun i => (ha 0 i.x i.member.2).2⟩

end FoldExit.CoeffError
