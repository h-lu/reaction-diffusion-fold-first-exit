module

public import Solution.CoeffError.MovingDirection

@[expose] public section

/-! # A common index for the contact comparisons, including compact subfamilies -/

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
  {A C M K b R E θ t : ℝ} {x : Input} {w y v u : X}

structure Sample (h : Setup ip B m E b θ I) (l : ℕ) where
  n : ℕ
  x : Input
  U : Set Input
  C : ℝ
  large : Leakage.Large p n
  nn : 0 ≤ C
  tail : tailEstimate p B m E U (p.h-1) 2 n C
  member : x ∈ U ∩ ball p B
  near : LocalFlow.tiny p B.b b x

variable {h : Setup ip B m E b θ I}

abbrev Sample.z (i : Sample h l) := contact p i.n m i.x
abbrev Sample.z' (i : Sample h l) := contact p 0 m i.x
abbrev Sample.scale (i : Sample h l) := amplitude p i.n l 0 I i.C

lemma sample_floor (h : Setup ip B m E b θ I) (l : ℕ) :
    floor p Sample.n (Sample.scale (h := h) (l := l)) l :=
  fun i => amplitude_floor p i.n l I i.nn

lemma sample_data (h : Setup ip B m E b θ I) (l : ℕ) :
    ∃ K > (0:ℝ), ∀ i : Sample h l, DataGap ip i.n 0 i.z i.z' (K*i.scale) := by
  obtain ⟨K,hK,hb⟩ := h.data 0 l
  exact ⟨K,hK,fun i => hb i.large i.nn i.tail i.x i.member i.near⟩

lemma sample_times (h : Setup ip B m E b θ I) (l : ℕ) :
    paired Sample.scale (fun i : Sample h l => i.z.T) (fun i => i.z'.T) := by
  obtain ⟨K,hK,hb⟩ := sample_data h l
  refine pair_of one_pos ?_ hK ?_
  · intro i
    have ht (n : ℕ) : ‖(contact p n m i.x).T‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (input_red h.H n i.member.2).red.1.le]
      exact (h.H.entry n i.x i.member.2 _ ⟨half_pos h.H.hE,half_lt_self h.H.hE⟩).time
    exact ⟨ht i.n,ht 0⟩
  intro i
  rw [Real.norm_eq_abs]
  exact (hb i).time

lemma sample_fields (h : Setup ip B m E b θ I) (l : ℕ) :
    paired Sample.scale (fun i : Sample h l => i.z.v) (fun i => i.z'.v) := by
  obtain ⟨K,hK,hb⟩ := sample_data h l
  refine pair_of ip.hR_inc_pos ?_ hK ?_
  · intro i
    exact ⟨(contact_equilibrium (input_red h.H i.n i.member.2)).slow.le,
      (contact_equilibrium (input_red h.H 0 i.member.2)).slow.le⟩
  exact fun i => (norm_sub_rev _ _).trans_le (hb i).slow.norm

lemma Sample.left (i : Sample h l) : Tangents ip i.n i.z := tangents h i.n i.member.2
lemma Sample.right (i : Sample h l) : Tangents ip 0 i.z' := tangents h 0 i.member.2

lemma sample_inputs (h : Setup ip B m E b θ I) (l : ℕ) :
    Inputs ip.rp.fc.fb.gp Sample.scale (fun i : Sample h l => meanAt ip i.n i.z)
      (fun i => meanAt ip 0 i.z') (fun i => i.z.v) (fun i => i.z'.v) := by
  obtain ⟨K,hK,hb⟩ := sample_data h l
  refine ⟨paired.pair ?_ (sample_fields h l),fun i => ?_,
    fun i => ?_,regular_of ?_⟩
  · refine pair_of ip.rp.fc.hA_pos ?_ hK ?_
    · intro i
      rw [Real.norm_eq_abs,Real.norm_eq_abs]
      exact ⟨(contact_equilibrium (input_red h.H i.n i.member.2)).coord.le,
        (contact_equilibrium (input_red h.H 0 i.member.2)).coord.le⟩
    intro i
    rw [Real.norm_eq_abs]
    exact (hb i).mean
  · have ht := quarter_bound i.left.domain
    exact ht
  · have ht := quarter_bound i.right.domain
    exact ht
  intro j
  obtain ⟨A,hA,ha⟩ := h.shapes j
  exact ⟨A,hA,fun i => (ha 0 i.x i.member.2).slow⟩

end FoldExit.CoeffError
