module

public import Solution.Sensitivity.BallResponse

@[expose] public section

/-! # The homogeneous reduced orbit up to and including contact -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Homogeneous
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation MeasureTheory
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family}
  {w w' v v' u u' y ξ η : X} {g : Chart} {z z' : Contact}
  {T S t s c b σ r δ d K L A C M E a ε : ℝ} {n j k : ℕ}
  {f f' U V Z : ℝ → X} {G : ℝ → X →L[ℝ] X} {D : LagBall ip}
  {ι : Type} {l : Filter ι}
open FoldExit.Sensitivity FoldExit.Correction
variable {W : Domain ip B m}

abbrev central (B : Box) (m : Family) := orbit m (flat B.b)

lemma flat_member (W : Domain ip B m) : Member W (flat B.b) :=
  ⟨avg_flat _,by rw [sub_self,norm_zero]; exact W.pos⟩

lemma flat_Q (a : ℝ) : Q (flat a) = 0 := by rw [Q,avg_flat,sub_self]

lemma central_zero (W : Domain ip B m) (ht : t ∈ Icc 0 (central B m).T) :
    Q ((central B m).path t) = 0 := by
  have hm := Memory.mean_free (flat_member W).equation
  rw [flat_Q] at hm
  have hl : 0 < ip.rp.L_S := by
    rw [ip.rp.hL_S_eq]
    have := ip.rp.hL_G_ge
    have := ip.rp.fc.fb.gp.hC_v_pos
    positivity
  refine mild_zero_of_linear_bound zero_le_one (flat_member W).time.1.le hl.le hm ?_ t ht
  intro s hs
  have hf := (flat_member W).window.field s (Ioo_subset_Icc_self hs)
  exact (norm_Q_slow_le ip.rp 0 (hf.small.trans_le ip.hR_inc_le_V)
    (((norm_Q_le _).trans_lt hf.small).trans_le ip.hR_inc_le_Z)
    (hf.mean.trans_le ip.hR_inc_le_A)).1

lemma central_path (W : Domain ip B m) (ht : t ∈ Icc 0 (central B m).T) :
    (central B m).path t = flat (B.b-t) := by
  have hh := central_zero W ht
  rw [Q,sub_eq_zero,reduced_avg (flat_member W).red ht,avg_flat] at hh
  exact hh

lemma central_time (W : Domain ip B m) : (central B m).T = B.b := by
  have hw := flat_member W
  have he : (graph ip).height ((central B m).path (central B m).T) = 0 :=
    hw.red.2.2.2.2.2.1
  rw [central_path W (right_mem_Icc.mpr hw.time.1.le),Chart.height,flat_Q,
    W.chart.2.2.2.1,W.chart.2.2.2.2.1,avg_flat,sub_zero,sub_eq_zero] at he
  exact he.symm

lemma central_field (W : Domain ip B m) : (central B m).v = 0 := by
  rw [Contact.v,central_path W (right_mem_Icc.mpr (flat_member W).time.1.le),
    central_time W,sub_self,flat_zero]

lemma central_lower (W : Domain ip B m) (ht : t ∈ Icc 0 (central B m).T) :
    (graph ip).lower ((central B m).path t) = flat ((graph ip).low ((central B m).path t)) := by
  have ho := (flat_member W).red.2.2.1 t ht
  exact (W.chart.2.2.2.2.2.2 _ ho.1 _ ho.2.1).1.2.2.1 (central_zero W ht)

end FoldExit.Homogeneous
