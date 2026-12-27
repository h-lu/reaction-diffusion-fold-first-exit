module

public import Solution.Sensitivity.CommonTrajectory

@[expose] public section

/-! # Variation of the stopping time and terminal slow field -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Sensitivity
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
variable {W : Domain ip B m}

lemma common_eq (m : Family) (u v : X) : common m u v = common m v u := min_comm _ _

lemma common_bound (hu : Member W u) (hv : Member W v) (ht : t ∈ Icc 0 (common m u v)) :
    ‖(orbit m u).path t-(orbit m v).path t‖ ≤ growth (stabilityCost ip)*‖u-v‖ := by
  have hc := (hu.equation.2.1.mono (Icc_subset_Icc_right (min_le_left _ _))).sub
    (hv.equation.2.1.mono (Icc_subset_Icc_right (min_le_right _ _)))
  exact sob_zero.mp (extend_left (p:=p) (common_time hu hv).1 (common_time hu hv).1 hc
    (fun _ ht _ => sob_zero.mpr ((common_control hu hv).stable ht)) ht ht.1)

def timeCost (ip : IncomingParams p) :=
  8*(1+2*ip.rp.fc.fb.C_z)*growth (stabilityCost ip)

lemma timeCost_pos (ip : IncomingParams p) : 0 < timeCost ip := by
  have := ip.rp.fc.fb.hC_z_pos
  have := growth_pos (stabilityCost ip)
  unfold timeCost
  positivity

lemma time_ordered (hu : Member W u) (hv : Member W v) (he : (orbit m u).T ≤ (orbit m v).T) :
    (orbit m v).T-(orbit m u).T ≤ timeCost ip*‖u-v‖ := by
  have hz := ip.rp.fc.fb.hC_z_pos
  rcases he.eq_or_lt with ht|ht
  · rw [ht,sub_self]
    exact mul_nonneg (timeCost_pos ip).le (norm_nonneg _)
  have hx : (orbit m u).T ∈ Icc 0 (orbit m u).T := right_mem_Icc.mpr hu.time.1.le
  have hy : (orbit m u).T ∈ Ico 0 (orbit m v).T := ⟨hx.1,ht⟩
  have hd := common_bound hu hv (t:=(orbit m u).T) ⟨hx.1,le_min le_rfl ht.le⟩
  have hf := height_lip ip.rp.fc 0 (hu.red.2.2.1 _ hx).1.2.2
    (hv.red.2.2.1 _ (Ico_subset_Icc_self hy)).1.2.2
  have hg := hf.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have hh : (graph ip).height ((orbit m u).path (orbit m u).T) = 0 := hu.red.2.2.2.2.2.1
  unfold graph at hh
  rw [hh,zero_sub,abs_neg] at hg
  have hc := hv.height hy
  unfold graph at hc
  unfold timeCost
  linarith only [hc,(le_abs_self _).trans hg]

lemma time_bound (hu : Member W u) (hv : Member W v) :
    |(orbit m u).T-(orbit m v).T| ≤ timeCost ip*‖u-v‖ := by
  rcases le_total (orbit m u).T (orbit m v).T with ht|ht
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht)]
    exact time_ordered hu hv ht
  rw [abs_of_nonneg (sub_nonneg.mpr ht),norm_sub_rev]
  exact time_ordered hv hu ht

def terminalCost (ip : IncomingParams p) (M : ℝ) :=
  M*timeCost ip+growth (stabilityCost ip)

lemma terminalCost_pos (W : Domain ip B m) : 0 < terminalCost ip W.M :=
  add_pos (mul_pos W.path.pos (timeCost_pos ip)) (growth_pos _)

lemma terminal_ordered (hu : Member W u) (hv : Member W v) (he : (orbit m u).T ≤ (orbit m v).T) :
    ‖(orbit m u).v-(orbit m v).v‖ ≤ terminalCost ip W.M*‖u-v‖ := by
  have hd := common_bound hu hv (t:=(orbit m u).T) ⟨hu.time.1.le,le_min le_rfl he⟩
  have ht : (orbit m u).T ∈ Icc (B.b/4) (orbit m v).T :=
    ⟨by linarith only [W.level.1,hu.window.lo],he⟩
  have hg := ((W.path.near hv.window).2 _ ht).1.trans
    (mul_le_mul_of_nonneg_left (time_ordered hu hv he) W.path.pos.le)
  rw [terminalCost,add_comm,add_mul,mul_assoc W.M]
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((orbit m v).path (orbit m u).T) _).trans
    (add_le_add hd hg)

lemma terminal_bound (hu : Member W u) (hv : Member W v) :
    ‖(orbit m u).v-(orbit m v).v‖ ≤ terminalCost ip W.M*‖u-v‖ := by
  rcases le_total (orbit m u).T (orbit m v).T with ht|ht
  · exact terminal_ordered hu hv ht
  rw [norm_sub_rev,norm_sub_rev u]
  exact terminal_ordered hv hu ht

end FoldExit.Sensitivity
