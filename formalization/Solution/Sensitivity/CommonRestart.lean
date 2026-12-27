module

public import Solution.Sensitivity.FixedTangent

@[expose] public section

/-! # Restarting at a fixed positive distance from either contact -/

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

def jump (m : Family) (u w : X) (t : ℝ) := (orbit m u).path t-(orbit m w).path t

def shiftJump (p : Model) (m : Family) (u w : X) :=
  heat p ((orbit m u).T-common m u w) (jump m u w (common m u w))

lemma Controlled.closed_restart (h : Controlled p T K u f U)
    (hc : ContinuousOn U (Icc 0 T)) (hs : s ∈ Ico 0 T) :
    ‖U T-heat p (T-s) (U s)‖ ≤ 2*Real.sqrt (T-s)*K*growth K*‖u‖ := by
  have hv : Tendsto U (𝓝[<] T) (𝓝 (U T)) :=
    (hc T (right_mem_Icc.mpr h.time.1.le)).tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsLT h.time.1))
  have ht : Tendsto (fun x => x-s) (𝓝[<] T) (𝓝 (T-s)) :=
    (show Tendsto id (𝓝[<] T) (𝓝 T) from nhdsWithin_le_nhds).sub_const s
  have hh := (continuousOn_heat p (U s)).continuousAt (Ici_mem_nhds (sub_pos.mpr hs.2))
  refine le_of_tendsto (hv.sub (hh.tendsto.comp ht)).norm ?_
  filter_upwards [Ioo_mem_nhdsLT hs.2] with x hx
  exact h.restart ⟨hs.1.trans hx.1.le,hx.2⟩ ⟨hs.1,hx.1.le⟩

lemma shifted_restart (hu : Member W u) (hw : Member W w) (hs : s ∈ Ico 0 (common m u w)) :
    ‖shiftJump p m u w-heat p ((orbit m u).T-s) (jump m u w s)‖ ≤
      2*Real.sqrt ((orbit m w).T-s)*stabilityCost ip*growth (stabilityCost ip)*‖u-w‖ := by
  have hc := (hu.equation.2.1.mono (Icc_subset_Icc_right (min_le_left _ _))).sub
    (hw.equation.2.1.mono (Icc_subset_Icc_right (min_le_right _ _)))
  have hn : common m u w ≤ (orbit m u).T := min_le_left _ _
  have hk : common m u w ≤ (orbit m w).T := min_le_right _ _
  unfold shiftJump
  rw [show (orbit m u).T-s = ((orbit m u).T-common m u w)+(common m u w-s) by ring,
    heat_add p (sub_nonneg.mpr hn) (sub_nonneg.mpr hs.2.le)]
  refine ((heat_difference p (sub_nonneg.mpr hn) _ _).trans
    ((common_control hu hw).closed_restart hc hs)).trans ?_
  have := stability_pos ip
  have := growth_pos (stabilityCost ip)
  gcongr

lemma heat_change_abs (p : Model) (hs : 0 ≤ s) (ht : 0 < t) (v : X) :
    ‖heat p s v-heat p t v‖ ≤ |s-t|/t*‖v‖ := by
  rcases le_total s t with he|he
  · rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr he)]
    exact heat_change p hs he ht v
  rw [abs_of_nonneg (sub_nonneg.mpr he)]
  exact (heat_change p ht.le he (ht.trans_le he) v).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (sub_nonneg.mpr he) ht he) (norm_nonneg _))

end FoldExit.Sensitivity
