module

public import Solution.Sensitivity.ShiftedTangent

public section

/-! # Terminal drift of a difference propagated with the heat semigroup -/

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

lemma transported_increment (hs : s ≤ t) (hm : mild p 0 1 s (Icc s t) w f U)
    (hc : ContinuousOn f (Icc s t)) (hl : lap p v ξ)
    (hd : ∀ x ∈ Ioo s t, ‖heat p (t-x) (ξ+f x)-η‖ ≤ ε) :
    ‖U t-v-heat p (t-s) (U s-v)-(t-s) • η‖ ≤ ε*(t-s) := by
  let F := fun x => transported p U v t x-x • η
  have ht : ContinuousOn (transported p U v t) (Icc s t) :=
    continuousOn_heat_apply_pair p (continuousOn_const.sub continuousOn_id)
      (fun _ hx => sub_nonneg.mpr hx.2) (hm.2.1.sub continuousOn_const)
  have hb : ‖F t-F s‖ ≤ ε*t-ε*s := by
    refine weighted_modes hs (fun j => (coordCLM j).continuous.comp_continuousOn
      (ht.sub (continuousOn_id.smul continuousOn_const))) (h:=fun x => ε*x)
      (continuousOn_const.mul continuousOn_id) ?_
    intro x hx
    have hη : HasDerivAt (fun r : ℝ => r • η) η x :=
      by simpa using (hasDerivAt_id' x).smul_const η
    exact ⟨heat p (t-x) (ξ+f x)-η,ε,fun j => (transport_deriv hm hc hl hx j).sub
      ((coordCLM j).hasFDerivAt.comp_hasDerivAt x hη),
      by simpa using (hasDerivAt_id' x).const_mul ε,hd x hx⟩
  simp only [F,transported,sub_self,heat_zero] at hb
  rw [mul_sub,sub_smul,show U t-v-heat p (t-s) (U s-v)-(t • η-s • η) =
    U t-v-t • η-(heat p (t-s) (U s-v)-s • η) by abel]
  exact hb

lemma Member.reaction_holder (hu : Member W u) (hw : Member W w) (hs : s ∈ Icc 0 (orbit m u).T) :
    ‖reaction ip ((orbit m u).path s)-reaction ip (orbit m w).v‖ ≤
      ip.rp.C_slow_H * Real.sqrt ‖(orbit m u).path s-(orbit m w).v‖ := by
  have ht := right_mem_Icc.mpr hw.time.1.le
  have hx := (hu.window.path _ hs).1.trans_le W.D.hinc
  have hy := (hw.window.path _ ht).1.trans_le W.D.hinc
  have ha := W.D.hinc.trans ip.hR_inc_le_A
  exact slow_holder_half ip.rp 0 (hu.red.2.2.1 _ hs) (hw.red.2.2.1 _ ht)
    (hx.trans_le ip.hR_inc_le_V) (hy.trans_le ip.hR_inc_le_V)
    (((norm_Q_le _).trans_lt hx).trans_le ip.hR_inc_le_Z)
    (((norm_Q_le _).trans_lt hy).trans_le ip.hR_inc_le_Z)
    (((hu.window.path _ hs).2.trans (half_lt_self W.D.hR)).trans_le ha)
    (((hw.window.path _ ht).2.trans (half_lt_self W.D.hR)).trans_le ha)

lemma Member.last_segment (hu : Member W u) (hw : Member W w)
    (hs : s ∈ Icc (orbit m w).T (orbit m u).T) :
    ‖(orbit m u).path s-(orbit m w).v‖ ≤ (W.M*timeCost ip+terminalCost ip W.M)*‖u-w‖ := by
  have ht : B.b/4 ≤ s := by linarith only [hs.1,hw.simple.1,W.level.1]
  have hd := (sub_le_sub_left hs.1 (orbit m u).T).trans
    ((le_abs_self _).trans (time_bound hu hw))
  rw [add_mul,mul_assoc]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (orbit m u).v _).trans
    (add_le_add (((W.path.near hu.window).2 s ⟨ht,hs.2⟩).1.trans
      (mul_le_mul_of_nonneg_left hd W.path.pos.le)) (terminal_bound hu hw))

end FoldExit.Sensitivity
