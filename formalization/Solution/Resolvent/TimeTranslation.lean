module

public import Solution.Resolvent.GrowthWindow

@[expose] public section

/-! # Translation of mild trajectories and variation sources to a common terminal time -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Resolvent
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}
open FoldExit.Remaining
variable {err : Moment h a → ℝ}
variable {Y Y' : Moment h a → ℕ → X} {g₁ g₂ : Moment h a → ℕ → ℝ}

lemma translated (hd : 0 ≤ a+d) (ht : a ≤ t) (hT : t+d < T)
    (hm : mild p n 1 0 (Ico 0 T) w V U) :
    mild p n 1 a (Icc a t) (U (a+d)) (fun y => V (y+d)) (fun y => U (y+d)) := by
  have h₁ : Icc 0 (t+d) ⊆ Ico 0 T := fun _ hx => ⟨hx.1,hx.2.trans_lt hT⟩
  have h₂ := mild_restrict_right zero_le_one hd (add_le_add_left ht d) (mild_mono hm h₁)
  have he : MapsTo (fun y => y+d) (Icc a t) (Icc (a+d) (t+d)) :=
    fun _ hy => ⟨add_le_add_left hy.1 _,add_le_add_left hy.2 _⟩
  refine ⟨rfl,h₂.2.1.comp (continuousOn_id.add continuousOn_const) he,?_⟩
  intro y hy
  obtain ⟨hp,hi,hu⟩ := h₂.2.2 _ (he hy)
  let k := fun x => heat p (1*(y+d-x)) (V x)
  have hk : IntervalIntegrable (fun x => k (x+d)) volume a y :=
    (IntervalIntegrable.comp_add_right_iff (f := k) (a := a) (b := y) (c := d) (by finiteness)).mpr hi
  have hf := intervalIntegral.integral_comp_add_right (a := a) (b := y) k d
  change U (y+d) = heat p (1*(y+d-(a+d))) (U (a+d)) + ∫ x in a+d..y+d, k x at hu
  rw [← hf] at hu
  simp only [k,add_sub_add_right_eq_sub] at hk hu
  exact ⟨hp,hk,hu⟩

lemma continuous_drive (r : Variation H n x Z P w) :
    ContinuousOn (drive ip m n x P) (Ico 0 (contact p n m x).T) := by
  have hc := h.H.charts n
  rw [h.H.graph] at hc
  have hr := input_red h.H n r.member
  have ha : ContinuousOn (driftAt ip m n x) (Ico 0 (contact p n m x).T) := by
    intro t ht
    have hv := (hr.field _ (Ico_subset_Icc_self ht)).lower
    have hd := slow_twice ip.rp.fc.fb.hL hc hv (hr.red.2.2.2.2.1 _ ht)
    exact (hd.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).continuousAt.comp_continuousWithinAt
      ((hr.red.2.1.2.1.mono Ico_subset_Icc_self) t ht)
  exact (ha.clm_apply r.data.equation.2.1).add (hr.source_continuous hc)

abbrev alignedPath (i : Trial h) (k : ℕ) (P : ℝ → X) (t : ℝ) := P (i.atRank k t)

abbrev alignedDrive (i : Trial h) (k : ℕ) (P : ℝ → X) (t : ℝ) :=
  drive ip m k i.x P (i.atRank k t)

variable {i : Trial h}

structure Segment (H : Patch h) (a : ℝ) (i : Trial h) (k : ℕ) (P : ℝ → X) : Prop where
  start : Slice H a
  active : i.active k
  early : i.atRank k a ≤ H.d
  path : ∃ Z w, Variation H k i.x Z P w

lemma Segment.range (r : Segment H a i k P) (ht : t ∈ Ico a i.finish) :
    i.atRank k t ∈ Ico 0 (i.z k).T :=
  Ioo_subset_Ico_self ((⟨i,r.start.pos,t,ht⟩ : Moment h a).offset r.active)

lemma Segment.solution (r : Segment H a i k P) (ht : t ∈ Ico a i.finish) :
    mild p k 1 a (Icc a t) (alignedPath i k P a) (alignedDrive i k P) (alignedPath i k P) := by
  obtain ⟨Z,w,hv⟩ := r.path
  exact translated (r.range (left_mem_Ico.mpr (i.admissible r.start))).1 ht.1
    (r.range ht).2 hv.data.equation

lemma Segment.forcing (r : Segment H a i k P) (ht : t ∈ Ico a i.finish) :
    ContinuousOn (alignedDrive i k P) (Icc a t) := by
  obtain ⟨Z,w,hv⟩ := r.path
  exact (continuous_drive hv).comp (continuousOn_id.add continuousOn_const)
    (fun _ hx => r.range ⟨hx.1,hx.2.trans_lt ht.2⟩)

end FoldExit.Resolvent
