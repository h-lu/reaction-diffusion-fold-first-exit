module

public import Solution.Inner.WindowSource

public section

/-! # Transfer the stopped equation and the integration interval to slow time -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}
variable {a b s Y : ℝ} {V : X} {A : OperatorWindow ip} {H : SpatialWindow ip}
open FoldExit.AiryPole FoldExit.AiryAsymp

lemma slow_mono (z : Contact) (he : 0 < e) : StrictMono (slowTime z e) := by
  intro s t h
  exact add_lt_add_right (mul_lt_mul_of_pos_left h (sq_pos_of_pos (eta_positive he))) _

lemma slow_Icc (z : Contact) (he : 0 < e) (h : θ ∈ Icc (slowTime z e s) (slowTime z e t)) :
    indexAt z e θ ∈ Icc s t := by
  refine ⟨(slow_mono z he).le_iff_le.mp ?_,(slow_mono z he).le_iff_le.mp ?_⟩
  · rw [slowTime_index z he]; exact h.1
  rw [slowTime_index z he]; exact h.2

lemma slow_Ioo (z : Contact) (he : 0 < e) (h : θ ∈ Ioo (slowTime z e s) (slowTime z e t)) :
    indexAt z e θ ∈ Ioo s t := by
  refine ⟨(slow_mono z he).lt_iff_lt.mp ?_,(slow_mono z he).lt_iff_lt.mp ?_⟩
  · rw [slowTime_index z he]; exact h.1
  rw [slowTime_index z he]; exact h.2

lemma Window.slow_interval (h : Window S J q₀ n e x z r H A a M)
    (hs : allowed z r e a s) (ht : allowed z r e a t) (hst : s ≤ t) :
    let l := slowTime z e s
    let u := slowTime z e t
    let y := fun θ => r.v (θ/e)
    mild p n 1 l (Icc l u) (y l) (actualG p n r e) y ∧
      ContinuousOn (actualG p n r e) (Icc l u) ∧ u-l ∈ Icc (0:ℝ) (2*a^60) := by
  intro l u y
  have he := h.he.1
  have hl : 0 ≤ l := by
    have hf := (le_div_iff₀ he).mp (show 0 ≤ l/e from (h.physical hs).1)
    simpa only [zero_mul] using hf
  have hl' := (slow_mono z he).monotone hst
  have hh := h.stopped.mild (t := u/e) ht.2
  have hg : ContinuousOn (fun s => G p n e (r.u s) (r.v s)) (Icc 0 (u/e)) := by
    obtain ⟨T,hT,hv,_⟩ := h.stopped.extend
    exact along_joint (f := jointSlow p n) (e := e) hh.1.2.1 hh.2.2.1 fun y hy =>
      (contDiffAt_G ip.rp.fc.fb.hL n (hv y ⟨hy.1,hy.2.trans (ht.2.trans hT.le)⟩)).continuousAt
  have hm := on_slow_clock (T := u) (u := r.v) (f := fun t => G p n e (r.u t) (r.v t)) he hh.2
  refine ⟨mild_restrict_right zero_le_one hl hl' hm,
    hg.comp (f := fun s => s/e) (by fun_prop)
      (fun θ hθ => ⟨div_nonneg (hl.trans hθ.1) he.le,div_le_div_of_nonneg_right hθ.2 he.le⟩),
    sub_nonneg.mpr hl',?_⟩
  have hf := h.powers.width z hs.1 ht.1
  rw [fastTime,fastTime,← sub_div,mul_div_cancel₀ _ he.ne'] at hf
  exact hf

end FoldExit.Inner
