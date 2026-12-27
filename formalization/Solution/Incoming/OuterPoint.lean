module

public import Solution.Incoming.OuterRange

@[expose] public section

/-! # The segment and tracking estimates along the actual outer path -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box}
    {S : StripData ip D B.b} {J : LagRates} {q₀ e s t k N : ℝ}
    {n : ℕ} {x : Input} {z : Contact} {r : Run} {A : OperatorWindow ip}
    {a θ : ℝ}

structure OuterPoint (ip : IncomingParams p) (n : ℕ) (r : Run) (z : Contact)
    (e a θ N : ℝ) : Prop where
  time : θ ∈ Ioo 0 z.T
  stop : θ/e ≤ r.t
  domain : ∀ y ∈ Icc (0:ℝ) 1, RootRegion ip n (4/a) (along (z.path θ) (r.v (θ/e)) y)
  fast : max e ‖r.u (θ/e)-(buildChart ip.rp.fc n).lower (r.v (θ/e))‖ ≤ N
  slow : ‖r.v (θ/e)-z.path θ‖ ≤ N

lemma OuterPoint.current (y : OuterPoint ip n r z e a θ N) :
    RootRegion ip n (4/a) (r.v (θ/e)) := by
  simpa only [along_one] using y.domain 1 (right_mem_Icc.mpr zero_le_one)

lemma Entry.outer_point (h : Entry S J q₀ n e x z r)
    (q : OuterRange S J B.ρ A e a) (hθ : θ ∈ Icc (a^3/2) (z.T-a^2)) :
    OuterPoint ip n r z e a θ (commonSize S J B.ρ*a^10) := by
  have hs := q.toOuterScale
  have ha := hs.pos
  have hd : a^2 ≤ z.T-θ := by linarith only [hθ.2]
  have hd0 := (sq_pos_of_pos ha).trans_le hd
  have hpos : 0 < θ := (by positivity : 0 < a^3/2).trans_le hθ.1
  have ht : θ ∈ Ioo 0 z.T := ⟨hpos,sub_pos.mp hd0⟩
  have hd' := (sub_le_self z.T hpos.le).trans h.time
  have ht' : θ ∈ Icc 0 (z.T - trackingCut S J B.ρ * η e^2) :=
    ⟨hpos.le,by linarith only [hs.away hd q.overlap]⟩
  let C := lagConstants ip D J S.hI.le S.hY.le
  obtain ⟨hstop,_,_,hu,hv⟩ := h.tracking C (M := trackingCut S J B.ρ) le_rfl ht'
  have hK : 0 ≤ trackingSize S J B.ρ := (trackBound_pos S C B.ρ).le
  obtain ⟨hn,hw⟩ := hs.tracking_size h.hb.1 hθ.1 hd hd' hK
  have hw' := hv.trans hw
  refine ⟨ht,hstop,?_,(max_le_max le_rfl hu).trans hn,hw'⟩
  have ht₀ : θ/e ∈ Icc 0 r.t := ⟨(div_pos hpos h.he.1).le,hstop⟩
  have ht₁ := Ioo_subset_Icc_self ht
  have hp := ((h.stopped.mild le_rfl).2.2.2 (θ/e) ht₀).1
  have hsmall := (h.stopped.small _ ht₀).2.trans_le S.hRD
  obtain ⟨δ,hδ,hU⟩ := q.segment
  exact hδ.segment hs.lower (half_pos hd0) ((half_lt_self hd0).le.trans hd')
    (hs.height hd) hp hsmall (h.red.path θ ht₁).1 (h.red.red.2.2.1 θ ht₁)
    (h.height (Ioo_subset_Ico_self ht)) (h.red.path θ ht₁).2
    (hw'.trans (hs.segment_size hd hδ.pos hU))

lemma Entry.outer_window (h : Entry S J q₀ n e x z r)
    (q : OuterRange S J B.ρ A e a) (hθ : θ ∈ Icc (a^3/2) (z.T-a^2)) :
    OuterWindow A n r e (a^3/2/e) (θ/e) (4/a) (commonSize S J B.ρ*a^10) := by
  have he := h.he.1
  have hy : ∀ y ∈ Icc (a^3/2/e) (θ/e),
      OuterPoint ip n r z e a (e*y) (commonSize S J B.ρ*a^10) := by
    intro y hy
    exact h.outer_point q ⟨(div_le_iff₀' he).mp hy.1,((le_div_iff₀' he).mp hy.2).trans hθ.2⟩
  refine ⟨q.toOuterScale.start,div_le_div_of_nonneg_right hθ.1 he.le,(h.outer_point q hθ).stop,
    q.eps_lt,q.eps_inc,?_,?_⟩
  · intro y ht
    simpa only [mul_div_cancel_left₀ _ he.ne'] using (hy y ht).current
  · intro y ht
    simpa only [mul_div_cancel_left₀ _ he.ne'] using (hy y ht).fast

end FoldExit.Incoming
