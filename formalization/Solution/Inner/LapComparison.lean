module

public import Solution.Inner.ReducedSpatial

@[expose] public section

/-! # Two-time comparison of Laplacians on the full and reduced trajectories -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}

lemma two_laps {a b f g : X} {P Q : ℝ} (hd : 0 < d)
    (ha : ‖a - lapHeat p 1 d f‖ ≤ P)
    (hb : ‖b - lapHeat p 1 d g‖ ≤ Q) :
    ‖a-b‖ ≤ P + d⁻¹*‖f-g‖ + Q := by
  have hl : ‖lapHeat p 1 d f - lapHeat p 1 d g‖ ≤ d⁻¹*‖f-g‖ := by
    rw [← map_sub]
    simpa only [one_mul] using
      norm_lapHeat_apply_le (p := p) (d := 1) (t := d) (by simpa using hd) (f-g)
  exact (norm_sub_le_norm_sub_add_norm_sub a (lapHeat p 1 d g) b).trans (add_le_add
    ((norm_sub_le_norm_sub_add_norm_sub a (lapHeat p 1 d f) _).trans (add_le_add ha hl))
    ((norm_sub_rev _ _).trans_le hb))

def fullG (p : Model) (n : ℕ) (r : Run) (e θ : ℝ) :=
  G p n e (r.u (θ/e)) (r.v (θ/e))

lemma slow_path (h : Entry S J q₀ n e x z r) (ht : θ/e ≤ r.t) :
    mild p n 1 0 (Icc 0 θ) (proj n (down p x.2)) (fullG p n r e)
      (fun t => r.v (t/e)) ∧ ContinuousOn (fullG p n r e) (Icc 0 θ) := by
  obtain ⟨hu,hv⟩ := h.stopped.mild ht
  have he : e ∈ Icc 0 ip.e_safe := ⟨h.he.1.le,h.he.2.le.trans S.hsafe⟩
  have hg := along_joint (f := jointSlow p n) (e := e) hu.2.1 hv.2.1
    fun s hs => (contDiffAt_G ip.rp.fc.fb.hL n (ip.hsafe_ball e he _ _
      (h.small_fields s ⟨hs.1,hs.2.trans ht⟩).1 (h.small_fields s ⟨hs.1,hs.2.trans ht⟩).2)).continuousAt
  exact ⟨on_slow_clock (f := fun t => G p n e (r.u t) (r.v t)) h.he.1 hv,
    hg.comp (f := fun s => s/e) (by fun_prop)
      fun _ hs => ⟨div_nonneg hs.1 h.he.1.le,div_le_div_of_nonneg_right hs.2 h.he.1.le⟩⟩

lemma lap_difference (h : Entry S J q₀ n e x z r) (H : SpatialWindow ip)
    (A : OperatorWindow ip) (u : UniformPath ip B.b M)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) (he : e < A.E) (he' : e ≤ H.E)
    (hb : e ≤ B.b/8) (ht : θ/e ≤ r.t) (hd : 0 < d) (hs : B.b/4 ≤ θ-d)
    (hs' : B.b/4 ≤ z.T-d) (hl : lap p (r.v (θ/e)) v) :
    let g := buildChart ip.rp.fc n
    ‖v - (z.V - slow p n g z.v)‖ ≤ 2*actualHeat H A B.b*Real.sqrt d +
      d⁻¹*‖r.v ((θ-d)/e)-z.path (z.T-d)‖ + 2*reducedHeat H M*Real.sqrt d := by
  obtain ⟨hm,hg⟩ := slow_path h ht
  refine two_laps hd (lap_moment (u := fun y => r.v (y/e)) hl hm hg
    (actualHeat_pos H A B.b).le hd (by linarith only [hs,h.hb.1]) ?_)
    (lap_moment (u := z.path) (t := z.T) h.red.red.2.2.2.2.2.2.1 h.red.red.2.1
      h.red.slow_continuous (reducedHeat_pos H M).le hd (by linarith only [hs',h.hb.1]) ?_)
  · intro y hy
    exact actual_heat (t := y/e) h H A he he' hb
      (by rw [mul_div_cancel₀ _ h.he.1.ne']; exact hs.trans hy.1.le)
      ((div_le_div_of_nonneg_right hy.2.le h.he.1.le).trans ht)
  intro y hy
  exact reduced_heat h H u hc ⟨hs'.trans hy.1.le,hy.2.le⟩

end FoldExit.Inner
