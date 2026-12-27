module

public import Solution.Incoming.LayerWindow

public section

/-! # Initial-layer estimates for the same frozen solution as in the finite part -/

noncomputable section
open Set Filter Topology
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box}
    {S : StripData ip D B.b} {J : LagRates} {q₀ δ γ L e E T : ℝ}
    {n : ℕ} {m : Family} {x : Input} {z : ℝ → X}

lemma IncomingBox.near_frozen (h : IncomingBox ip B m E D S J q₀)
    (A : LayerScale S J B.ρ δ) (hh : 1 ≤ p.h)
    (hr : B.r ≤ A.d) (hδ : B.δ ≤ A.d)
    (hx : x ∈ ball p B) (hz : frozen p n (m.graph n) (down p x.1) (down p x.2) z)
    (t : ℝ) (ht : 0 ≤ t) : NearField ip (center p B.b) δ (z t) := by
  obtain ⟨z',hz',_,_,hlim⟩ := h.frozen_memory n hx
  rw [frozen_unique ip.rp.fc.fb.hL hz hz' t ht]
  have hl := (hlim t ht).tendsto_at (right_mem_Icc.mpr ht)
  have hi : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl' : Tendsto (fun e => e*(t+1)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hi.mul_const (t+1)
  have hb : ∀ᶠ e in 𝓝[>] (0:ℝ), ‖(m.run n e x).u t‖ ≤ ip.R_inc/2 ∧
      ‖(m.run n e x).u t - flat (center p B.b)‖ ≤ 3*A.r := by
    filter_upwards [Ioo_mem_nhdsGT h.hE,Ioo_mem_nhdsGT A.hd,
      hl'.eventually (gt_mem_nhds A.hd)] with e he he' ht'
    have he₁ := h.entry n x hx e he
    have hw := he₁.layer_window A (he₁.layer_input A hh hx hr hδ) he'.2
      (show 0 < t+1 by linarith) (le_of_lt ht') t ⟨ht,by linarith⟩
    exact ⟨hw.1.le,hw.2.1⟩
  have h1 := le_of_tendsto hl.norm (hb.mono fun _ h' => h'.1)
  have h2 := le_of_tendsto (hl.sub_const (flat (center p B.b))).norm (hb.mono fun _ h' => h'.2)
  exact A.localize _ _ (h1.trans_lt (half_lt_self ip.hR_inc_pos))
    (h2.trans (by linarith only [A.hr]))

theorem IncomingBox.layer (h : IncomingBox ip B m E D S J q₀)
    (A : LayerScale S J B.ρ δ) (hh : 1 ≤ p.h)
    (hr : B.r ≤ A.d) (hδ : B.δ ≤ A.d)
    (hx : x ∈ ball p B) (hz : frozen p n (m.graph n) (down p x.1) (down p x.2) z)
    (he : e ∈ Ioo 0 E) (he' : e < A.d) (ht : 0 < T) (hT : e*T ≤ A.d) :
    let r := m.run n e x
    Layer ip n (m.graph n) (center p B.b) B.b δ e T (proj n (down p x.1))
      (proj n (down p x.2)) r.u r.v z := by
  intro r
  have h₁ := h.entry n x hx e he
  have hi := h₁.layer_input A hh hx hr hδ
  obtain ⟨hu,hv⟩ := h₁.stopped.mild (h₁.layer_time A he' hT)
  rw [h.graph]
  refine ⟨ht.le,⟨he.1.le,h₁.he.2.le.trans S.hsafe⟩,hu,hv,mild_mono hz.1 Icc_subset_Ici_self,
    hi.slow,hi.lower,hi.graph,?_⟩
  intro t ht'
  obtain ⟨_,_,ha,hb,hon,hg⟩ := h₁.layer_window A hi he' ht hT t ht'
  exact ⟨ha,hb,h.near_frozen A hh hr hδ hx hz t ht'.1,hon,hg⟩

theorem IncomingBox.memory_comparison (h : IncomingBox ip B m E D S J q₀)
    (A : LayerScale S J B.ρ δ) (hh : 1 ≤ p.h)
    (d : ScalarDamping p (center p B.b) B.b δ γ L) (hr : B.r ≤ A.d) (hδ : B.δ ≤ A.d)
    (hx : x ∈ ball p B) (hz : frozen p n (m.graph n) (down p x.1) (down p x.2) z)
    (he : e ∈ Ioo 0 E) (he' : e < A.d) (ht : 0 < T) (hT : e*T ≤ A.d) :
    let r := m.run n e x
    let g := m.graph n
    let w := proj n (down p x.2)
    ∀ t ∈ Icc 0 T,
      spatial p 0 (r.v t - w) ≤ slowLayerError ip e T ∧
      spatial p 0 (r.u t - z t) ≤ fastLayerError ip γ L e T ∧
      spatial p 0 ((G p n e (r.u t) (r.v t) - slow p n g (r.v t)) -
        (G p n 0 (z t) w - slow p n g w)) ≤ memoryLayerError ip γ L e T := by
  intro r g w t ht'
  have hl := h.layer A hh hr hδ hx hz he he' ht hT
  exact ⟨hl.slow_error t ht',hl.fast_error d t ht',hl.memory_error (h.charts n) d t ht'⟩

end FoldExit.Incoming
