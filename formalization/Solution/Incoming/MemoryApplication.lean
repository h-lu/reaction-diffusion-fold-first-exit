module

public import Solution.Incoming.LayerSources

@[expose] public section

/-! # Matching the displacement to the propagated memory, uniformly in the data -/

noncomputable section
open Set MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box}
    {S : StripData ip D B.b} {J : LagRates} {q₀ e E t a δ γ L : ℝ} {n : ℕ}
    {x : Input} {z : Contact} {r : Run} {y : ℝ → X} {m : Family}

def memoryTrace (p : Model) (n : ℕ) (g : Chart) (x : Input) (y : ℝ → X) (s : ℝ) :=
  let w := proj n (down p x.2)
  G p n 0 (y s) w - slow p n g w

def memoryValue (p : Model) (n : ℕ) (g : Chart) (x : Input) (y : ℝ → X) :=
  ∫ s in Ici 0, memoryTrace p n g x y s

lemma LayerBox.frozen_decay (A : LayerBox ip B m E) (hh : 1 ≤ p.h)
    (hx : x ∈ ball p B) (hy : frozen p n (m.graph n) (down p x.1) (down p x.2) y) :
    ∀ s ≥ 0, ‖memoryTrace p n (m.graph n) x y s‖ ≤
      Real.exp (-Real.sqrt B.b*s) * memoryAmplitude ip B.ρ := by
  obtain ⟨u,hu,_,hdec,_⟩ := A.window.frozen_memory n hx
  have hv := A.window.entry n x hx (E/2) ⟨half_pos A.window.hE,half_lt_self A.window.hE⟩
  have hi := hv.layer_input A.scale hh hx A.fast A.slow
  have hg : ‖(m.graph n).lower (proj n (down p x.2))‖ < ip.R_inc := by
    rw [A.window.graph]
    exact hi.graph.small
  intro s hs
  have hn := A.window.near_frozen A.scale hh A.fast A.slow hx hy s hs
  have hf := graph_memory_norm ip n hn.small hg hi.slow.small
  rw [frozen_unique ip.rp.fc.fb.hL hy hu s hs] at hf
  rw [memoryTrace,frozen_unique ip.rp.fc.fb.hL hy hu s hs]
  refine hf.trans ((mul_le_mul_of_nonneg_left (hdec s hs)
    (zero_le_one.trans ip.hL_G_e_ge)).trans_eq ?_)
  unfold memoryAmplitude
  ring

lemma source_difference (p : Model) {u v w y : X} {a b : ℝ}
    (h : spatial p 0 ((u-v)-y) ≤ a) (h' : ‖v-w‖ ≤ b) :
    spatial p 0 ((u-w)-y) ≤ a+b := by
  rw [show u-w-y = (u-v-y)+(v-w) by abel]
  exact (energy_triangle _ _ _).trans (add_le_add h ((energy_le _ _).trans h'))

def memoryCost {b : ℝ} (S : StripData ip D b) (ρ γ L : ℝ) :=
  matchBound (Real.sqrt b) (memoryAmplitude ip ρ) (stripRemainder S)
    (memoryLayerError ip γ L 1 1 + stripSlope S)

theorem Entry.matching (h : Entry S J q₀ n e x z r)
    (hsc : MatchScale e t a) (hs : t ≤ r.t) (hb : e*t ≤ B.b/2)
    (d : ScalarDamping p (center p B.b) B.b δ γ L)
    (hc : chartOK p n (buildChart ip.rp.fc n) B)
    (hl : ∀ T, 0 < T → T ≤ t → Layer ip n (buildChart ip.rp.fc n) (center p B.b) B.b δ e T
      (proj n (down p x.1)) (proj n (down p x.2)) r.u r.v y)
    (hi : IntegrableOn (memoryTrace p n (buildChart ip.rp.fc n) x y) (Ici 0))
    (hd : ∀ s ≥ 0, ‖memoryTrace p n (buildChart ip.rp.fc n) x y s‖ ≤
      Real.exp (-Real.sqrt B.b*s) * memoryAmplitude ip B.ρ) :
    ‖e⁻¹ • (r.v t - z.path (e*t)) - heat p (e*t)
      (memoryValue p n (buildChart ip.rp.fc n) x y)‖ ≤ memoryCost S B.ρ γ L * a^4 := by
  let g := buildChart ip.rp.fc n
  let f := fun s => G p n e (r.u s) (r.v s) - slow p n g (z.path (e*s))
  have ht := (inv_pos.mpr hsc.pos).trans_le hsc.window
  have hl₁ := hl t ht le_rfl
  have hl₂ := hl a⁻¹ (inv_pos.mpr hsc.pos) hsc.window
  have hred := mild_mono h.red.red.2.1 (Icc_subset_Icc_right
    (show e*t ≤ z.T by linarith only [hb,h.red.lo,h.hb.1]))
  obtain ⟨hki,heq⟩ := scaled_displacement h.he.1 ht.le hl₁.slow hred
  rw [heq]
  have hM := mul_nonneg (zero_le_one.trans ip.hL_G_e_ge)
    (div_nonneg h.hρ.le (by norm_num : (0:ℝ) ≤ 4))
  refine hsc.integrated (f := f) (Real.sqrt_pos.mpr h.hb.1) hM (stripRemainder_pos S).le hki
    hi hd (h.layer_source ht hs hb hl₁) ?_
  intro s hx
  have hs' := (hl₂.near _ hx).2.2.2.2.small
  have hgap := h.layer_gap ht hs hb _ ⟨hx.1,hx.2.trans hsc.window⟩ hs'
  rw [add_mul]
  exact source_difference p ((hl₂.memory_error hc d s hx).trans (hsc.scale_memory ip d))
    (hgap.trans (mul_le_mul_of_nonneg_left
      (hsc.parameter.le.trans (hsc.order (by decide))) (stripSlope_nonneg S)))

theorem LayerBox.memory_matching (A : LayerBox ip B m E) (hh : 1 ≤ p.h)
    (hx : x ∈ ball p B) (hy : frozen p n (m.graph n) (down p x.1) (down p x.2) y)
    (hi : IntegrableOn (memoryTrace p n (m.graph n) x y) (Ici 0))
    (he : e ∈ Ioo 0 E) (hsc : MatchScale e t a) (hθ : e*t ≤ A.scale.d) :
    let r := m.run n e x
    let z := contact p n m x
    ‖e⁻¹ • (r.v t-z.path (e*t)) - heat p (e*t) (memoryValue p n (m.graph n) x y)‖ ≤
      memoryCost A.S B.ρ A.γ A.L * a^4 := by
  intro r z
  have h := A.window.entry n x hx e he
  have he' := he.2.trans_le A.cutoff
  have hs := h.layer_time A.scale he' hθ
  have hb : e*t ≤ B.b/2 := by linarith only [hθ,A.scale.time,h.hb.1]
  have hd := A.frozen_decay hh hx hy
  have hc := A.window.charts n
  rw [A.window.graph] at hc hi hd ⊢
  refine h.matching hsc hs hb A.damping hc ?_ hi hd
  intro T hT hT'
  have hl := A.window.layer A.scale hh A.fast A.slow hx hy he he' hT
    ((mul_le_mul_of_nonneg_left hT' he.1.le).trans hθ)
  rw [A.window.graph] at hl
  exact hl

end FoldExit.Incoming
