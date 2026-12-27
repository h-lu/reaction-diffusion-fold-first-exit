module

public import Solution.Memory.FirstMode

public section

/-! # Frozen decay proportional to the actual initial distance -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Memory
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Inner FoldExit.AiryPole FoldExit.AiryAsymp MeasureTheory
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {n : ℕ} {g : Chart}
    {z : Contact} {x x' : Input} {u u' : Exit} {v w w' : X} {E : ℝ} {F₀ : PassageBox ip B m E}
variable {a b s t r T d c K L M δ ε : ℝ} {y y' W W' : ℝ → X} {ξ ξ' h i : X}
    {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ} {A : OperatorWindow ip}

lemma frozen_distance (H : LayerBox ip B m E) (hx : x ∈ ball p B)
    (hy : frozen p n (m.graph n) (down p x.1) (down p x.2) y) (ht : 0 ≤ t) :
    let U := (m.graph n).lower (proj n (down p x.2))
    ‖y t-U‖ ≤ Real.exp (-Real.sqrt B.b*t)*‖proj n (down p x.1)-U‖ := by
  intro U
  have h := H.window
  obtain ⟨y',hy',_,_,hz⟩ := h.frozen_memory n hx
  rw [frozen_unique ip.rp.fc.fb.hL hy hy' t ht]
  have hr := (h.entry n x hx (E/2) ⟨half_pos h.hE,half_lt_self h.hE⟩).red
  have hon := hr.red.2.2.1 _ (left_mem_Icc.mpr hr.red.1.le)
  have hh := hr.red.2.2.2.2.1 _ (left_mem_Ico.mpr hr.red.1)
  rw [hr.red.2.1.1,← h.graph] at hon hh
  have hl := (hz t ht).tendsto_at (right_mem_Icc.mpr ht)
  have hv := (lower_continuous (h.charts n) hon hh).tendsto.comp
    (((h.freeze n hx).slow t ht).tendsto_at (right_mem_Icc.mpr ht))
  have he : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hk := (he.const_mul H.S.W).const_add
    (Real.exp (-Real.sqrt B.b*t)*‖proj n (down p x.1)-U‖)
  rw [mul_zero,add_zero] at hk
  refine le_of_tendsto_of_tendsto ((hl.sub hv).norm) hk ?_
  filter_upwards [h.finite_time n hx (t+1)] with e he'
  have ha := h.entry n x hx e he'.1
  obtain ⟨hu,hv'⟩ := ha.stopped.mild he'.2.1
  simp only [Function.comp_apply,U,h.graph]
  exact (H.S.strip n ha.red ha.he (by linarith only [ht]) he'.2.2 hu hv'
    (ha.init.trans (min_le_left _ _)) t ⟨ht,by linarith⟩).2.2.1

end FoldExit.Memory
