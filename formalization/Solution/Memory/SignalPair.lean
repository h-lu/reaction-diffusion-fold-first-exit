module

public import Solution.Memory.SharpFreeze

@[expose] public section

/-! # Two admissible inputs sharing a nonconstant slow datum -/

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

structure SignalPair (p : Model) (B : Box) (m : Family) (x x' : Input) (a s : ℝ) : Prop where
  fast : 0 < a
  slow : 0 < s
  fastSize : a ≤ B.b^2
  slowSize : s ≤ B.b
  common : x.2 = x'.2
  different : x.1 ≠ x'.1
  initial : down p x.1 = flat (center p B.b)+a • first
  base : down p x'.1 = flat (center p B.b)
  level : down p x.2 = flat B.b+s • first
  lower : ‖(m.graph 0).lower (down p x.2)-flat (center p B.b)‖ ≤ a

lemma lower_at_flat (H : LayerBox ip B m E) :
    ContinuousAt (m.graph 0).lower (flat B.b) ∧
      (m.graph 0).lower (flat B.b) = flat (center p B.b) := by
  obtain ⟨hon,_,he⟩ := homogeneous_lower ip.rp 0 H.window.hb
  have hc := H.window.charts 0
  rw [H.window.graph] at hc ⊢
  refine ⟨lower_continuous hc hon ?_,he⟩
  rw [Chart.height,FoldExit.Q,avg_flat,sub_self,hc.2.2.2.1,hc.2.2.2.2.1,sub_zero]
  exact H.window.hb.1

lemma pulse_small (p : Model) (b : ℝ) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ‖inputMode p b s-flat b‖ ≤ r := by
  have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (hi.mul_const ‖upFirst p‖)
  rw [zero_mul] at h
  filter_upwards [self_mem_nhdsWithin,h.eventually_le_const hr] with s hs h'
  rw [mode_dist p b (le_of_lt hs)]
  exact h'

lemma signal_pair (H : LayerBox ip B m E) (hh : 1 ≤ p.h) (hr : 0 < r) (hd : 0 < δ) :
    let D : Box := ⟨B.b,B.ρ,r,δ⟩
    ∃ x ∈ ball p D, ∃ x' ∈ ball p D, ∃ a s, SignalPair p B m x x' a s := by
  intro D
  obtain ⟨a,ha,hx⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (sq_pos_of_pos H.window.hb.1))).and
    (pulse_small p (center p B.b) hr)).exists
  have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hv : Tendsto (fun s : ℝ => flat B.b+s • first) (𝓝[>] 0) (𝓝 (flat B.b)) := by
    simpa using (hi.smul_const first).const_add (flat B.b)
  have hu := (lower_at_flat H).1.tendsto.comp hv
  rw [(lower_at_flat H).2,tendsto_iff_norm_sub_tendsto_zero] at hu
  obtain ⟨s,hs,hy,hl⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT H.window.hb.1)).and
    ((pulse_small p B.b hd).and (hu.eventually_le_const ha.1))).exists
  let C := center p B.b
  refine ⟨(inputMode p C a,inputMode p B.b s),⟨mode_avg _ _ _,hx,hy⟩,
    (flat C,inputMode p B.b s),⟨mode_avg _ _ _,by simpa [C,D] using hr.le,hy⟩,a,s,ha.1,hs.1,
    ha.2.le,hs.2.le,rfl,?_,mode_down hh _ _,down_flat hh _,mode_down hh _ _,?_⟩
  · intro he
    have he' : inputMode p C a = flat C := he
    have h := congrArg (down p) he'
    rw [mode_down hh,down_flat hh,add_eq_left,smul_eq_zero] at h
    exact (norm_ne_zero_iff.mp (by rw [first_norm]; norm_num)) (h.resolve_left ha.1.ne')
  change ‖(m.graph 0).lower (down p (inputMode p B.b s))-flat C‖ ≤ a
  rw [mode_down hh]
  exact hl

end FoldExit.Memory
