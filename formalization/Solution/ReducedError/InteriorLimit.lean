module

public import Solution.Recovery.EntranceSync

public section

/-! # Fixed positive time limit before reduced contact -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.ReducedError
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner
variable {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
  {J : LagRates} {q₀ E : ℝ} {x : Input} {r : Run} {z : Contact} {m : Family}
open FoldExit.Smoothing
variable {l : ℕ} {b β θ : ℝ}
variable {φ : Reaction} {w' y' : X} {e' : ℝ}
variable {U : Set Input} {δ : ℝ}
open FoldExit.Tails
variable {γ α c d₀ : ℝ} {r' : Run}
open FoldExit.LocalFlow
variable {v₀ u₀ z₀ w₀ : X}
open FoldExit.Dual
variable {F G H U₁ V₁ F₁ G₁ : ℝ → ℝ} {σ τ η₀ : ℝ}
open FoldExit.Convolution
variable {P : ℝ × ℝ → Prop} {B₁ B₂ A₁ A₂ : ℝ}
variable {i₁ i₂ : Kind}
variable {I : Branch}
open FoldExit.Leakage
open FoldExit.Recovery
variable {z' : Contact} {g₀ : Chart}

lemma input_red (H : IncomingBox ip B m E D S J q₀) (n : ℕ) (hx : x ∈ ball p B) :
    ReducedWindow ip D n B.b S.c q₀ (contact p n m x) (down p x.2) :=
  (H.entry n x hx (E/2) ⟨half_pos H.hE,half_lt_self H.hE⟩).red

lemma zero_time : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds

lemma interior_live (H : IncomingBox ip B m E D S J q₀) (hx : x ∈ ball p B)
    (ht : t ∈ Ico 0 (contact p n m x).T) :
    (∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioo 0 E ∧ t/e ≤ (m.run n e x).t) ∧
    Tendsto (fun e => (m.run n e x).v (t/e)) (𝓝[>] 0) (𝓝 ((contact p n m x).path t)) ∧
    (0 < t → Tendsto (fun e => (m.run n e x).u (t/e)) (𝓝[>] 0)
      (𝓝 ((buildChart ip.rp.fc n).lower ((contact p n m x).path t)))) := by
  let z := contact p n m x
  let g := buildChart ip.rp.fc n
  obtain ⟨M,_,h⟩ := H.tracking
  obtain ⟨K,_,γ,hγ,hb⟩ := h M le_rfl
  have hm : Tendsto (fun e : ℝ => M*η e^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using Estimate.eta_tendsto.const_mul M
  have hy : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioo 0 E ∧ t/e ≤ (m.run n e x).t ∧
      ‖(m.run n e x).v (t/e) - z.path t‖ ≤ K*e*(1+|Real.log (z.T-t)|) ∧
      ‖(m.run n e x).u (t/e) - g.lower ((m.run n e x).v (t/e))‖ ≤
        K*(Real.exp (-γ*(t/e)) + e/(z.T-t)) := by
    filter_upwards [Ioo_mem_nhdsGT H.hE,hm.eventually (gt_mem_nhds (sub_pos.mpr ht.2))]
      with e he he'
    change M*η e^2 < z.T-t at he'
    have hh := hb n x hx e he t ⟨ht.1,by change t ≤ z.T - _; linarith only [he']⟩
    rw [H.graph] at hh
    exact ⟨he,hh.1,hh.2.2.2.2,hh.2.2.2.1⟩
  have hv : Tendsto (fun e => (m.run n e x).v (t/e)) (𝓝[>] 0) (𝓝 (z.path t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hy.mono fun _ h => h.2.2.1) ?_
    simpa using (zero_time.const_mul K).mul_const (1+|Real.log (z.T-t)|)
  refine ⟨hy.mono fun _ h => ⟨h.1,h.2.1⟩,hv,fun ht' => ?_⟩
  have hr := (input_red H n hx).red
  have hc := H.charts n
  rw [H.graph] at hc
  have hl := (lower_continuous hc (hr.2.2.1 t ⟨ht.1,ht.2.le⟩)
    (hr.2.2.2.2.1 t ht)).tendsto.comp hv
  have htop : Tendsto (fun e : ℝ => t/e) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using (tendsto_const_mul_atTop_of_pos ht').mpr
      (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
  have hbot := (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hγ)).mpr htop
  have hu : Tendsto (fun e => (m.run n e x).u (t/e) - g.lower ((m.run n e x).v (t/e)))
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hy.mono fun _ h => h.2.2.2) ?_
    simpa using ((Real.tendsto_exp_atBot.comp hbot).add (zero_time.div_const (z.T-t))).const_mul K
  simpa only [Function.comp_apply,sub_add_cancel,zero_add,g,z] using hu.add hl

end FoldExit.ReducedError
