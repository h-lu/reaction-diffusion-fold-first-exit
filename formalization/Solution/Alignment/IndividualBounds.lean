module

public import Solution.Alignment.SynchronizedClock

public section

/-! # Full graph bounds and source tails at independent times -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Alignment
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T e σ L D₀ : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
  {r r' : Run} {h : Setup ip B m E b θ I} {H : OperatorWindow ip}
variable {Y : ℝ} {u' v' V W : X}
variable {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ}
variable {P : Transport.Paths h l e σ}
open FoldExit.Transport FoldExit.AiryPole FoldExit.AiryAsymp
variable {G₀ : SpatialWindow ip} {a U D₁ δ ξ τ : ℝ} {q : ScalarData} {g : Chart}
open FoldExit.Crossing
variable {u₀ v₀ f g₀ Z : X} {N₀ R₀ : ℝ}
variable {o : ℝ → ℝ} {s' t' : ℝ} {m₀ : ℕ}

lemma individual_shadows (h : Setup ip B m E b θ I) (l : ℕ) :
    ∃ Y ≥ (1:ℝ), ∀ {e σ : ℝ} (P : Paths h l e σ), e < ip.R_inc → σ^2 ≤ e →
      ∀ {t t'}, t ∈ Icc (θ/e) P.run.t → t' ∈ Icc (θ/e) P.full.t →
        Shadow ip e (P.run.u t) (P.run.v t) Y ∧ Shadow ip e (P.full.u t') (P.full.v t') Y := by
  obtain ⟨C,hc,hb⟩ := positive_fields h.smooth ⟨h.width.pos,h.width.one⟩ (2*(2*l))
  obtain ⟨K,hk,hg⟩ := SmoothGraph.graph_comparison ip.rp.fc.fb.hL ip.rp.fc.fb.gp
    (2*l) C hc.le
  let Y := max 1 (tubeCost h.S θ + K)
  have hy : 1 ≤ Y := le_max_left _ _
  have hj : tubeCost h.S θ + K ≤ Y := le_max_right _ _
  refine ⟨Y,hy,?_⟩
  intro e σ P he hs t t' h₁ h₂
  have ha := (div_le_iff₀' P.param.1).mp h₁.1
  have ha' := (div_le_iff₀' P.param.1).mp h₂.1
  have hp := (div_pos h.width.pos P.param.1).le
  have h₃ := Icc_subset_Icc hp (le_refl _) h₁
  have hr : ‖P.run.v t‖ ≤ ip.rp.fc.fb.gp.R_g / 2 :=
    (SmoothGraph.quarter_bound (entry_domain P.first h₃).1).trans
      (by linarith only [ip.rp.fc.fb.gp.hR_pos])
  have hd := (hg P.n (avg (P.run.u t)) _ hr (hb P.n _ P.member.2 _ P.param t h₃ ha).slow).trans
    ((P.tail_square hk).trans (mul_le_mul_of_nonneg_left hs hk))
  refine ⟨entry_shadow P.first he h.width.pos h₃ ha hy hj ?_,
    entry_shadow P.second he h.width.pos (Icc_subset_Icc hp (le_refl _) h₂) ha' hy hj ?_⟩
  · unfold refU Chart.U
    rw [add_sub_add_left_eq_sub]
    exact hd
  change ‖refU ip (P.full.u t') (P.full.v t')-refU ip (P.full.u t') (P.full.v t')‖ ≤ _
  rw [sub_self,norm_zero]
  exact mul_nonneg hk P.param.1.le

lemma displacement_tail (h : Setup ip B m E b θ I) (l : ℕ) :
    ∃ M > (0:ℝ), ∀ {e σ : ℝ} (P : Paths h l e σ) {t}, t ∈ Icc (θ/e) P.run.t →
      let u := P.run.u t
      let v := P.run.v t
      ‖F p P.n e u v-F p 0 e u v‖ ≤ M*σ ∧ ‖G p P.n e u v-G p 0 e u v‖ ≤ M*σ := by
  obtain ⟨C,hc,hb⟩ := positive_fields h.smooth ⟨h.width.pos,h.width.one⟩ (0+2*l)
  obtain ⟨L,hl,hf⟩ := h.W.region.source (0+2*l)
  refine ⟨L*(1+C),by positivity,?_⟩
  intro e σ P t ht u v
  have hs := (div_le_iff₀' P.param.1).mp ht.1
  have ht₁ : t ∈ Icc 0 P.run.t := ⟨(div_pos h.width.pos P.param.1).le.trans ht.1,ht.2⟩
  have hr := actual_range h.H h.W.region h.heR P.member.2 P.param ht₁
  have hg := hf 0 hr.small hr.fast hr.slow (hb P.n _ P.member.2 _ P.param t ht₁ hs)
  rw [norm_sub_rev,norm_sub_rev (G p P.n e u v)]
  have hh := P.tail_bound (show 0 ≤ L*(1+C) by positivity)
  have h₁ : proj P.n (F p 0 e u v) = F p P.n e u v :=
    congrFun (jointFast_proj p P.n) (e,u,v)
  have h₂ : proj P.n (G p 0 e u v) = G p P.n e u v :=
    congrFun (jointSlow_proj p P.n) (e,u,v)
  rw [← h₁,← h₂]
  exact ⟨(gain_tail (k := 0) (l := l) hg.fast P.n).norm.trans hh,
    (gain_tail (k := 0) (l := l) hg.slow P.n).norm.trans hh⟩

end FoldExit.Alignment
