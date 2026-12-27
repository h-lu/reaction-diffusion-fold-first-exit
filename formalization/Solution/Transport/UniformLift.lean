module

public import Solution.Transport.MovingPair

public section

/-! # Higher norms up to any common time, with the same uniform scale -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Transport
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T e σ L D₀ : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
  {r r' : Run} {h : Setup ip B m E b θ I} {H : OperatorWindow ip}

lemma interval_lift (h : Setup ip B m E b θ I) (j l : ℕ) :
    ∃ K > (0:ℝ), ∀ {e σ : ℝ} (P : Paths h l e σ) {t A : ℝ}, t ∈ Icc (θ/e) P.stop →
      0 ≤ A → (∀ y ∈ Icc (θ/e) t, atDistance p 0 P.run P.full y A) →
      atDistance p j P.run P.full t (K*(σ+A)) := by
  obtain ⟨M,hM,hi⟩ := interval_start h l
  have hp := h.width.pos
  obtain ⟨K,hK,hb⟩ := positive_orders h.H h.W.region h.heR h.smooth
    (show θ/2 ∈ Ioc (0:ℝ) 1 from ⟨half_pos hp,(half_le_self hp.le).trans h.width.one⟩) j l
    (show θ/8 ∈ Ioc (0:ℝ) 1 from ⟨by positivity,by linarith only [h.width.one]⟩)
  refine ⟨K*(1+M),by positivity,?_⟩
  intro e σ P t A ht ha hu
  have he := P.param.1
  have hs := P.pos
  have hT := mul_div_cancel₀ θ he.ne'
  have h₁ : 0 < θ/e := div_pos hp he
  have h₂ := le_mul_of_one_le_left (add_nonneg hs.le ha) (le_add_of_nonneg_right hM.le)
  rw [mul_assoc]
  refine hb P.n P.x P.member.2 e P.param P.unit (7*(θ/e)/8) t _ (by positivity)
    (by linarith only [hp,hT]) ht.2 (P.floor.trans ((le_add_of_nonneg_right ha).trans h₂))
    ?_ t (right_mem_Icc.mpr (by linarith only [ht.1,h₁]))
      (by linarith only [hT,mul_le_mul_of_nonneg_left ht.1 he.le])
  intro y hy
  rcases le_total y (θ/e) with h₃|h₃
  · exact ((hi P).2 y ⟨hy.1,h₃⟩).mono
      (mul_le_mul (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_right ha) hs.le
        (by positivity))
  exact (hu y ⟨h₃,hy.2⟩).mono ((le_add_of_nonneg_left hs.le).trans h₂)

lemma Paths.since (P : Paths h l e σ) (ht : t ∈ Icc (θ/e) P.stop) :
    t ∈ Icc 0 P.stop ∧ θ ≤ e*t :=
  ⟨⟨(div_pos h.width.pos P.param.1).le.trans ht.1,ht.2⟩,(div_le_iff₀' P.param.1).mp ht.1⟩

lemma velocity_lift (h : Setup ip B m E b θ I) (l : ℕ) :
    ∃ K > (0:ℝ), ∀ {e σ : ℝ} (P : Paths h l e σ) {t A : ℝ}, t ∈ Icc (θ/e) P.stop →
      0 ≤ A → (∀ y ∈ Icc (θ/e) t, atDistance p 0 P.run P.full y A) →
      ∀ V W : X, lap p (P.run.v t) (V-G p P.n e (P.run.u t) (P.run.v t)) →
        lap p (P.full.v t) (W-G p 0 e (P.full.u t) (P.full.v t)) →
        ‖W-V‖ ≤ K*(σ+A) := by
  obtain ⟨M,hM,hm⟩ := interval_lift h 2 l
  obtain ⟨B₁,hB,hb⟩ := positive_fields h.smooth ⟨h.width.pos,h.width.one⟩ (0+2*l)
  obtain ⟨L,hL,hf⟩ := source_change h.W.region hB.le 0 l
  refine ⟨M+L,by positivity,?_⟩
  intro e σ P t A ht ha hu V W hV hW
  obtain ⟨ht',hs⟩ := P.since ht
  have ht₁ : t ∈ Icc 0 P.run.t := ⟨ht'.1,(le_min_iff.mp ht'.2).1⟩
  have ht₂ : t ∈ Icc 0 P.full.t := ⟨ht'.1,(le_min_iff.mp ht'.2).2⟩
  have hr₁ := actual_range h.H h.W.region h.heR P.member.2 P.param ht₁
  have hr₂ := actual_range h.H h.W.region h.heR P.member.2 P.param ht₂
  have hg := (hf hr₂ hr₁ (hb 0 _ P.member.2 _ P.param t ht₂ hs)
    (hb P.n _ P.member.2 _ P.param t ht₁ hs) (P.floor.trans (le_add_of_nonneg_right ha))
    ((hu t (right_mem_Icc.mpr ht.1)).mono (le_add_of_nonneg_left P.pos.le))).slow
  have hd := lap_estimate (j := 0) (hm P ht ha hu).slow (lap_subtract hW hV)
  have hh := sob_add hd hg
  rw [sub_sub_sub_comm,sub_add_cancel,← add_mul] at hh
  exact hh.norm

end FoldExit.Transport
