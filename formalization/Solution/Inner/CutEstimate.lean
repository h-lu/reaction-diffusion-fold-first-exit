module

public import Solution.Inner.PoleWitness

@[expose] public section

/-! # Control of the observed mean at the matching point -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {k ν₀ c m d b χ K e a s t r L C : ℝ} {q : ScalarData}
variable {x y z v P D N A T : ℝ}
variable {u δ : ℝ → ℝ}

def ratioCost (K C L : ℝ) := L+K*envelope K C

def cutDefectCost (K C : ℝ) := C^2*finalEnvelope K C (envelope K C)

structure CutEstimate (q : ScalarData) (e a K C L s : ℝ) (u : ℝ → ℝ) : Prop where
  powers : Scale e a
  coeff : q.bounded K
  atCut : q.pole-s = a^16
  jet : EndpointJet q s L
  error : (q.pole-s)^2*|q.defect e u s| ≤ cutDefectCost K C*a^6
  profile : Truncated q a s (u s) (envelope K C)
  small : ratioCost K C L*a^15 ≤ 1/2

lemma Comparison.cut_estimate (h : Comparison q e a K (poleCut q a) u δ)
    (l : PoleRange a K C) (p : PoleControl q C)
    (j : JetRange K C L D) (hd : a^16 ≤ D) (hv : ratioCost K C L*a^15 ≤ 1/2) :
    CutEstimate q e a K C L (poleCut q a) u ∧
      δ (poleCut q a) ≤ fieldEnvelope K (envelope K C)*a^6 := by
  have he : q.pole-poleCut q a = a^16 := by unfold poleCut; ring
  have hf := j q h.coeff p (poleCut q a) (by rw [he]; exact ⟨pow_pos h.powers.pos 16,hd⟩)
  obtain ⟨he',hδ,hp,_⟩ := h.passage l p (right_mem_Icc.mpr hf.span.1)
  exact ⟨⟨h.powers,h.coeff,he,hf,he',hp,hv⟩,hδ⟩

lemma CutEstimate.ratio (h : CutEstimate q e a K C L s u) :
    |q.k*a^16*u s-1| ≤ ratioCost K C L*a^15 := by
  have he := h.profile.error
  have hj := h.jet.mean
  rw [h.atCut] at he hj
  have ha := h.powers.pos
  have hv : a^16*|u s-q.W s| ≤ envelope K C*a^15 := by
    apply le_of_mul_le_mul_left _ (pow_pos ha 16)
    linarith only [he]
  have hk := h.coeff.kpos
  have hl := h.jet.pos
  have h₁ : |q.k*a^16*(u s-q.W s)| ≤ K*(envelope K C*a^15) := by
    rw [abs_mul,abs_of_pos (show 0 < q.k*a^16 by positivity),mul_assoc]
    exact mul_le_mul h.coeff.fold.2 hv (by positivity) h.coeff.pos.le
  rw [show q.k*a^16*u s-1=q.k*a^16*(u s-q.W s)+(q.k*a^16*q.W s-1) by ring]
  refine (abs_add_le _ _).trans ((add_le_add h₁ hj).trans ?_)
  unfold ratioCost
  linarith only [mul_le_mul_of_nonneg_left (h.powers.order (by decide : 15 ≤ 32)) hl.le]

lemma CutEstimate.gap (h : CutEstimate q e a K C L s u) :
    a^16/(2*K) ≤ η e*u s ∧ η e*u s ≤ 8*a^16 := by
  have ho := ratio_half h.ratio h.small
  have ha := h.powers.pos
  have hk := h.coeff.kpos
  have hp : 0 < u s := pos_of_mul_pos_right ((by norm_num : (0:ℝ)<1/2).trans_le ho.1)
    (by positivity)
  have hv := h.coeff.pos
  rw [h.powers.eta,div_le_iff₀ (by positivity)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ho.1 (pow_nonneg ha.le 16),
      mul_le_mul_of_nonneg_right h.coeff.fold.2 (show 0 ≤ a^32*u s by positivity)]
  linarith only [mul_le_mul_of_nonneg_left ho.2 (pow_nonneg ha.le 16),
    mul_le_mul_of_nonneg_right h.coeff.fold.1 (show 0 ≤ a^32*u s by positivity)]

end FoldExit.Inner
