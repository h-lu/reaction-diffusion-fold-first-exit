module

public import Solution.Inner.AiryZero

@[expose] public section

/-! # Uniform expansions at a small distance from the pole -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {k ν₀ c m d b χ K e a s t r L C : ℝ} {q : ScalarData}
variable {x y z v P D N A T : ℝ}

structure EndpointJet (q : ScalarData) (s L : ℝ) : Prop where
  one : 1 ≤ L
  span : s ∈ Ico (-64) q.pole
  small : q.pole-s ≤ 1
  half : L*(q.pole-s)^2 ≤ 1/2
  mean : |q.k*(q.pole-s)*q.W s-1| ≤ L*(q.pole-s)^2
  slope : |q.k*(q.pole-s)^2*deriv q.W s-1| ≤ L*(q.pole-s)^2
  field : |logYFun q.k q.ν s-Real.log (q.pole-s)-Real.log q.normalization| ≤ L*(q.pole-s)^2

lemma EndpointJet.pos (j : EndpointJet q s L) : 0 < L := zero_lt_one.trans_le j.one

lemma EndpointJet.gap (j : EndpointJet q s L) : 0 < q.pole-s := sub_pos.mpr j.span.2

lemma endpoint_slope (u : q.bounded K) (hs : s ∈ Ico (-64) q.pole)
    (hm : |q.k*(q.pole-s)*q.W s-1| ≤ T*(q.pole-s)^2) (hh : T*(q.pole-s)^2 ≤ 1/2) :
    |q.k*(q.pole-s)^2*deriv q.W s-1| ≤ (3*T+K*3*radius)*(q.pole-s)^2 := by
  let U := q.k*(q.pole-s)*q.W s
  have hu : U ∈ Icc (1/2) 2 := ratio_half hm hh
  have hx : |U+1| ≤ 3 := abs_le.mpr ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
  have hv : |U-1| ≤ T*(q.pole-s)^2 := hm
  have hf := mul_le_mul hx hv (abs_nonneg _) (by norm_num)
  have hn : |q.k*q.ν*s| ≤ K*3*radius := by
    rw [abs_mul,abs_mul,abs_of_pos u.kpos,abs_of_pos u.npos]
    exact mul_le_mul (mul_le_mul u.fold.2 u.drift.2 u.npos.le u.pos.le)
      (pole_bounds u hs).2 (abs_nonneg _) (by have := u.pos; positivity)
  rw [(w_deriv u hs.2).deriv,show q.k*(q.pole-s)^2*(q.k*q.W s^2+q.ν*s)-1 =
    (U+1)*(U-1)+q.k*q.ν*s*(q.pole-s)^2 by unfold U; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (q.pole-s)),add_mul,mul_assoc 3]
  exact add_le_add hf (mul_le_mul_of_nonneg_right hn (sq_nonneg _))

def JetRange (K C L D : ℝ) : Prop :=
  ∀ q : ScalarData, q.bounded K → PoleControl q C → ∀ s,
    q.pole-s ∈ Ioc 0 D → EndpointJet q s L

lemma jet_range (K C : ℝ) (hk : 1 ≤ K) (hc : 1 ≤ C) :
    ∃ L ≥ (1:ℝ), ∃ D ∈ Ioc (0:ℝ) 1, JetRange K C L D := by
  obtain ⟨δ,hδ,T,ht,h⟩ := ai_taylor_at_pole
  have hc' := zero_lt_one.trans_le hc
  have hz : 0 < zeroCost C T := by unfold zeroCost; positivity
  have hr := radius_pos
  have hk' := zero_lt_one.trans_le hk
  let L := 1+3*(2*zeroCost C T)+K*3*radius
  have hl : 1 ≤ L := le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hp := zero_lt_one.trans_le hl
  let D := min 1 (min (δ/C) ((1/2)/L))
  refine ⟨L,hl,D,⟨by unfold D; positivity,min_le_left _ _⟩,?_⟩
  intro q u p s hs
  obtain ⟨h₁,h₂,h₃⟩ := (show q.pole-s ≤ 1 ∧ q.pole-s ≤ δ/C ∧ q.pole-s ≤ (1/2)/L by
    simpa only [D,le_min_iff] using hs.2)
  have h₄ : s ∈ Ico (-64) q.pole :=
    ⟨by linarith only [h₁,show 0 < q.pole from u.delay],sub_pos.mp hs.1⟩
  have hf : L*(q.pole-s)^2 ≤ 1/2 := (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one hs.1.le h₁ (by decide : 2 ≠ 0)) hp.le).trans ((le_div_iff₀' hp).mp h₃)
  obtain ⟨ha,hm⟩ := p.at_zero u ht (show TaylorAt T δ from h) h₄ ((le_div_iff₀' hc').mp h₂)
  have hl₁ : 2*zeroCost C T ≤ L := by
    unfold L
    linarith only [hz,mul_pos hk' hr]
  have hv := mul_le_mul_of_nonneg_right hl₁ (sq_nonneg (q.pole-s))
  have hv' : zeroCost C T*(q.pole-s)^2 ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (by linarith only [hz] : zeroCost C T ≤ 2*zeroCost C T)
      (sq_nonneg _)).trans (hv.trans hf)
  refine ⟨hl,h₄,h₁,hf,hm.trans hv,?_,(relative_log u hs.1 ha hv' h₄.2).trans ?_⟩
  · exact (endpoint_slope u h₄ hm (hv.trans hf)).trans (mul_le_mul_of_nonneg_right
      (by unfold L; linarith only) (sq_nonneg _))
  rwa [← mul_assoc]

end FoldExit.Inner
