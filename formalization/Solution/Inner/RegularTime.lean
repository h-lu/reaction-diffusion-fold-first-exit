module

public import Solution.Inner.PoleRemainder

@[expose] public section

/-! # A nonsingular derivative for the renormalized time -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {k ν₀ c m d b χ K e a s t r L C : ℝ} {q : ScalarData}
variable {x y z v P D N A T : ℝ}

def poleClock (q : ScalarData) (s : ℝ) :=
  -q.k*(q.pole-s)^2*q.Z s - q.c/q.k^2*Real.log (q.k*(q.pole-s))

def poleClockRate (q : ScalarData) (s : ℝ) :=
  let r := q.pole-s
  let x := q.k*r*q.W s
  (-2)*q.k*r*(x-1)*q.Z s - q.k*r^2*forcingTail q s - q.c/q.k^2*((x^3-1)/r)

lemma clock_deriv (u : q.bounded K) (hs : s < q.pole) :
    HasDerivAt (poleClock q) (poleClockRate q s) s := by
  have hk := u.kpos
  have hr := sub_pos.mpr hs
  have h₁ := (hasDerivAt_id' s).const_sub q.pole
  have h₂ : HasDerivAt q.Z (2*q.k*q.W s*q.Z s+
      rFun q.k q.ν q.c q.m q.d q.b q.χ s) s := hasDerivAt_zFun u.kpos u.npos hs
  have h₃ := ((h₁.const_mul q.k).log (mul_pos hk hr).ne').const_mul (q.c/q.k^2)
  refine (((((h₁.pow 2).const_mul (-q.k)).mul h₂)).sub h₃).congr_deriv ?_
  rw [show rFun q.k q.ν q.c q.m q.d q.b q.χ s = q.c*q.W s^3+forcingTail q s by
    unfold forcingTail ScalarData.W rFun; dsimp only; ring]
  unfold poleClockRate
  simp only [Pi.pow_apply]
  field_simp
  ring

lemma EndpointJet.cube (j : EndpointJet q s L) :
    |((q.k*(q.pole-s)*q.W s)^3-1)/(q.pole-s)| ≤ 7*L := by
  let x := q.k*(q.pole-s)*q.W s
  have hx : x ∈ Icc (1/2) 2 := ratio_half j.mean j.half
  have hv : |x^2+x+1| ≤ 7 := abs_le.mpr
    ⟨by linarith only [sq_nonneg x,hx.1],by nlinarith only [hx.1,hx.2]⟩
  have hm : |x-1| ≤ L*(q.pole-s)^2 := j.mean
  have hr := j.gap
  have hl := j.pos
  change |(x^3-1)/(q.pole-s)| ≤ _
  rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,show x^3-1=(x^2+x+1)*(x-1) by ring,abs_mul]
  exact (mul_le_mul hv hm (abs_nonneg _) (by norm_num)).trans
    (by linarith only [mul_le_mul_of_nonneg_left j.small (show 0 ≤ L*(q.pole-s) by positivity)])

def clockCost (K C L : ℝ) :=
  2*K*L*weightedZCost K C+K*forcingCost K C+16*K*(7*L)

lemma EndpointJet.rate (j : EndpointJet q s L) (u : q.bounded K) (p : PoleControl q C) :
    |poleClockRate q s| ≤ clockCost K C L := by
  let r := q.pole-s
  have hr : 0 < r := j.gap
  have hk := u.pos
  have hl := j.pos
  have hz := p.z_weight u j.span
  have hs := p.forcing_tail u j.span
  have h₁ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left u.fold.2 (by norm_num : (0:ℝ) ≤ 2))
    (show L ≤ L from le_rfl) hl.le (by positivity))
    hz (mul_nonneg (pow_nonneg hr.le _) (abs_nonneg _)) (by positivity)
  have h₂ := mul_le_mul u.fold.2 hs (mul_nonneg hr.le (abs_nonneg _)) hk.le
  have h₃ := mul_le_mul (cubic_ratio u) j.cube (abs_nonneg _) (by positivity)
  unfold poleClockRate clockCost
  dsimp only
  refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos u.kpos,abs_of_pos j.gap,abs_mul,abs_mul,abs_of_pos u.kpos,
    abs_of_nonneg (sq_nonneg (q.pole-s)),abs_mul (q.c/q.k^2)]
  have h₄ := mul_le_mul_of_nonneg_left j.mean
    (show 0 ≤ 2*q.k*(q.pole-s)*|q.Z s| from by have := u.kpos; have := j.gap; positivity)
  have h₅ := mul_le_mul_of_nonneg_right j.small
    (show 0 ≤ q.k*(q.pole-s)*|forcingTail q s| from by have := u.kpos; have := j.gap; positivity)
  linarith only [h₁,h₂,h₃,h₄,h₅]

end FoldExit.Inner
