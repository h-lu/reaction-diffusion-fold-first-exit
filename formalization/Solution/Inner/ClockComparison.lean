module

public import Solution.Inner.RegularTime

@[expose] public section

/-! # Comparison with the prescribed scalar pole constant -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {k ν₀ c m d b χ K e a s t r L C : ℝ} {q : ScalarData}
variable {x y z v P D N A T : ℝ}

def inverseClock (q : ScalarData) (s : ℝ) :=
  -q.Z s/deriv q.W s+q.c/q.k^2*Real.log (q.W s)

def ScalarData.poleLimit (q : ScalarData) (A : ℝ) :=
  Tendsto (inverseClock q) (𝓝[<] q.pole) (𝓝 A)

lemma pole_limit (u : q.bounded K) : ∃ A, q.poleLimit A :=
  (scalar_polePart_exists (c := q.c) (mixed := q.m) (aPsi := q.d) (pval := q.b)
    (χ := q.χ) u.kpos u.npos).exists

lemma EndpointJet.compare (j : EndpointJet q s L) (u : q.bounded K) :
    let r := q.pole-s
    poleClock q s-inverseClock q s =
      -q.k*r^2*q.Z s*((q.k*r^2*deriv q.W s-1)/(q.k*r^2*deriv q.W s)) -
        q.c/q.k^2*Real.log (q.k*r*q.W s) := by
  intro r
  have hr : 0 < r := j.gap
  have hk := u.kpos
  have h₁ : 0 < q.k*r*q.W s := (by norm_num : (0:ℝ) < 1/2).trans_le (ratio_half j.mean j.half).1
  have h₂ : 0 < q.k*r^2*deriv q.W s :=
    (by norm_num : (0:ℝ) < 1/2).trans_le (ratio_half j.slope j.half).1
  have hw := pos_of_mul_pos_right h₁ (mul_pos hk hr).le
  have hd := pos_of_mul_pos_right h₂ (mul_pos hk (sq_pos_of_pos hr)).le
  rw [Real.log_mul (mul_pos hk hr).ne' hw.ne']
  unfold poleClock inverseClock
  change -q.k*r^2*q.Z s - q.c/q.k^2*Real.log (q.k*r) - _ = _
  field_simp
  ring

def clockError (K C L : ℝ) := K*weightedZCost K C*(4*L)+16*K*(2*L)

lemma EndpointJet.error (j : EndpointJet q s L) (u : q.bounded K) (p : PoleControl q C) :
    |poleClock q s-inverseClock q s| ≤ clockError K C L*(q.pole-s) := by
  let r := q.pole-s
  have hr : 0 < r := j.gap
  have hk := u.pos
  have hl := j.pos
  have hz := p.z_weight u j.span
  have hf := abs_ratio j.slope (show 1/4 ≤ q.k*r^2*deriv q.W s by
    linarith only [(ratio_half j.slope j.half).1])
  have h₁ := mul_le_mul (mul_le_mul u.fold.2 hz (mul_nonneg (pow_nonneg hr.le _)
    (abs_nonneg _)) hk.le) (le_refl (4*L)) (by positivity)
    (mul_nonneg hk.le ((abs_nonneg _).trans (by rw [abs_mul,abs_of_pos (pow_pos j.gap 3)]; exact hz :
      |(q.pole-s)^3*q.Z s| ≤ weightedZCost K C)))
  have h₂ := mul_le_mul (cubic_ratio u) (ratio_log j.mean j.half) (abs_nonneg _) (by positivity)
  rw [j.compare u]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos u.kpos,
    abs_of_nonneg (sq_nonneg (q.pole-s)),abs_mul (q.c/q.k^2)]
  have h₃ := mul_le_mul_of_nonneg_left hf (show 0 ≤ q.k*(q.pole-s)^2*|q.Z s| by
    have := u.kpos; positivity)
  have h₄ := mul_le_mul_of_nonneg_right h₁ j.gap.le
  have h₅ := mul_le_mul_of_nonneg_left j.small (show 0 ≤ 16*K*(2*L)*(q.pole-s) by
    have := j.gap; positivity)
  unfold clockError
  linarith only [h₂,h₃,h₄,h₅]

end FoldExit.Inner
