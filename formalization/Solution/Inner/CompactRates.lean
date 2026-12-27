module

public import Solution.Inner.CompactAiry

@[expose] public section

/-! # Uniform profile and logarithmic rates away from the pole -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}
variable {r x y v D F R B : ℝ}
variable {σ : ℝ}

lemma compact_profile (K C R : ℝ) (hσ : 0 < σ) :
    ∃ L ≥ (1:ℝ), ∀ q : ScalarData, q.bounded K → PoleControl q C →
      ∀ s ∈ Icc (-R) (q.pole-σ), Profile q s L := by
  suffices ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ ∀ q : ScalarData, q.bounded K → PoleControl q C →
      ∀ s ∈ Icc (-R) (q.pole-σ), Profile q s L from this.exists
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop R,
    eventually_ge_atTop (5*Real.sqrt R),eventually_ge_atTop ((4*K+2)*R^2),
    eventually_ge_atTop (leftCost K*R^2),eventually_ge_atTop radius,
    eventually_ge_atTop (C/σ),eventually_ge_atTop (compactLog σ+C),
    eventually_ge_atTop (C^2*primitiveCost K C*(1+compactLog σ)/σ^2)]
    with L h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  refine ⟨h₀,?_⟩
  intro q u p s hs
  rcases le_total s (-64) with h|h
  · exact profile_left u ⟨hs.1,h⟩ h₀ h₁ h₂ h₃ h₄
  exact profile_right u p hσ ⟨h,hs.2.trans_lt (sub_lt_self _ hσ)⟩
    (by linarith only [hs.2]) h₀ h₅ h₆ h₇ h₈

lemma Profile.slope (h : Profile q s L) (u : q.bounded K) (hs : s < q.pole) :
    |deriv q.W s| ≤ K*L^2+3*L := by
  rw [(w_deriv u hs).deriv]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos u.kpos,abs_pow]
    exact mul_le_mul u.fold.2 (pow_le_pow_left₀ (abs_nonneg _) h.mean _) (by positivity) u.pos.le
  rw [abs_mul,abs_of_pos u.npos]
  exact mul_le_mul u.drift.2 h.time (abs_nonneg _) (by norm_num)

def compactFirst (K L : ℝ) := L+6*K*(K*L^2+3*L)

lemma Profile.rates (h : Profile q s L) (u : q.bounded K) (hs : s < q.pole) (he : 1 ≤ ell e) :
    |q.logTerm e s| ≤ (4+4*L)*ell e ∧ |q.first e s| ≤ compactFirst K L*ell e := by
  have hv := zero_lt_one.trans_le he
  have hk := u.pos
  have hl := h.pos
  have h₀ := le_mul_of_one_le_right hl.le he
  constructor
  · have h₁ := abs_ratio (show |-ell e| ≤ ell e by rw [abs_neg,abs_of_pos hv])
      (by linarith only [u.fold.1] : 1/4 ≤ 2*q.k)
    exact (abs_sub _ _).trans ((add_le_add h₁ (abs_ratio (h.log.trans h₀) u.fold.1)).trans_eq
      (by ring))
  change |q.Z s-ell e*q.shift*deriv q.W s| ≤ _
  have hf := mul_le_mul (mul_le_mul_of_nonneg_left (shift_bound u) hv.le)
    (h.slope u hs) (abs_nonneg _) (by positivity)
  have hg : |ell e*q.shift*deriv q.W s| ≤ ell e*(6*K)*(K*L^2+3*L) := by
    rw [abs_mul,abs_mul,abs_of_pos hv]
    exact hf
  exact (abs_sub _ _).trans ((add_le_add (h.integral.trans h₀) hg).trans_eq
    (by unfold compactFirst; ring))

end FoldExit.Inner
