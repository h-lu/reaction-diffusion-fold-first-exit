module

public import Solution.Accuracy.Divergence

@[expose] public section

/-! # Criteria for a scale comparable to a negative integral power -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Accuracy
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
variable {p : Model} {B : Box} {m : Family} {o : Obs} {d i j k n : ℕ}
    {C c E ε s t : ℝ} {a b e τ : ℕ → ℝ} {N : ℕ → ℕ}
    {f g : ℕ → Input → ℝ} {K : Set Input} {x : Input}
variable {P P' : ℕ → ℝ} {L γ α : ℝ}

def aboveZero (a : ℕ → ℝ) := ∃ c > (0:ℝ), ∀ᶠ i in atTop, c ≤ a i
def belowConstant (a : ℕ → ℝ) := ∃ C > (0:ℝ), ∀ᶠ i in atTop, a i ≤ C

structure PowerTest (P a : ℕ → ℝ) (n : ℕ) (c C : ℝ) : Prop where
  power : 0 < n
  lower : 0 < c
  upper : 0 < C
  bounds : ∀ᶠ i in atTop, 0 < P i ∧ 0 < a i ∧ c ≤ a i*P i^n ∧ a i*P i^n ≤ C

lemma PowerTest.zero (h : PowerTest P a n c C) :
    Tendsto a atTop (𝓝 0) ↔ Tendsto P atTop atTop := by
  constructor
  · intro ha
    rw [tendsto_atTop]
    intro b
    let r := max b 1
    have hr : 0 < r := zero_lt_one.trans_le (le_max_right _ _)
    have ht := (ha.mul_const (r^n))
    rw [zero_mul] at ht
    filter_upwards [h.bounds,ht.eventually (gt_mem_nhds h.lower)] with i hi hi'
    by_contra! hb
    have hp : P i ≤ r := hb.le.trans (le_max_left _ _)
    exact hi'.not_ge (hi.2.2.1.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi.1.le hp _) hi.2.1.le))
  intro hp
  have hh := (tendsto_pow_atTop (α:=ℝ) h.power.ne').comp hp
  rw [Metric.tendsto_nhds]
  intro b hb
  filter_upwards [h.bounds,hh.eventually (eventually_gt_atTop (C/b))] with i hi hi'
  rw [Real.dist_eq,sub_zero,abs_of_pos hi.2.1]
  apply lt_of_mul_lt_mul_right _ (pow_pos hi.1 n).le
  exact hi.2.2.2.trans_lt ((div_lt_iff₀' hb).mp hi')

lemma PowerTest.bounded (h : PowerTest P a n c C) :
    belowConstant a ↔ aboveZero P := by
  constructor
  · rintro ⟨L,hL,hb⟩
    refine ⟨min 1 (c/L),lt_min one_pos (div_pos h.lower hL),?_⟩
    filter_upwards [h.bounds,hb] with i hi hi'
    rcases le_total 1 (P i) with hp|hp
    · exact (min_le_left _ _).trans hp
    apply (min_le_right _ _).trans
    rw [div_le_iff₀' hL]
    exact hi.2.2.1.trans (mul_le_mul hi' (pow_le_of_le_one hi.1.le hp h.power.ne')
      (pow_pos hi.1 _).le hL.le)
  rintro ⟨L,hL,hb⟩
  refine ⟨C/L^n,div_pos h.upper (pow_pos hL n),?_⟩
  filter_upwards [h.bounds,hb] with i hi hi'
  rw [le_div_iff₀ (pow_pos hL n)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hi' _) hi.2.1.le).trans hi.2.2.2

end FoldExit.Accuracy
