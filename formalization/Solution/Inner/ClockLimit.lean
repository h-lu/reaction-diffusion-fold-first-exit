module

public import Solution.Inner.ClockComparison

@[expose] public section

/-! # Uniform convergence rate to the Airy time constant -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {k ν₀ c m d b χ K e a s t r L C : ℝ} {q : ScalarData}
variable {x y z v P D N A T : ℝ}

lemma JetRange.between (h : JetRange K C L D) (u : q.bounded K) (p : PoleControl q C)
    (hs : q.pole-s ∈ Ioc 0 D) (ht : t ∈ Ico s q.pole) :
    |poleClock q t-poleClock q s| ≤ clockCost K C L*(t-s) := by
  let B := clockCost K C L
  have hf : ContinuousOn (poleClock q) (Icc s t) := fun x hx =>
    (clock_deriv u (hx.2.trans_lt ht.2)).continuousAt.continuousWithinAt
  have hg : ContinuousOn (fun x => B*x) (Icc s t) := continuousOn_const.mul continuousOn_id
  have hv : ∀ x ∈ Ioo s t, |poleClockRate q x| ≤ B := by
    intro x hx
    exact (h q u p x ⟨sub_pos.mpr (hx.2.trans ht.2),
      (sub_le_sub_left hx.1.le _).trans hs.2⟩).rate u p
  exact (abs_majorant ht.1 hf hg (fun y hy => ⟨_,_,clock_deriv u (hy.2.trans ht.2),
    (hasDerivAt_id' y).const_mul B,by rw [mul_one]; exact hv y hy⟩)).trans_eq
    (by rw [mul_sub])

lemma JetRange.time (h : JetRange K C L D) (u : q.bounded K) (p : PoleControl q C)
    (hs : q.pole-s ∈ Ioc 0 D) (hc : q.poleLimit A) :
    |poleClock q s-A| ≤ clockCost K C L*(q.pole-s) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] q.pole) (𝓝 q.pole) := nhdsWithin_le_nhds
  have hl := ((ht.sub_const s).const_mul (clockCost K C L)).add
    ((ht.const_sub q.pole).const_mul (clockError K C L))
  rw [sub_self,mul_zero,add_zero] at hl
  have hf : Tendsto (inverseClock q) (𝓝[<] q.pole) (𝓝 A) := hc
  refine le_of_tendsto_of_tendsto (hf.const_sub (poleClock q s)).abs hl ?_
  filter_upwards [Ioo_mem_nhdsLT (sub_pos.mp hs.1)] with t ht'
  have hm := h.between u p hs (show t ∈ Ico s q.pole from ⟨ht'.1.le,ht'.2⟩)
  have hj := h q u p t ⟨sub_pos.mpr ht'.2,(sub_le_sub_left ht'.1.le _).trans hs.2⟩
  rw [abs_sub_comm] at hm
  exact (abs_sub_le _ (poleClock q t) _).trans (add_le_add hm (hj.error u p))

lemma log_fold (u : q.bounded K) : |Real.log q.k| ≤ K+4 := by
  have h₁ := Real.log_le_sub_one_of_pos (inv_pos.mpr u.kpos)
  rw [Real.log_inv] at h₁
  have h₂ : q.k⁻¹ ≤ 4 := (inv_le_iff_one_le_mul₀ u.kpos).mpr (by linarith only [u.fold.1])
  exact abs_le.mpr ⟨by linarith only [h₁,h₂,u.one],
    by linarith only [Real.log_le_sub_one_of_pos u.kpos,u.fold.2]⟩

def poleConstantBound (K C L D : ℝ) :=
  K*(weightedZCost K C/D)+16*K*(K+4+|Real.log D|)+clockCost K C L*D

lemma JetRange.constant (h : JetRange K C L D) (hd : 0 < D) (u : q.bounded K)
    (p : PoleControl q C) (hc : q.poleLimit A) : |A| ≤ poleConstantBound K C L D := by
  let s := q.pole-D
  have he : q.pole-s = D := by unfold s; ring
  have hs : q.pole-s ∈ Ioc 0 D := he.symm ▸ (show D ∈ Ioc 0 D from ⟨hd,le_rfl⟩)
  have hf := h.time u p hs hc
  have hz := p.z_weight u (h q u p s hs).span
  rw [he,abs_sub_comm] at hf
  rw [he] at hz
  have hu : D^2*|q.Z s| ≤ weightedZCost K C/D := (le_div_iff₀ hd).mpr
    ((le_of_eq (by ring)).trans hz)
  have h₁ := mul_le_mul u.fold.2 hu (mul_nonneg (sq_nonneg _) (abs_nonneg _)) u.pos.le
  have hv : |Real.log (q.k*D)| ≤ K+4+|Real.log D| := by
    rw [Real.log_mul u.kpos.ne' hd.ne']
    exact (abs_add_le _ _).trans (add_le_add (log_fold u) le_rfl)
  have h₂ := mul_le_mul (cubic_ratio u) hv (abs_nonneg _) (by have := u.pos; positivity)
  have ht := abs_sub_abs_le_abs_sub A (poleClock q s)
  have hg : |poleClock q s| ≤ K*(weightedZCost K C/D)+16*K*(K+4+|Real.log D|) := by
    rw [poleClock,he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos u.kpos,abs_of_nonneg (sq_nonneg D),
      abs_mul (q.c/q.k^2),mul_assoc]
    exact add_le_add h₁ h₂
  unfold poleConstantBound
  linarith only [ht,hg,hf]

end FoldExit.Inner
