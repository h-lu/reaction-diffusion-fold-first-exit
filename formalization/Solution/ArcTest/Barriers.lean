module

public import Solution.ArcTest.Envelope

@[expose] public section

/-! # An endpoint obstruction for the corrected field derivative -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.ArcTest

set_option autoImplicit false

variable {f g u v y z A V H D M P F G : ℝ → ℝ}
  {s t x a b c d k l r ε δ α β σ η : ℝ}

def boost (f : ℝ → ℝ) (x : ℝ) := (1+x)*f x - x/16

lemma boost_end (ha : f stop ≤ 1/128) : boost f stop < -(1/64:ℝ) := by
  unfold boost
  linarith only [mul_le_mul_of_nonneg_left ha (add_nonneg zero_le_one stop_pos.le),
    stop_range.1]

lemma boost_growth
    (h : ∀ x ∈ Ioo 0 stop, g x ≤ f x → ∃ a : ℝ, HasDerivAt f a x ∧
      (1/8 ≤ a ∨ 1/8 ≤ a + f x/4)) : grows (boost f) (boost g) := by
  intro x hx hl he
  have hp : 0 < 1+x := by linarith only [hx.1]
  have hu := hx.2.trans_le stop_range.2
  unfold boost at hl he
  obtain ⟨a,ha,hh⟩ := h x hx (le_of_mul_le_mul_left (by linarith only [he]) hp)
  have hn : -(1/64:ℝ) ≤ f x := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hl,hx.1]
  have hd := (((hasDerivAt_id' x).const_add 1).mul ha).sub ((hasDerivAt_id' x).div_const 16)
  refine ⟨_,?_,hd⟩
  rcases hh with hh|hh
  · linarith only [mul_le_mul_of_nonneg_left hh hp.le,hn,hx.1]
  have hc : 0 ≤ 1-(1+x)/4 := by linarith only [hu]
  linarith only [mul_le_mul_of_nonneg_left hh hp.le,mul_le_mul_of_nonneg_left hn hc,hx.1]

lemma obstruction (hz : ContinuousOn z (Ioc 0 stop)) (hy : ContinuousOn y (Ioc 0 stop))
    (h₀ : Tendsto z (𝓝[>] 0) (𝓝 0)) (he : z stop ≤ 1/128) (hend : y stop = 0)
    (hd : ∀ x ∈ Ioo 0 stop, ∃ a b k : ℝ, HasDerivAt z a x ∧ HasDerivAt y b x ∧
      k ∈ Icc (0:ℝ) (1/16) ∧ 1/8 ≤ a-k*y x ∧ 1/8 ≤ a-k*y x-(b-z x)/4) : False := by
  let w := fun x => z x - y x/4
  have hw : ContinuousOn w (Ioc 0 stop) := hz.sub (hy.div_const 4)
  have hb (f : ℝ → ℝ) (hf : ContinuousOn f (Ioc 0 stop)) : ContinuousOn (boost f) (Ioc 0 stop) :=
    ((continuousOn_const.add continuousOn_id).mul hf).sub (continuousOn_id.div_const 16)
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h₁ : Tendsto (boost z) (𝓝[>] 0) (𝓝 0) := by
    unfold boost
    simpa only [mul_zero,zero_div,sub_zero] using
      (((ht.const_add 1).mul h₀).sub (ht.div_const 16))
  have h₂ : w stop ≤ 1/128 := by simpa only [w,hend,zero_div,sub_zero] using he
  refine incompatible (hb z hz) (hb w hw) h₁ (boost_end he) (boost_end h₂)
    (boost_growth ?_) (boost_growth ?_)
  · intro x hx hh
    obtain ⟨a,b,k,ha,_,hk,hf,_⟩ := hd x hx
    have hp : 0 ≤ y x := by unfold w at hh; linarith only [hh]
    exact ⟨a,ha,Or.inl (by linarith only [hf,mul_nonneg hk.1 hp])⟩
  intro x hx hh
  obtain ⟨a,b,k,ha,hb,hk,_,hg⟩ := hd x hx
  unfold w at hh ⊢
  have hn : y x ≤ 0 := by linarith only [hh]
  exact ⟨_,ha.sub (hb.div_const 4),Or.inr
    (by linarith only [hg,mul_le_mul_of_nonpos_right hk.2 hn])⟩

end FoldExit.ArcTest
