module

public import Solution.Correction.ShiftVariation

@[expose] public section

/-! # A backward comparison for scalar functions with left derivatives -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Remaining
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}

lemma backward (hst : s ≤ T) (hc : ContinuousOn F (Icc s T))
    (hd : ∀ t ∈ Ioo s T, ∃ d, HasDerivWithinAt F d (Iic t) t ∧ d < 0) : F T ≤ F s := by
  rcases hst.eq_or_lt with rfl|hs
  · exact le_rfl
  have hh : Tendsto F (𝓝[<] T) (𝓝 (F T)) :=
    (hc T (right_mem_Icc.mpr hs.le)).mono_left (nhdsWithin_le_of_mem
      (mem_of_superset (Ioo_mem_nhdsLT hs) Ioo_subset_Icc_self))
  apply le_of_tendsto hh
  filter_upwards [Ioo_mem_nhdsLT hs] with t ht
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.1.le)
    (hc.mono (Icc_subset_Icc_right ht.2.le))
  have he := hm (right_mem_Icc.mpr ht.1.le)
  rcases hy.1.eq_or_lt with eq|hl
  · rwa [← eq] at he
  obtain ⟨d,hf,hn⟩ := hd y ⟨hl,hy.2.trans_lt ht.2⟩
  have hp := left_contact (L := 0) hf (hasDerivAt_const y (F y)).hasDerivWithinAt rfl (by
    filter_upwards [Ioo_mem_nhdsLT hl] with z hz
    rw [zero_mul,add_zero]
    exact hm ⟨hz.1.le,hz.2.le.trans hy.2⟩)
  linarith only [hp,hn]

def weight (K T t : ℝ) := Real.exp (K*Real.sqrt (T-t))

lemma weight_cont (K T : ℝ) : Continuous (weight K T) := by unfold weight; fun_prop
lemma weight_pos (K T t : ℝ) : 0 < weight K T t := Real.exp_pos _
lemma weight_one (hk : 0 ≤ K) (T t : ℝ) : 1 ≤ weight K T t :=
  Real.one_le_exp_iff.mpr (mul_nonneg hk (Real.sqrt_nonneg _))

lemma weight_anti (hk : 0 ≤ K) (T : ℝ) (hst : s ≤ t) :
    weight K T t ≤ weight K T s :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (sub_le_sub_left hst T)) hk)

lemma weight_deriv (ht : t < T) (K : ℝ) :
    HasDerivAt (weight K T) (-(K*weight K T t)/(2*Real.sqrt (T-t))) t := by
  have hp := Real.sqrt_pos.mpr (sub_pos.mpr ht)
  have h1 := ((hasDerivAt_id' t).const_sub T).sqrt (sub_pos.mpr ht).ne'
  refine ((h1.const_mul K).exp).congr_deriv ?_
  unfold weight
  field_simp

lemma backward_abs (hst : s ≤ T) (hc : ContinuousOn F (Icc s T))
    (hw : ContinuousOn W (Icc s T))
    (hd : ∀ t ∈ Ioo s T, ∃ d e, HasDerivWithinAt F d (Iic t) t ∧
      HasDerivWithinAt W e (Iic t) t ∧ |d| < -e) :
    |F s| ≤ |F T| + (W s-W T) := by
  have hp : F T+W T ≤ F s+W s := by
    refine backward hst (hc.add hw) ?_
    intro t ht
    obtain ⟨d,e,hf,he,hh⟩ := hd t ht
    exact ⟨_,hf.add he,by linarith only [(abs_lt.mp hh).2]⟩
  have hn : -F T+W T ≤ -F s+W s := by
    refine backward hst (hc.neg.add hw) ?_
    intro t ht
    obtain ⟨d,e,hf,he,hh⟩ := hd t ht
    exact ⟨_,hf.neg.add he,by linarith only [(abs_lt.mp hh).1]⟩
  exact abs_le.mpr ⟨by linarith only [hp,neg_le_abs (F T)],by linarith only [hn,le_abs_self (F T)]⟩

end FoldExit.Remaining
