module

public import Solution.Analytic.AnalyticReaction
public import Solution.Inner.NormalEnergy
public import Solution.Incoming.MovingBarrier

public section

/-! # A maximum principle in the graph coordinate -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Analytic
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
variable {p : Model} {n k j l : ℕ} {r t s a b c R M A C L K : ℝ} {u v w y : X}
variable {g : Chart} {gp : GraphParams p} {fc : FoldChartParams p} {B : Box}
  {α β D Y : ℝ} {f d : ℝ → X} {o : ℝ → ℝ}

lemma at_maximum {g : ℝ → ℝ} (hx : s ∈ Icc α β) (h : IsMaxOn g (Icc α β) s)
    (hd : HasDerivAt g D s) (hl : s = α → c ≤ 0) (hu : s = β → 0 ≤ c) : 0 ≤ c*D := by
  rcases lt_trichotomy 0 c with hc|hc|hc
  · have hs : α < s := hx.1.lt_of_ne fun he => hc.not_ge (hl he.symm)
    have he := left_contact (L := 0) hd.hasDerivWithinAt
      (hasDerivAt_const s (g s)).hasDerivWithinAt rfl (by
        filter_upwards [Ioo_mem_nhdsLT hs] with t ht
        simpa using (show g t ≤ g s from h ⟨ht.1.le,ht.2.le.trans hx.2⟩))
    exact mul_nonneg hc.le (by simpa using he)
  · rw [← hc,zero_mul]
  have hs : s < β := hx.2.lt_of_ne fun he => hc.not_ge (hu he)
  have hd' : HasDerivAt (fun t => g (-t)) (D*(-1)) (-s) := by
    have hi : HasDerivAt g D (- -s) := by simpa
    exact hi.comp (-s) (hasDerivAt_id' (-s)).neg
  have he := left_contact (L := 0) hd'.hasDerivWithinAt
    (hasDerivAt_const (-s) (g (- -s))).hasDerivWithinAt rfl (by
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_neg hs)] with t ht
      simpa using (show g (-t) ≤ g s from h
        ⟨hx.1.trans (by linarith only [ht.2]),by linarith only [ht.1]⟩))
  exact mul_nonneg_of_nonpos_of_nonpos hc.le (by linarith only [he])

lemma max_energy (hab : α ≤ β) (ho : o α ≤ 0) (ho' : 0 ≤ o β)
    (hf : ∀ a ∈ Icc α β, HasDerivAt f (d a) a) :
    ∃ a ∈ Icc α β, (∀ b ∈ Icc α β, ‖f b‖ ≤ ‖f a‖) ∧
      0 ≤ inner ℝ (o a • d a) (f a) := by
  have hc : ContinuousOn f (Icc α β) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc.norm
  have hh : IsMaxOn (fun x => ‖f x‖^2) (Icc α β) a :=
    fun b hb => pow_le_pow_left₀ (norm_nonneg _) (hm hb) _
  refine ⟨a,ha,fun _ hb => hm hb,?_⟩
  have ht := at_maximum (c := o a) ha hh (hf a ha).norm_sq
    (fun he => he.symm ▸ ho) (fun he => he.symm ▸ ho')
  rw [real_inner_smul_left,real_inner_comm]
  linarith only [ht]

lemma maximum_damping (hL : 0 < p.L) (hab : α ≤ β) (ho : o α ≤ 0) (ho' : 0 ≤ o β)
    (hf : ∀ a ∈ Icc α β, HasDerivAt f (d a) a)
    (hz : ∀ a ∈ Icc α β, avg (f a) = 0)
    (he : ∀ a ∈ Icc α β, ∃ y, lap p (f a) (o a • d a-y) ∧ ‖y‖ ≤ μ p 1/2*‖f a‖+C)
    (hc : 0 ≤ C) : ∀ a ∈ Icc α β, ‖f a‖ ≤ 2*C/μ p 1 := by
  obtain ⟨b,hb,hm,hd⟩ := max_energy hab ho ho' hf
  obtain ⟨y,hl,hy⟩ := he b hb
  have ht := Inner.lap_dissipative (hz b hb) hl
  rw [inner_sub_left] at ht
  have hp := mu_pos hL one_pos
  intro a ha
  refine (hm a ha).trans ?_
  rcases (norm_nonneg (f b)).eq_or_lt with h|h
  · rw [← h]; positivity
  rw [le_div_iff₀ hp]
  apply le_of_mul_le_mul_right _ h
  linarith only [ht,hd,((le_abs_self _).trans (abs_real_inner_le_norm y (f b))).trans
    (mul_le_mul_of_nonneg_right hy h.le)]

end FoldExit.Analytic
