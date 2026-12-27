module

public import Solution.Inner.LeftRange

public section

/-! # Scalar comparison for a time-dependent dissipative equation -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ} {q : ScalarData}

lemma scalar_decay (hst : s ≤ t) (hC : 0 ≤ C) (hu : ContinuousOn u (Icc s t))
    (hd : ∀ y ∈ Ioc s t, ∃ b f, HasDerivAt u (b*u y+f) y ∧ b ≤ -1 ∧ |f| ≤ C) :
    |u t| ≤ Real.exp (-1*(t-s))*|u s|+C := by
  have h := moving_barrier (q := fun _ => (0:ℝ)) hst one_pos hC le_rfl hu continuousOn_const
    (fun _ _ => Eventually.of_forall fun _ => by simp) (by
      intro y hy
      obtain ⟨b,f,h₁,h₂,h₃⟩ := hd y hy
      refine ⟨_,h₁.hasDerivWithinAt,?_⟩
      rw [sub_zero,Real.norm_eq_abs,sq_abs,Real.inner_apply]
      have hf : f*u y ≤ C*|u y| := (le_abs_self (f*u y)).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right h₃ (abs_nonneg _))
      linarith only [hf,mul_le_mul_of_nonneg_right h₂ (sq_nonneg (u y))])
  simpa only [sub_zero,Real.norm_eq_abs,add_zero,div_one] using h

lemma Comparison.left_forcing (h : Comparison q e a K t u δ) (l : LeftRange a K)
    (hs : s ∈ Icc (-length a) t) (hs' : s ≤ -64)
    (hd : |u s-q.W s| ≤ 1) (hv : δ s ≤ 1) :
    |η e*(q.rhs e s+q.discrepancy e u s)| ≤ leftForce K*a^24 := by
  have p := h.powers
  have hp := p.pos
  have hz : s ∈ Icc (-length a) (-64) := ⟨hs.1,hs'⟩
  obtain ⟨hw,hx,_,_,hr⟩ := p.left_data h.coeff hz
  have H := h.mean s hs (l.log_ok p h.coeff hz) hv 1 (Or.inl rfl)
  have H' := H.trans (mul_le_mul_of_nonneg_left
    (coarse_remainder p hx hd hv hw) h.coeff.pos.le)
  rw [abs_mul,abs_of_pos (eta_positive p.eps),p.eta]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hr H'))
    (pow_nonneg hp.le 32)).trans_eq (by unfold leftForce; field_simp; ring)

end FoldExit.Inner
