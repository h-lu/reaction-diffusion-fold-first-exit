module

public import Solution.Incoming.LagBarrier
public import Mathlib.Analysis.InnerProductSpace.Calculus

public section

/-! # Dissipative comparison with a moving, only Lipschitz reference

At a first crossing, freeze the reference at the putative contact time.
Its local left modulus adds to the source bound. No differentiability
theorem for Lipschitz paths in an infinite-dimensional space is needed.
-/

noncomputable section
open Set Filter Topology
namespace FoldExit.Incoming

variable {s t x A L γ : ℝ}

lemma left_contact {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivWithinAt f a (Iic x) x) (hg : HasDerivWithinAt g b (Iic x) x)
    (he : f x = g x) (h : ∀ᶠ y in 𝓝[<] x, f y ≤ g y + L*(x-y)) :
    b-L ≤ a := by
  have hd := (hf.sub hg).add (((hasDerivAt_id' x).sub_const x).const_mul L).hasDerivWithinAt
  have hl := hasDerivWithinAt_iff_tendsto_slope.mp hd
  rw [Iic_sdiff_right] at hl
  have h0 : 0 ≤ a-b+L*1 := by
    refine ge_of_tendsto hl ?_
    filter_upwards [self_mem_nhdsWithin,h] with y hy hh
    rw [slope_def_field]
    refine div_nonneg_of_nonpos ?_ (sub_nonpos.mpr (le_of_lt hy))
    simp only [he,sub_self,mul_zero,add_zero,Pi.sub_apply,Pi.add_apply]
    linarith only [hh]
  linarith only [h0]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u q : ℝ → H}

lemma norm_left_derivative {d : H} (hu : HasDerivWithinAt u d (Iic x) x)
    (hq : 0 < ‖u x‖) :
    HasDerivWithinAt (fun y => ‖u y‖) (inner ℝ d (u x) / ‖u x‖) (Iic x) x := by
  have hd := hu.norm_sq.sqrt (show (‖u x‖)^2 ≠ 0 by positivity)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hd
  exact hd.congr_deriv (by field_simp; exact real_inner_comm _ _)

theorem moving_barrier (hst : s ≤ t) (hγ : 0 < γ) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hu : ContinuousOn u (Icc s t)) (hq : ContinuousOn q (Icc s t))
    (hl : ∀ x ∈ Ioc s t, ∀ᶠ y in 𝓝[<] x, ‖q y - q x‖ ≤ L * (x-y))
    (hd : ∀ x ∈ Ioc s t, ∃ d, HasDerivWithinAt u d (Iic x) x ∧
      inner ℝ d (u x-q x) ≤ -γ * ‖u x-q x‖^2 + A*‖u x-q x‖) :
    ‖u t-q t‖ ≤ Real.exp (-γ*(t-s))*‖u s-q s‖ + (A+L)/γ := by
  let f := fun y => Real.exp (-γ*(y-s))*‖u s-q s‖
  let w := fun y => ‖u y-q y‖ - f y
  have hw : ContinuousOn w (Icc s t) := (hu.sub hq).norm.sub (by unfold f; fun_prop)
  by_contra! h
  obtain ⟨B,hB,ht⟩ := exists_between (show (A+L)/γ < w t from
    lt_sub_iff_add_lt'.mpr h)
  have hB' : 0 < B := (div_nonneg (add_nonneg hA hL) hγ.le).trans_lt hB
  have hs : w s < B := by simpa [w,f] using hB'
  obtain ⟨x,hx,he,hp⟩ := first_level hst hw hs ht.le
  have heq : ‖u x-q x‖ = f x + B := sub_eq_iff_eq_add'.mp he
  have hx' : 0 < ‖u x-q x‖ := heq.symm ▸ add_pos_of_nonneg_of_pos
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hB'
  obtain ⟨d,hdu,hforce⟩ := hd x hx
  have h₁ := norm_left_derivative (hdu.sub_const (q x)) hx'
  have h₂ : HasDerivAt (fun y => f y + B) (-γ * f x) x := by
    have ha := (((((hasDerivAt_id' x).sub_const s).const_mul (-γ)).exp).mul_const
      ‖u s-q s‖).add_const B
    exact ha.congr_deriv (by dsimp only [f]; ring)
  have h₃ : -γ * f x-L ≤ inner ℝ d (u x-q x) / ‖u x-q x‖ := by
    refine left_contact h₁ h₂.hasDerivWithinAt heq ?_
    filter_upwards [Ioo_mem_nhdsLT hx.1,hl x hx] with y hy hq'
    have hw' : ‖u y-q y‖ < f y+B := sub_lt_iff_lt_add'.mp (hp y ⟨hy.1.le,hy.2⟩)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (q y) _).trans (add_le_add hw'.le hq')
  have h₄ := ((le_div_iff₀ hx').mp h₃).trans hforce
  have h₅ := mul_lt_mul_of_pos_right ((div_lt_iff₀ hγ).mp hB) hx'
  linarith only [h₄,h₅,congrArg (fun a => γ*a*‖u x-q x‖) heq]

end FoldExit.Incoming
