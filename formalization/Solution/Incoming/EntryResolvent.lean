module

public import Solution.Incoming.EnergyReaction

public section

/-! # Static comparison in the energy norm

A shifted Laplacian controls equilibrium differences in L² at the
entrance. The data can be rough because no derivative of the slow
field is taken in this comparison.
-/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE

variable {p : Model} {a b δ γ L : ℝ} {u z v w : X} {ip : IncomingParams p} {n : ℕ}

lemma energy_resolvent (p : Model) {x f : X} (hγ : 0 < γ) (h : lap p x (-f)) :
    γ * spatial p 0 x ≤ spatial p 0 (f - (-γ) • x) := by
  let y := coefficients p (f - (-γ) • x)
  rw [← coefficients_norm,← coefficients_norm]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow,norm_sq_eq_tsum,norm_sq_eq_tsum,← tsum_mul_left]
  refine ((summable_sq (coefficients p x)).mul_left (γ^2)).tsum_le_tsum ?_ (summable_sq y)
  intro j
  have hf := h j
  rw [lp.coeFn_neg,Pi.neg_apply,neg_mul,neg_inj] at hf
  have hy : y j = (μ p j + γ) * coefficients p x j := by
    dsimp only [y]
    rw [coefficients_apply,coefficients_apply,coef,coef,lp.coeFn_sub,Pi.sub_apply,
      lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,hf]
    ring
  change γ^2 * (coefficients p x j)^2 ≤ (y j)^2
  rw [hy,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγ.le
    (le_add_of_nonneg_left (mu_nonneg p j)) 2) (sq_nonneg _)

lemma ScalarDamping.shift_difference (h : ScalarDamping p a b δ γ L)
    (hu : NearField ip a δ u) (hz : NearField ip a δ z)
    (hv : NearField ip b δ v) (hw : NearField ip b δ w)
    (hp : proj n u = u) (hq : proj n z = z) :
    spatial p 0 (F p n 0 u v - F p n 0 z w - (-γ) • (u-z)) ≤
      γ/2 * spatial p 0 (u-z) + L * spatial p 0 (v-w) := by
  rw [show F p n 0 u v - F p n 0 z w - (-γ) • (u-z) =
    F p n 0 u v - F p n 0 z v - (-γ) • (u-z) + (F p n 0 z v - F p n 0 z w) by abel]
  exact (energy_triangle _ _ _).trans (add_le_add (h.shift_field hu hz hv hp hq)
    (h.fast_slow n hz hv hw))

lemma lower_equilibrium {g : Chart} {B : Box}
    (hc : chartOK p n g B) (hon : onLower p n g v) :
    proj n (g.lower v) = g.lower v ∧ lap p (g.lower v) (-F p n 0 (g.lower v) v) := by
  have h := (hc.2.2.2.2.2.2 _ hon.1 _ hon.2.1).1
  have heq := h.2.2.2.2.2
  have hs : avg (F p n 0 (g.U (g.low v) v) v) = 0 := hon.2.2.1
  rw [hs,zero_smul,zero_sub] at heq
  exact ⟨h.2.1,heq⟩

lemma ScalarDamping.lower_distance (h : ScalarDamping p a b δ γ L) {g : Chart} {B : Box}
    (hc : chartOK p n g B) (hv : NearField ip b δ v) (hw : NearField ip b δ w)
    (hu : NearField ip a δ (g.lower v)) (hz : NearField ip a δ (g.lower w))
    (hon : onLower p n g v) (hon' : onLower p n g w) :
    spatial p 0 (g.lower v - g.lower w) ≤ 2*L*spatial p 0 (v-w) / γ := by
  obtain ⟨hp,hlu⟩ := lower_equilibrium hc hon
  obtain ⟨hq,hlz⟩ := lower_equilibrium hc hon'
  have hl : lap p (g.lower v - g.lower w)
      (-(F p n 0 (g.lower v) v - F p n 0 (g.lower w) w)) := by
    intro j
    have h1 := hlu j
    have h2 := hlz j
    simp only [lp.coeFn_neg,Pi.neg_apply,lp.coeFn_sub,Pi.sub_apply] at h1 h2 ⊢
    linarith only [h1,h2]
  have he := (energy_resolvent p h.decay hl).trans (h.shift_difference hu hz hv hw hp hq)
  rw [le_div_iff₀ h.decay]
  linarith only [he]

lemma ScalarDamping.slow_distance (h : ScalarDamping p a b δ γ L) {g : Chart} {B : Box}
    (hc : chartOK p n g B) (hv : NearField ip b δ v) (hw : NearField ip b δ w)
    (hu : NearField ip a δ (g.lower v)) (hz : NearField ip a δ (g.lower w))
    (hon : onLower p n g v) (hon' : onLower p n g w) :
    spatial p 0 (FoldExit.slow p n g v - FoldExit.slow p n g w) ≤
      L * (2*L/γ + 1) * spatial p 0 (v-w) := by
  have hu' := h.lower_distance hc hv hw hu hz hon hon'
  refine (h.slow_both n hu hz hv hw).trans ?_
  rw [mul_assoc,add_mul,one_mul,div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left (add_le_add hu' le_rfl) h.bound

end FoldExit.Incoming
