module

public import Solution.Inner.TimeEvaluation

public section

/-! # Combining the growth of lower derivatives with the history weight -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {x : E} {f : E → F} {g : F → G} {B C : ℝ}

lemma exp_weight {α β t : ℝ} (ha : 0 ≤ α) (hab : k*α ≤ β) (ht : t ≤ 0) :
    1 ≤ Real.exp (-α*t) ∧ 1 ≤ Real.exp (-β*t) ∧
      (Real.exp (-α*t))^k ≤ Real.exp (-β*t) := by
  have h₁ : 0 ≤ β := (by positivity : 0 ≤ k*α).trans hab
  refine ⟨Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ha) ht),
    Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr h₁) ht),?_⟩
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonpos_right hab ht])

lemma top_balance {r s L U V : ℝ} (hs : 1 ≤ s) (hr : r^k ≤ s)
    (hL : 0 ≤ L) (hc : 0 ≤ C) (hb : 0 ≤ B) (h : U ≤ s*V) :
    L*U + C + chains k * (C*(r*B)^k) ≤ s * (L*V + C + chains k*(C*B^k)) := by
  have hh := chains_nonneg k
  rw [mul_pow]
  calc
    _ ≤ L*(s*V) + s*C + chains k * (C*(s*B^k)) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left h hL)
        (le_mul_of_one_le_left hc hs))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hr (by positivity)) hc) hh)
    _ = _ := by ring

lemma field_nonlinear {α β L : ℝ} {W U : E → Hist F} {N : F × E → G}
    (hk : 0 < k) (ha : 0 ≤ α) (hab : k*α ≤ β) (t : Iic (0:ℝ))
    (hw : ContDiffAt ℝ k W x) (hu : ContDiffAt ℝ k U x)
    (he : fieldAt α W t =ᶠ[𝓝 x] fieldAt β U t)
    (hn : ContDiffAt ℝ k N (fieldAt α W t x,x))
    (hb : 1 ≤ B) (hc : 0 ≤ C) (hL : 0 ≤ L)
    (hi : ∀ j : ℕ, 0 < j → j < k → ‖iteratedFDeriv ℝ j W x‖ ≤ B)
    (ho : ∀ j : ℕ, 0 < j → j ≤ k → ‖iteratedFDeriv ℝ j N (fieldAt α W t x,x)‖ ≤ C)
    (hl : ∀ z, ‖fderiv ℝ N (fieldAt α W t x,x) (z,0)‖ ≤ L*‖z‖) :
    ‖iteratedFDeriv ℝ k (fun y => N (fieldAt α W t y,y)) x‖ ≤
      Real.exp (-β*t.val) * (L*‖iteratedFDeriv ℝ k U x‖ + C + chains k*(C*B^k)) := by
  obtain ⟨hr,hs,hk'⟩ := exp_weight ha hab t.property
  have hb' := one_le_mul_of_one_le_of_one_le hr hb
  refine (nonlinear_bound hk (fieldAt_smooth hw α t) hn hb' hc
    (fun j hj hj' => (fieldAt_bound hw α t j hj'.le).trans
      (mul_le_mul_of_nonneg_left (hi _ hj hj') (Real.exp_pos _).le))
    ho hL hl).trans (top_balance hs hk' hL hc (zero_le_one.trans hb) ?_)
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
  exact fieldAt_bound hu β t k le_rfl

end FoldExit.Inner
