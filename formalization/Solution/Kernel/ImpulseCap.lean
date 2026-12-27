module

public import Solution.Kernel.ImpulseTransport

@[expose] public section

/-! # Uniform bound for the entire injected slow response -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Kernel
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Recovery MeasureTheory
variable {p : Model} {s t T a b c d L γ ε τ K C M r z : ℝ} {u v w : X}
  {U V W f g : ℝ → X} {A B D : ℝ → X →L[ℝ] X}
  {i j k : ℕ} {x y e h : ℕ → ℝ} {ξ η : ℕ → X} {α β : ℕ → ℝ → X →L[ℝ] X}
variable {F G : ℕ → ℝ → X} {a₁ b₁ : ℝ → ℝ → X →L[ℝ] X} {l : ℕ → ℝ}

structure Envelope (C : ℝ) (f : ℝ → X) : Prop where
  cont : Continuous f
  bound : ∀ x ≥ (0:ℝ), ‖f x‖ ≤ Real.exp (-2*x)*C

def cap (γ K C : ℝ) := C + (2/γ*K)*C

lemma sampled_le (ha : Stable γ A) (hb : Observer K B) (p : Model)
    (ε : ℝ) (ha' : 0 < a) (hf : Envelope C f) (hg : Envelope C g)
    (hr : r ∈ Icc 0 (a*T)) : ‖sampled p A B ε a T f g r‖ ≤ Real.exp (-2*r)*cap γ K C := by
  have hs := (div_le_iff₀' ha').mpr hr.2
  have h₁ := injected_le ha (hb.received p ε T) p (f r) hs
  have h₂ := ha.pos
  have h₃ := hb.nonneg
  unfold sampled
  refine (norm_add_le _ _).trans ((add_le_add ?_ (h₁.trans
    (mul_le_mul_of_nonneg_left (hf.bound r hr.1) (by positivity)))).trans_eq
      (show Real.exp (-2*r)*C + 2/γ*K*(Real.exp (-2*r)*C) = _ by unfold cap; ring))
  rw [propagate,heatCLM_eq_heat]
  exact (norm_heat_le p (le_max_right _ _) _).trans (hg.bound r hr.1)

lemma mixed_bound (ha : Stable γ A) (hb : Observer K B) (p : Model)
    (he : 0 < ε) (ha' : 0 < a) (hf : Envelope C f) (hg : Envelope C g)
    (hC : 0 ≤ C) (ht : 0 ≤ T) :
    ‖Deep.advance p ε (mixed p A B ε a f g) T‖ ≤ cap γ K C := by
  rw [sample_integral ha hb p he ha' ht hf.cont hg.cont]
  have hi : Continuous (fun r : ℝ => Real.exp (-2*r)*cap γ K C) := by fun_prop
  refine (intervalIntegral.norm_integral_le_of_norm_le (mul_nonneg ha'.le ht)
    (ae_of_all _ (fun r hr => sampled_le ha hb p ε ha' hf hg (Ioc_subset_Icc_self hr)))
    (hi.intervalIntegrable _ _)).trans ?_
  rw [intervalIntegral.integral_mul_const]
  have hK := hb.nonneg
  have hγ := ha.pos
  exact mul_le_of_le_one_left (by unfold cap; positivity)
    ((int_exp_neg_le (by norm_num : (0:ℝ) < 2)).trans (by norm_num))

end FoldExit.Kernel
