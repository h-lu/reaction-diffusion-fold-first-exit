module

public import Solution.Estimate.Weights

public section

/-! # Uniform convergence from the actual exit to its leading term -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Estimate
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {D : Box} {n k j d : ℕ} {m : Family} {x y : Input}
    {u v w : Exit} {α β s t c C e E r K L M : ℝ} {a b : Terms} {A : Airy} {F : ℕ → Input → Exit}

lemma approx_size (a : Terms) (he : e ∈ Ioc (0:ℝ) 1) :
    size (a.approx e-a.E0) ≤ η e^2*a.bound := by
  rw [Terms.approx,add_assoc,add_assoc,add_sub_cancel_left]
  refine (triangle _ _).trans ((add_le_add (smul_le (sq_nonneg _) le_rfl _)
    ((triangle _ _).trans (add_le_add (smul_le (log_nonneg he) (Inner.eps_log he.1) _)
      (smul_le he.1.le (weight_order he).2 _)))).trans ?_)
  simp only [Terms.bound,mul_add]
  linarith only [mul_nonneg (sq_nonneg (η e)) (nonneg a.E0)]

lemma small_exit (he : e ∈ Ioc (0:ℝ) 1) (hc : 0 ≤ C) (ha : a.bound ≤ C)
    (hu : size (u-a.approx e) ≤ C*e^(17/16:ℝ)) :
    size (u-a.E0) ≤ 2*C*η e^2 := by
  have h₁ := hu.trans (mul_le_mul_of_nonneg_left ((weight_order he).1.trans (weight_order he).2) hc)
  have h₂ := (approx_size a he).trans (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
  exact (dist_triangle _ (a.approx e) _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

lemma expansion_bound (h : expansion p D m A F E) :
    ∃ C > (0:ℝ), ∀ k, ∀ x ∈ ball p D, (terms p k D m A F x).bound ≤ C ∧
      ∀ e ∈ Ioo 0 E, size (actual k m e x-(terms p k D m A F x).approx e) ≤ C*e^(17/16:ℝ) := by
  obtain ⟨_,_,C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro k x hx
  obtain ⟨_,_,_,ha,he⟩ := h k x hx
  exact ⟨ha,fun e he' => (he _ he').2⟩

theorem uniform_base (h : expansion p D m A F E) (hE : 0 < E) (hs : 0 < s) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ k, ∀ x ∈ ball p D,
      size (actual k m e x-base k D m (down p x.2)) ≤ s := by
  obtain ⟨C,hC,h⟩ := expansion_bound h
  have ht := eta_tendsto.const_mul (2*C)
  rw [mul_zero] at ht
  filter_upwards [Ioo_mem_nhdsGT hE,Ioo_mem_nhdsGT zero_lt_one,ht.eventually_le_const hs]
    with e he he' h' k x hx
  exact (small_exit ⟨he'.1,he'.2.le⟩ hC.le (h k x hx).1 ((h k x hx).2 e he)).trans h'

theorem actual_limit (h : expansion p D m A F E) (hE : 0 < E) (hx : x ∈ ball p D) (k : ℕ) :
    Tendsto (fun e => actual k m e x) (𝓝[>] (0:ℝ)) (𝓝 (base k D m (down p x.2))) := by
  rw [Metric.tendsto_nhds]
  intro s hs
  filter_upwards [uniform_base h hE (half_pos hs)] with e he
  rw [dist_eq_norm]
  exact ((norm_le _).trans (he k x hx)).trans_lt (half_lt_self hs)

end FoldExit.Estimate
