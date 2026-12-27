module

public import Solution.Outgoing.TerminalEstimate

public section

/-! # Comparison of a forced path with the terminal integral of homogeneous solutions -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Outgoing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming MeasureTheory
variable {p : Model} {n : ℕ} {A : ℝ → X →L[ℝ] X} {s t T C l d a b K : ℝ} {u v w : X}
    {y z f g F : ℝ → X} {Y Z : ℝ → ℝ → X}

lemma ForcedPath.evolve (h : ForcedPath p n A f F l d) (H : StableFlow p n A) :
    ∃ Z : ℝ → ℝ → X, (∀ s ∈ Icc l 0, Evolves p n A s (F s) (Z s)) ∧
      ContinuousOn (fun s => Z s 0) (Icc l 0) := by
  let g := fun s => F (max l s)
  have hm : ∀ s ≤ 0, max l s ∈ Icc l (0:ℝ) :=
    fun s hs => ⟨le_max_left _ _,max_le h.start hs⟩
  have hc : ContinuousOn g (Iic 0) :=
    h.continuous.comp (f := fun s => max l s) (by fun_prop) (fun _ hs => hm _ hs)
  choose! Z hZ using fun s (hs : s ≤ 0) => H.evolve hs (h.projected _ (hm _ hs))
  have hz : ∀ s ≤ 0, Evolves p n A s (g s) (Z s) := hZ
  refine ⟨Z,?_,(H.terminal_continuous hz (fun _ hs => h.mean _ (hm _ hs)) hc).mono
    Icc_subset_Iic_self⟩
  intro s hs
  simpa only [g,max_eq_right hs.1] using hz s hs.2

lemma ForcedPath.propagate (h : ForcedPath p n A f F l d) (H : StableFlow p n A)
    (hc : ContinuousOn f (Iic 0)) (hf : ∀ s ≤ 0, avg (f s) = 0)
    (hY : ∀ s ≤ 0, Evolves p n A s (f s) (Y s))
    (hZ : ∀ s ∈ Icc l 0, Evolves p n A s (F s) (Z s)) (hs : s ∈ Ico l 0) :
    incrementBound (fun s => Z s 0) (fun s => Y s 0) (μ p 1/2) d s := by
  intro ε hε
  have hz := hZ _ (Ico_subset_Icc_self hs)
  have hy := hY _ hs.2.le
  filter_upwards [h.short_step H hc hs hz hy hε,Ioo_mem_nhdsGT hs.2] with t ht ht'
  have h₀ : t ∈ Icc l (0:ℝ) := ⟨hs.1.trans ht'.1.le,ht'.2.le⟩
  have h₁ := H.terminal_step (Ioo_subset_Icc_self ht') (hZ _ h₀) hz hy
    (h.mean _ h₀) (h.mean _ (Ico_subset_Icc_self hs)) (hf _ hs.2.le)
  exact h₁.trans ((mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans_eq (mul_assoc _ _ _).symm)

theorem ForcedPath.integral (h : ForcedPath p n A f F l d) (H : StableFlow p n A)
    (hc : ContinuousOn f (Iic 0)) (hf : ∀ s ≤ 0, avg (f s) = 0)
    (hY : ∀ s ≤ 0, Evolves p n A s (f s) (Y s)) :
    ‖F 0-(∫ t in l..(0:ℝ), Y t 0)‖ ≤
      Real.exp (μ p 1/2*l)*‖F l‖ + d/(μ p 1/2) := by
  obtain ⟨Z,hZ,hc'⟩ := h.evolve H
  have hi := terminal_integral h.start (half_pos H.gap) h.nonneg hc'
    (H.terminal_continuous hY hf hc) (fun _ hs => h.propagate H hc hf hY hZ hs)
  have he := (hZ 0 (right_mem_Icc.mpr h.start)).initial
  rw [he] at hi
  have hd := H.decay (h.mean _ (left_mem_Icc.mpr h.start))
    (hZ l (left_mem_Icc.mpr h.start)) (right_mem_Icc.mpr h.start)
  rw [zero_sub,neg_mul_neg] at hd
  rw [add_comm]
  exact (norm_le_norm_sub_add _ (Z l 0)).trans (add_le_add hi hd)

end FoldExit.Outgoing
