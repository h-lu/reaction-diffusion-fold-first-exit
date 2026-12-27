module

public import Solution.Kernel.FutureLimit

public section

/-! # A normalized impulse on a growing time interval -/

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

lemma truncated_limit (hy : Tendsto y atTop atTop)
    (hc : ∀ᶠ i in atTop, Continuous (F i))
    (hb : ∀ᶠ i in atTop, ∀ r ∈ Icc 0 (y i), ‖F i r‖ ≤ Real.exp (-2*r)*C)
    (ht : ∀ r > (0:ℝ), Tendsto (fun i => F i r) atTop (𝓝 (f r))) :
    IntegrableOn f (Ioi 0) ∧
      Tendsto (fun i => ∫ r in (0:ℝ)..y i, F i r) atTop (𝓝 (∫ r in Ioi (0:ℝ), f r)) := by
  let Z := fun i => (Iic (y i)).indicator (F i)
  let R := fun r : ℝ => Real.exp (-2*r)*max C 0
  have hi : IntegrableOn R (Ioi 0) := (Sampling.exp_envelope _).mono_set Ioi_subset_Ici_self
  have hm : ∀ᶠ i in atTop, AEStronglyMeasurable (Z i) (volume.restrict (Ioi (0:ℝ))) :=
    hc.mono fun i h => h.aestronglyMeasurable.indicator measurableSet_Iic
  have hl : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), Tendsto (fun i => Z i r) atTop (𝓝 (f r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (ht r hr).congr' ((hy.eventually (eventually_ge_atTop r)).mono fun i h =>
      (indicator_of_mem (show r ∈ Iic (y i) from h) (F i)).symm)
  constructor
  · obtain ⟨n,hn⟩ := eventually_atTop.1 hm
    have hn' : Tendsto (fun i : ℕ => n+i) atTop atTop :=
      tendsto_atTop_mono (fun i => Nat.le_add_left _ _) tendsto_id
    refine hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun i => hn (n+i) (Nat.le_add_right _ _)) (hl.mono fun _ h => h.comp hn')) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    apply le_of_tendsto (ht r hr).norm
    filter_upwards [hb,hy.eventually (eventually_ge_atTop r)] with i h hi
    exact (h r ⟨hr.le,hi⟩).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le)
  refine (tendsto_integral_filter_of_dominated_convergence R hm ?_ hi hl).congr' ?_
  swap
  · filter_upwards [hy.eventually (eventually_ge_atTop 0)] with i hi
    unfold Z
    rw [setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic,intervalIntegral.integral_of_le hi]
  filter_upwards [hb] with i h
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  unfold Z
  by_cases h' : r ≤ y i
  · rw [indicator_of_mem (show r ∈ Iic (y i) from h')]
    exact (h r ⟨hr.le,h'⟩).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le)
  rw [indicator_of_notMem (show r ∉ Iic (y i) from h'),norm_zero]
  exact mul_nonneg (Real.exp_pos _).le (le_max_right _ _)

end FoldExit.Kernel
