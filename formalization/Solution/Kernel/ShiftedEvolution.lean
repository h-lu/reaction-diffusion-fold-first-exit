module

public import Solution.Kernel.EvolvingLimits

public section

/-! # Scalar normalization and Duhamel formula from a shifted initial time -/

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

lemma path.scale (H : path p A u T U) (c : ℝ) :
    path p A (c • u) T (fun s => c • U s) := by
  refine ⟨congrArg (c • ·) H.1,H.2.1.const_smul c,?_⟩
  intro t ht
  obtain ⟨_,hi,he⟩ := H.2.2 t ht
  have hh : ∀ s ∈ Ioc 0 t, c • heat p (1*(t-s)) (A s (U s)) =
      heat p (1*(t-s)) (A s (c • U s)) := by
    intro s hs
    simp only [← heatCLM_eq_heat p _ (mul_nonneg zero_le_one (sub_nonneg.mpr hs.2)),map_smul]
  refine ⟨proj_zero _,?_,?_⟩
  · exact (hi.smul c).congr (fun s hs => by
      rw [uIoc_of_le ht.1] at hs
      exact hh s hs)
  dsimp only
  rw [he,smul_add,← intervalIntegral.integral_smul]
  simp only [← heatCLM_eq_heat p _ (mul_nonneg zero_le_one (sub_nonneg.mpr ht.1)),
    map_smul]
  congr 1
  exact intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => by
    rw [uIoc_of_le ht.1] at hs
    simpa only [map_smul] using hh s hs)

lemma Stable.scale (ha : Stable γ A) (p : Model) (u : X) (c : ℝ) (ht : 0 ≤ t) :
    evolution p A (c • u) t = c • evolution p A u t :=
  (evolution_spec p ha.cont _ ht).agree ((evolution_spec p ha.cont u ht).scale c) ha.cont ht
    (right_mem_Icc.mpr ht)

lemma Stable.integral (ha : Stable γ A) (p : Model) (u : X) (ht : s ≤ t) :
    applyAt p A s t u = heat p (t-s) u +
      ∫ r in s..t, heat p (t-r) (A r (applyAt p A s r u)) := by
  have hp := sub_nonneg.mpr ht
  have he := ((evolution_spec p (ha.shift s).cont u hp).2.2 _ (right_mem_Icc.mpr hp)).2.2
  simp only [one_mul,sub_zero] at he
  have hq := intervalIntegral.integral_comp_add_left
    (fun r => heat p (t-r) (A r (applyAt p A s r u))) s (a:=0) (b:=t-s)
  rw [add_zero,add_sub_cancel] at hq
  rw [← hq]
  simp only [applyAt,add_sub_cancel_left,← sub_sub]
  exact he

end FoldExit.Kernel
