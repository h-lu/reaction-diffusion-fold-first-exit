module

public import Solution.Kernel.ShiftedEvolution

public section

/-! # Switching the order of integration over the time triangle -/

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

lemma triangle_swap {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ℝ → ℝ → Y} (hT : 0 ≤ T)
    (hF : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ Icc 0 T)) :
    (∫ s in (0:ℝ)..T, ∫ t in s..T, F s t) =
    ∫ t in (0:ℝ)..T, ∫ s in (0:ℝ)..t, F s t := by
  let V := Icc (0:ℝ) T
  let G := fun s t => if s ≤ t then F s t else 0
  have hi : Integrable (Function.uncurry G) ((volume.restrict V).prod (volume.restrict V)) := by
    rw [Measure.prod_restrict]
    have h := hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      (μ:=(volume : Measure ℝ).prod volume)
    exact h.indicator (measurableSet_le measurable_fst measurable_snd)
  rw [intervalIntegral.integral_of_le hT,intervalIntegral.integral_of_le hT,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc]
  refine Eq.trans ?_ ((integral_integral_swap hi).trans ?_)
  · refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    have he : G s = (Ici s).indicator (F s) := rfl
    have hv : V ∩ Ici s = Icc s T := by
      ext x
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs.1.trans h.1,h.2⟩,h.1⟩⟩
    rw [intervalIntegral.integral_of_le hs.2,← integral_Icc_eq_integral_Ioc,
      he,setIntegral_indicator measurableSet_Ici,hv]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have he : (fun s => G s t) = (Iic t).indicator (fun s => F s t) := rfl
  have hv : V ∩ Iic t = Icc 0 t := by
    ext x
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans ht.2⟩,h.2⟩⟩
  rw [intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc,
    he,setIntegral_indicator measurableSet_Iic,hv]

end FoldExit.Kernel
