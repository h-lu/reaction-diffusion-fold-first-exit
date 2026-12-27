module

public import Solution.Kernel.Superposition

@[expose] public section

/-! # The fast corrector and its integrated contribution to the slow equation -/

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

theorem Stable.flow_mild (ha : Stable γ A) (p : Model) (hf : Continuous f) (T : ℝ) :
    mild p 0 1 0 (Icc 0 T) 0 (fun t => A t (impulseFlow p A f t)+f t)
      (impulseFlow p A f) := by
  have hc := ha.cont.clm_apply (ha.continuous_flow p hf)
  refine ⟨by simp [impulseFlow],(ha.continuous_flow p hf).continuousOn,?_⟩
  intro t ht
  refine ⟨proj_zero _,Deep.heat_integrable zero_le_one (hc.add hf).continuousOn ht p,?_⟩
  have he (g : ℝ → X) (hg : Continuous g) :
      IntervalIntegrable (fun s => heat p (t-s) (g s)) volume 0 t := by
    simpa only [one_mul] using Deep.heat_integrable zero_le_one hg.continuousOn ht p
  simp only [one_mul,sub_zero,← heatCLM_eq_heat p _ ht.1,map_zero,zero_add]
  rw [sub_eq_iff_eq_add.mp (ha.flow_eq p hf ht.1),
    ← intervalIntegral.integral_add (he _ hc) (he _ hf)]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.1] at hs
  simp only [← heatCLM_eq_heat p _ (sub_nonneg.mpr hs.2),map_add]

def injected (p : Model) (A B : ℝ → X →L[ℝ] X) (s t : ℝ) (v : X) :=
  ∫ r in s..t, B r (applyAt p A s r v)

lemma Stable.cumulative (ha : Stable γ A) (hb : Continuous B) (p : Model)
    (hf : Continuous f) (hT : 0 ≤ T) :
    (∫ t in (0:ℝ)..T, B t (impulseFlow p A f t)) = ∫ s in (0:ℝ)..T, injected p A B s T (f s) := by
  let F := fun s t => B t (applyAt p A s t (f s))
  have hc : Continuous (Function.uncurry F) := (hb.comp continuous_snd).clm_apply
    (ha.continuous_applyAt p continuous_fst continuous_snd (hf.comp continuous_fst))
  refine Eq.trans ?_ (triangle_swap hT hc.continuousOn).symm
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hT] at ht
  exact ha.distribute p hf ht.1 _

end FoldExit.Kernel
