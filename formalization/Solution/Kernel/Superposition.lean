module

public import Solution.Kernel.TriangleOrder

@[expose] public section

/-! # Superposition of the fast impulse responses -/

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

def impulseFlow (p : Model) (A : ℝ → X →L[ℝ] X) (f : ℝ → X) (t : ℝ) :=
  ∫ s in (0:ℝ)..t, applyAt p A s t (f s)

lemma Stable.continuous_flow (ha : Stable γ A) (p : Model) (hf : Continuous f) :
    Continuous (impulseFlow p A f) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun t s => applyAt p A s t (f s))
    (ha.continuous_applyAt p continuous_snd continuous_fst (hf.comp continuous_snd)) continuous_id

lemma Stable.distribute (ha : Stable γ A) (p : Model) (hf : Continuous f) (_ht : 0 ≤ t)
    (L : X →L[ℝ] X) :
    L (impulseFlow p A f t) = ∫ s in (0:ℝ)..t, L (applyAt p A s t (f s)) := by
  have hi := ha.continuous_applyAt p continuous_id (continuous_const (y:=t)) hf
  exact (L.intervalIntegral_comp_comm (hi.intervalIntegrable 0 t)).symm

lemma Stable.flow_eq (ha : Stable γ A) (p : Model) (hf : Continuous f) (hT : 0 ≤ T) :
    impulseFlow p A f T - (∫ s in (0:ℝ)..T, heat p (T-s) (f s)) =
      ∫ t in (0:ℝ)..T, heat p (T-t) (A t (impulseFlow p A f t)) := by
  let F := fun s t => heat p (T-t) (A t (applyAt p A s t (f s)))
  have hF : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ Icc 0 T) :=
    continuousOn_heat_apply_pair p (s:=fun z : ℝ × ℝ => T-z.2) (by fun_prop)
      (fun _ hz => sub_nonneg.mpr hz.2.2)
      (((ha.cont.comp continuous_snd).clm_apply (ha.continuous_applyAt p
        continuous_fst continuous_snd (hf.comp continuous_fst))).continuousOn)
  have h₁ := ha.continuous_applyAt p continuous_id (continuous_const (y:=T)) hf
  have h₂ := continuousOn_heat_apply_pair p (s:=fun t => T-t) (A:=Icc 0 T)
    (by fun_prop) (fun _ ht => sub_nonneg.mpr ht.2) hf.continuousOn
  simp only [id_eq] at h₁
  rw [impulseFlow,← intervalIntegral.integral_sub (h₁.intervalIntegrable 0 T)
    (h₂.intervalIntegrable_of_Icc hT)]
  refine Eq.trans ?_ ((triangle_swap hT hF).trans ?_)
  · refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT] at hs
    exact sub_eq_iff_eq_add'.mpr (ha.integral p (f s) hs.2)
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hT] at ht
  let L := heatCLM p (T-t) (sub_nonneg.mpr ht.2)
  simpa only [L,F,ContinuousLinearMap.comp_apply,heatCLM_eq_heat]
    using (ha.distribute p hf ht.1 (L.comp (A t))).symm

end FoldExit.Kernel
