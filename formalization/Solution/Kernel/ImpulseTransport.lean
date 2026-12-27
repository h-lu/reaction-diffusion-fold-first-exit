module

public import Solution.Kernel.ImpulseScaling

public section

/-! # Exact rescaling of the direct and indirect contributions -/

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

lemma sample_integral (ha : Stable γ A) (hb : Observer K B) (p : Model)
    (he : 0 < ε) (ha' : 0 < a) (hT : 0 ≤ T) (hf : Continuous f) (hg : Continuous g) :
    Deep.advance p ε (mixed p A B ε a f g) T =
      ∫ r in (0:ℝ)..a*T, sampled p A B ε a T f g r := by
  let L := received p B ε T
  let F := concentrate ε a f
  let G := concentrate ε a g
  let Y := impulseFlow p A F
  let Z := fun t => propagate p (ε*(T-t)) (G t)
  have hF : Continuous F := continuous_concentrate hf _ _
  have hG : Continuous G := continuous_concentrate hg _ _
  have hY : Continuous Y := ha.continuous_flow p hF
  have hL : Observer K L := hb.received p ε T
  have hZ : Continuous Z := by
    simpa only [Z,Function.comp_def] using (propagate_cont p).comp
      ((show Continuous (fun t => ε*(T-t)) by fun_prop).prodMk hG)
  have hi : Deep.advance p ε (mixed p A B ε a f g) T =
      ε • ∫ t in (0:ℝ)..T, Z t + L t (Y t) := by
    unfold Deep.advance
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT] at ht
    have hp := mul_nonneg he.le (sub_nonneg.mpr ht.2)
    simp only [mixed,Z,L,Y,F,G,received,ContinuousLinearMap.comp_apply,
      propagate,heatCLM_eq_heat,max_eq_left hp]
    simp only [← heatCLM_eq_heat p _ hp,map_add]
  have hLY : Continuous (fun t => L t (Y t)) := hL.apply continuous_id hY
  rw [hi,intervalIntegral.integral_add (hZ.intervalIntegrable _ _)
    (hLY.intervalIntegrable _ _)]
  have hj : (∫ t in (0:ℝ)..T, L t (Y t)) =
      ∫ t in (0:ℝ)..T, injected p A L t T (F t) := hL.cumulative ha p hF hT
  rw [hj,← intervalIntegral.integral_add (hZ.intervalIntegrable _ _)
    ((continuous_injected ha hL p hF T).intervalIntegrable _ _)]
  have hr : ∀ t ∈ uIcc 0 T, Z t + injected p A L t T (F t) =
      (a/ε) • sampled p A B ε a T f g (a*t) := by
    intro t ht
    rw [uIcc_of_le hT] at ht
    simp only [Z,G,F,L,concentrate,sampled,mul_div_cancel_left₀ _ ha'.ne',
      injected_smul ha p _ ht.2,smul_add,map_smul]
  rw [intervalIntegral.integral_congr hr,intervalIntegral.integral_smul,
    intervalIntegral.integral_comp_mul_left (sampled p A B ε a T f g) ha'.ne',mul_zero,
    smul_smul,smul_smul,show ε*(a/ε)*a⁻¹ = 1 by field_simp,one_smul]

end FoldExit.Kernel
