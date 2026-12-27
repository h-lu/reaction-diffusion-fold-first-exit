module

public import Solution.RegularArc.RegularReaction

public section

/-! # Slow time for a normalized difference restarted inside the arc -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.RegularArc
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.Tails FoldExit.LocalFlow FoldExit.Dual FoldExit.Recovery
open FoldExit.Transport MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input}
  {i j k n : ℕ} {a t s c C K E b θ ε L A M T D γ σ δ Y R : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {r q : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
variable {H : OperatorWindow ip}
open FoldExit.Span
variable {B₀ : Bounds h a}
variable {α β : ℝ → ℝ}
variable {F₀ W₀ D₀ Z : ℝ} {z₀ : Contact}
variable {d : FactorsX B₀}
open FoldExit.Crossing FoldExit.AiryPole FoldExit.AiryAsymp
variable {τ ρ : ℝ} {e g ξ χ : ℕ → ℝ} {qs : ℕ → Run}
variable {ι : Type} {l : Filter ι} {S : ℝ} {hs : τ < S}
variable {N : ι → ℕ} {uT : ι → ℝ}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m} {y₀ : ℝ × X}
open FoldExit.Phase
variable {hS : S ∈ Ioo τ (contact p 0 m x).T}

lemma stretch (he : 0 < ε) : MapsTo (fun t => t/ε) (Icc τ S) (Icc (τ/ε) (S/ε)) :=
  fun _ ht => ⟨div_le_div_of_nonneg_right ht.1 he.le,div_le_div_of_nonneg_right ht.2 he.le⟩

lemma restarted_scale (he : 0 < ε) (c : ℝ)
    (hm : mild p 0 ε (τ/ε) (Icc (τ/ε) (S/ε)) w (fun t => ε • f t) U) :
    mild p 0 1 τ (Icc τ S) (c • w) (fun t => c • f (t/ε)) (fun t => c • U (t/ε)) := by
  refine ⟨congrArg (c • ·) hm.1,(hm.2.1.comp (by fun_prop) (stretch he)).const_smul c,?_⟩
  intro t ht
  obtain ⟨_,hi,heq⟩ := hm.2.2 _ (stretch he ht)
  let k := fun r => heat p (ε*(t/ε-r)) (ε • f r)
  have hk : IntervalIntegrable k volume (τ/ε) (t/ε) := hi
  have hc := hk.comp_mul_right (c := ε⁻¹)
  rw [div_inv_eq_mul,div_inv_eq_mul,div_mul_cancel₀ _ he.ne',div_mul_cancel₀ _ he.ne'] at hc
  have hi' : IntervalIntegrable (fun r => c • ε⁻¹ • k (r/ε)) volume τ t := by
    simp only [div_eq_mul_inv]
    exact (hc.smul ε⁻¹).smul c
  have hpt : ∀ r ∈ uIcc τ t, c • ε⁻¹ • k (r/ε) = heat p (1*(t-r)) (c • f (r/ε)) := by
    rw [uIcc_of_le ht.1]
    intro r hr
    have hd := sub_nonneg.mpr hr.2
    rw [one_mul,show k (r/ε) = heat p (t-r) (ε • f (r/ε)) by
      unfold k; rw [mul_sub,mul_div_cancel₀ _ he.ne',mul_div_cancel₀ _ he.ne'],
      ← heatCLM_eq_heat p _ hd,← heatCLM_eq_heat p _ hd,map_smul,map_smul,inv_smul_smul₀ he.ne']
  refine ⟨proj_zero _,hi'.congr (fun r hr => hpt r (uIoc_subset_uIcc hr)),?_⟩
  change U (t/ε) = heat p (ε*(t/ε-τ/ε)) w + ∫ r in τ/ε..t/ε, k r at heq
  change c • U (t/ε) = _
  rw [← intervalIntegral.integral_congr hpt,intervalIntegral.integral_smul,
    intervalIntegral.integral_smul,intervalIntegral.inv_smul_integral_comp_div k ε,one_mul,
    heq,mul_sub,mul_div_cancel₀ _ he.ne',mul_div_cancel₀ _ he.ne',smul_add,
    ← heatCLM_eq_heat p _ (sub_nonneg.mpr ht.1),← heatCLM_eq_heat p _ (sub_nonneg.mpr ht.1),
    map_smul]

lemma slab_scale (P : Slab h a ε r q δ (τ/ε) (S/ε)) (c : ℝ) :
    mild p 0 1 τ (Icc τ S) (c • vx r q δ (τ/ε)) (fun t => c • gx p ε r q δ (t/ε))
      (fun t => c • vx r q δ (t/ε)) ∧ ContinuousOn (fun t => c • gx p ε r q δ (t/ε)) (Icc τ S) := by
  refine ⟨restarted_scale P.eps c P.mild.2.1,?_⟩
  have hc : ContinuousOn (fun t => ε⁻¹ • ε • gx p ε r q δ t) (Icc (τ/ε) (S/ε)) :=
    P.mild.2.2.2.const_smul ε⁻¹
  simp only [inv_smul_smul₀ P.eps.ne'] at hc
  exact (hc.comp (by fun_prop) (stretch P.eps)).const_smul c

end FoldExit.RegularArc
