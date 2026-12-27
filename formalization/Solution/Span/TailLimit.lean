module

public import Solution.Span.ClimbSequence

@[expose] public section

/-! # Strong terminal convergence from pointwise convergence on the attracting branch -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Span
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
variable {B₀ : Bounds h a}
variable {α β : ℝ → ℝ}
variable {F₀ W₀ D₀ Z : ℝ} {z₀ : Contact}
variable {d : FactorsX B₀}
open FoldExit.Crossing FoldExit.AiryPole FoldExit.AiryAsymp
variable {τ ρ : ℝ} {e g ξ χ : ℕ → ℝ} {qs : ℕ → Run}

def FinalControl (T τ : ℝ) (e χ : ℕ → ℝ) (F : ℕ → ℝ → X) (v : X) :=
  ∀ γ > (0:ℝ), ∃ t ∈ Ioo τ T, ∀ᶠ i in atTop, ∀ u ∈ Icc (t/e i) (χ i), ‖F i u-v‖ < γ

lemma Travel.terminal (P : Travel d x τ ρ A M K e g ξ qs)
    (hV : Tendsto V (𝓝[<] (contact p 0 m x).T) (𝓝 v))
    (hP : ∀ t ∈ Ioo τ (contact p 0 m x).T,
      Tendsto (fun i => normV m x e g ξ qs i (t/e i)) atTop (𝓝 (V t))) :
    FinalControl (contact p 0 m x).T τ e (last ip m x e ρ) (normV m x e g ξ qs) v := by
  intro γ hγ
  let T := (contact p 0 m x).T
  have hd : 0 < γ/4 := by positivity
  have hT : Tendsto (fun t => 10*d.slowCost*Real.sqrt (T-t)*A) (𝓝[<] T) (𝓝 0) := by
    have hi : Tendsto id (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
    simpa using (((hi.const_sub T).sqrt).const_mul (10*d.slowCost)).mul_const A
  obtain ⟨t,ht,h₁,h₂⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT P.time.2)).and
    ((hT.eventually (gt_mem_nhds hd)).and (Metric.tendsto_nhds.mp hV (γ/4) hd))).exists
  refine ⟨t,ht,?_⟩
  have hz : Tendsto (fun i => d.tail K*η (e i)*A) atTop (𝓝 0) := by
    simpa using ((eta_at_zero.comp P.fine.eps).const_mul (d.tail K)).mul_const A
  filter_upwards [P.tail (Ioo_subset_Ico_self ht),hz.eventually (gt_mem_nhds hd),
    Metric.tendsto_nhds.mp (hP t ht) (γ/4) hd] with i hi h₃ h₄ t' ht'
  rw [dist_eq_norm] at h₂ h₄
  refine (norm_sub_le_norm_sub_add_norm_sub _ (normV m x e g ξ qs i (t/e i)) _).trans_lt
    ((add_le_add (hi t' ht') (norm_sub_le_norm_sub_add_norm_sub _ (V t) _)).trans_lt ?_)
  dsimp [T] at h₁
  linarith only [h₁,h₂,h₃,h₄]

lemma Travel.at_edge (P : Travel d x τ ρ A M K e g ξ qs)
    (hV : FinalControl (contact p 0 m x).T τ e (last ip m x e ρ) (normV m x e g ξ qs) v) :
    Tendsto (fun i => normV m x e g ξ qs i (last ip m x e ρ i)) atTop (𝓝 v) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro γ hγ
  obtain ⟨t,ht,hb⟩ := hV γ hγ
  filter_upwards [P.path,P.pre (Ioo_subset_Ico_self ht),hb] with i hi h₁ h₂
  rw [dist_eq_norm]
  exact h₂ _ (right_mem_Icc.mpr (h₁.2.trans hi.cut.2))

end FoldExit.Span
