module

public import Solution.RegularArc.SourceEnvelope

public section

/-! # Transport to every regular time and the terminal slow field -/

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

variable (P : Travel d x τ ρ A M K e g ξ qs)
  (R₁ : Linearized W (down p x.2)) (w : X)
  (h₀ : Tendsto (regV m x e g ξ qs τ) atTop (𝓝 (R₁.path w τ)))

include P h₀ in
theorem regular_limit (hS : S ∈ Ioo τ (contact p 0 m x).T) :
    Tendsto (regV m x e g ξ qs S) atTop (𝓝 (R₁.path w S)) := by
  have hs : S ∈ Ico 0 (orbit m (down p x.2)).T := ⟨(P.time.1.trans hS.1).le,hS.2⟩
  have hc : ContinuousOn (coefficient ip (contact p 0 m x)) (Icc τ S) :=
    (R₁.coeff.cont.mono (initial_segment hs)).mono (Icc_subset_Icc_left P.time.1.le)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let L := max 1 C
  have hL : 0 < L := lt_max_of_lt_left one_pos
  have hb (t : ℝ) (ht : t ∈ Icc τ S) := (hC t ht).trans (le_max_right (1:ℝ) _)
  obtain ⟨_,_,hB⟩ := source_bound P hS hc hL hb
  have h₁ := arc_integral hS.1 hL hB (fun t ht => regular_source P ⟨ht.1,ht.2.trans_lt hS.2⟩)
  have h₂ := ((tendsto_iff_norm_sub_tendsto_zero.mp h₀).const_mul
    (Real.exp (L*(S-τ)))).add h₁
  simp only [mul_zero,add_zero] at h₂
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h₂)
  have hm : mild p 0 1 τ (Icc τ S) (R₁.path w τ)
      (fun t => coefficient ip (contact p 0 m x) t (R₁.path w t)) (R₁.path w) :=
    mild_restrict_right zero_le_one P.time.1.le hS.1.le
    (mild_mono (R₁.solution w) (initial_segment hs))
  filter_upwards [subarc P hS] with i hi
  obtain ⟨hu,hf⟩ := slab_scale hi (g i)⁻¹
  have hj := compare_linear (U:=fun t => regV m x e g ξ qs t i) (u:=regV m x e g ξ qs τ i)
    (V:=R₁.path w) (D₁:=coefficient ip (contact p 0 m x)) hS.1.le hL hc hb hf hu hm
  simp only [sourceDefect]
  exact hj

lemma reverse_limit (hV : Tendsto (fun r => V (T-r)) (𝓝[>] (0:ℝ)) (𝓝 v)) :
    Tendsto V (𝓝[<] T) (𝓝 v) := by
  have hh : Tendsto (fun r => T-r) (𝓝[<] T) (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using (show Tendsto id (𝓝[<] T) (𝓝 T) from nhdsWithin_le_nhds).const_sub T,
      (eventually_mem_set.mpr (self_mem_nhdsWithin (a:=T) (s:=Iio T))).mono fun y hr =>
        show 0 < T-y from sub_pos.mpr (show y < T from hr)⟩
  simpa only [Function.comp_def,sub_sub_cancel] using hV.comp hh

include P h₀ in
theorem unshifted_terminal :
    FinalControl (contact p 0 m x).T τ e (last ip m x e ρ) (normV m x e g ξ qs) (R₁.final w) :=
  P.terminal (reverse_limit (R₁.limit w)) (fun _ ht => regular_limit P R₁ w h₀ ht)

end FoldExit.RegularArc
