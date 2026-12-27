module

public import Solution.Restart.EntryRoom

@[expose] public section

/-! # Subtracting a fixed spatial direction in the matched dynamics -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Match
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
open FoldExit.RegularArc
variable {ρ' τ' : ℝ} {R₁ : Linearized W (down p x.2)}
variable {ys : ℕ → Input}
open FoldExit.Shift
open FoldExit.Alignment
variable {o : ℝ → ℝ} {s' t' T' D' A' : ℝ}
open FoldExit.Restart
variable {y₁ y₂ G₁ G₂ V₁ V₂ : X} {Z₁ : ℝ → ℝ} {ζ κ₁ : ℝ}

def budget (w z : X) := 1+‖w‖+‖z‖

lemma budget_pos (w z : X) : 0 < budget w z := by unfold budget; positivity

lemma lap_scale (hw : lap p w z) (σ : ℝ) : lap p (σ • w) (σ • z) := by
  intro j
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,hw j]
  ring

lemma smooth_point (p : Model) (v : X) (hγ : 0 < γ) :
    ∃ w z, lap p w z ∧ ‖v-w‖ < γ := by
  have hi : Tendsto (fun t => heat p t v) (𝓝[>] (0:ℝ)) (𝓝 v) := by
    have hh := (continuousOn_heat p v).continuousWithinAt (show (0:ℝ) ∈ Ici 0 from le_refl (0:ℝ))
    rw [ContinuousWithinAt,heat_zero] at hh
    exact hh.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  obtain ⟨t,ht,hh⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (Metric.tendsto_nhds.mp hi γ hγ)).exists
  rw [dist_eq_norm,norm_sub_rev] at hh
  have hl := lap_heat_apply (p:=p) one_pos ht v
  rw [one_mul] at hl
  exact ⟨_,_,hl,hh⟩

lemma budget_bound (hσ : 0 < σ) (v w z : X) :
    ‖v‖+‖σ • z‖ ≤ ‖v-σ • w‖+budget w z*σ := by
  have ht := norm_sub_le_norm_sub_add_norm_sub v (σ • w) 0
  rw [sub_zero,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hσ] at ht
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hσ,budget]
  linarith only [ht,hσ]

lemma corrected_lap (hw : lap p w z) (σ : ℝ) (hv : lap p v (V₁-G₁)) :
    lap p (v-σ • w) (V₁-(G₁+σ • z)) := by
  rw [← sub_sub]
  exact lap_subtract hv (lap_scale hw σ)

lemma corrected_source (hσ : 0 < σ) (hL : 1 ≤ L)
    (hg : ‖G₁-G₂‖ ≤ L*(A+‖v-v'‖+0)) (w z : X) :
    ‖G₁+σ • z-G₂‖ ≤ L*(A+‖v-v'-σ • w‖+budget w z*σ) := by
  rw [add_sub_right_comm]
  have ht := mul_le_mul_of_nonneg_left (budget_bound hσ (v-v') w z) (zero_le_one.trans hL)
  exact (norm_add_le _ _).trans (by
    linarith only [hg,ht,mul_le_mul_of_nonneg_right hL (norm_nonneg (σ • z))])

end FoldExit.Match
