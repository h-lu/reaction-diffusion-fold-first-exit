module

public import Solution.Shift.ClockRoom

public section

/-! # The terminal slow field on displaced clocks -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Shift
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

lemma visits_cont (P : ∀ t ∈ Icc s T, Visit h a ε r t) (ht : s ≤ T) :
    ContinuousOn r.u (Icc s T) ∧ ContinuousOn r.v (Icc s T) := by
  have hT := P _ (right_mem_Icc.mpr ht)
  obtain ⟨_,X⟩ := hT.equation
  obtain ⟨hu,hv⟩ := X.stopped.mild hT.clock.2
  have hi := Icc_subset_Icc_left (b:=T) (P _ (left_mem_Icc.mpr ht)).clock.1
  exact ⟨hu.2.1.mono hi,hv.2.1.mono hi⟩

lemma translated_control (P : Travel d x τ ρ' A M K e g 0 qs) (J : Upper.Context h)
    (hρ : ρ' < ρ) (c : ℝ)
    (hv : FinalControl (contact p 0 m x).T τ e (last ip m x e ρ') (normV m x e g 0 qs) v) :
    FinalControl (contact p 0 m x).T τ e (last ip m x e ρ)
      (normV m x e g (offset e g c) qs) (v+c • (contact p 0 m x).V) := by
  intro γ hγ
  let δ := γ/2/(|c|+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have h₀ : δ*|c| ≤ γ/2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq
      (div_mul_cancel₀ _ (by positivity : |c|+1 ≠ 0))
  obtain ⟨t,ht,hb⟩ := hv _ (half_pos hγ)
  obtain ⟨s,hs,hd⟩ := last_drift P J hδ
  obtain ⟨S,hS,hT⟩ := exists_between (max_lt ht.2 hs.2)
  refine ⟨S,⟨ht.1.trans ((le_max_left _ _).trans_lt hS),hT⟩,?_⟩
  filter_upwards [hb,hd,P.live,P.fine.pos,
    tail_room (ip:=ip) (z₀:=contact p 0 m x) P.fine c hS hρ] with i hi hj hk hg hr u hu
  obtain ⟨h₁,h₂⟩ := hr _ hu
  have he := hk.eps
  have ha := div_le_div_of_nonneg_right (le_max_left t s) he.le
  have hb := div_le_div_of_nonneg_right (le_max_right t s) he.le
  have hc := (visits_cont hk.first hk.order).2.mono (Icc_subset_Icc_left
    (div_le_div_of_nonneg_right hs.1.le he.le))
  have hf := linear_drift (c:=c) he hg hδ.le hc hj ⟨hb.trans h₁.1,h₁.2⟩ ⟨hb.trans h₂.1,h₂.2⟩
  have hu' := hi _ ⟨ha.trans h₂.1,h₂.2⟩
  rw [normV,shift_sum,add_sub_add_comm]
  exact (norm_add_le _ _).trans_lt ((add_lt_add_of_lt_of_le hu' (hf.trans h₀)).trans_eq
    (add_halves γ))

end FoldExit.Shift
