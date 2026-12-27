module

public import Solution.Shift.TwoTimes

@[expose] public section

/-! # Time translations inside a slightly longer terminal interval -/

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

def offset (e g : ℕ → ℝ) (c : ℝ) (i : ℕ) := c*g i/e i

lemma edge_room (P : Fine e g) (c : ℝ) (hρ : ρ' < ρ) :
    ∀ᶠ i in atTop, edge ip z₀ (e i) ρ + offset e g c i ≤ edge ip z₀ (e i) ρ' := by
  have hh := P.ratio.const_mul c
  rw [mul_zero] at hh
  filter_upwards [P.positive,hh.eventually (gt_mem_nhds (sub_pos.mpr hρ))] with i he hi
  rw [← mul_div_assoc] at hi
  have hb := (div_le_iff₀ (sq_pos_of_pos (eta_positive he))).mp hi.le
  unfold edge fastTime slowTime offset
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hb]) he.le

lemma slow_room (P : Fine e g) (c : ℝ) (ht : s < t) :
    ∀ᶠ i in atTop, s/e i ≤ t/e i + offset e g c i := by
  have hh := P.limit.const_mul c
  rw [mul_zero] at hh
  filter_upwards [P.positive,hh.eventually (lt_mem_nhds (sub_neg.mpr ht))] with i he hi
  rw [offset,← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hi]) he.le

lemma tail_room (P : Fine e g) (c : ℝ) (ht : s < t) (hρ : ρ' < ρ) :
    ∀ᶠ i in atTop, ∀ u ∈ Icc (t/e i) (edge ip z₀ (e i) ρ),
      u ∈ Icc (s/e i) (edge ip z₀ (e i) ρ') ∧
      u + offset e g c i ∈ Icc (s/e i) (edge ip z₀ (e i) ρ') := by
  filter_upwards [P.positive,edge_room (ip:=ip) (z₀:=z₀) P c hρ,
    edge_room (ip:=ip) (z₀:=z₀) P 0 hρ,slow_room P c ht] with i he h₁ h₂ h₃ u hu
  simp only [offset,zero_mul,zero_div,add_zero] at h₂
  exact ⟨⟨(div_le_div_of_nonneg_right ht.le he.le).trans hu.1,hu.2.trans h₂⟩,
    ⟨h₃.trans (add_le_add_left hu.1 _),(add_le_add_left hu.2 _).trans h₁⟩⟩

lemma shift_sum (r : Run) (q : Run) (c g t : ℝ) :
    g⁻¹ • vx r q c t =
      g⁻¹ • vx r q 0 (t+c) + g⁻¹ • (r.v (t+c)-r.v t) := by
  rw [← smul_add,vx,vx,add_zero,sub_add_sub_cancel]

end FoldExit.Shift
