module

public import Solution.Restart.TwinArc

@[expose] public section

/-! # Two independent starting times inside the common monotone interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Restart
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

structure Room (p : Model) (B : Box) (ε δ Y L : ℝ) (q r : Run) (s ξ t ρ : ℝ) : Prop
    extends Twin p B ε δ Y L q r s where
  width : 0 < ρ
  first : s ≤ t+ξ
  second : s ≤ t
  gap₁ : η ε*(q.t-(t+ξ)) ∈ Icc (ρ/2) (2*ρ)
  gap₂ : η ε*(r.t-t) ∈ Icc (ρ/2) (2*ρ)

lemma short_arc (ha : Arc p B 0 ε r s δ Y) (hρ : 0 < ρ)
    (ht : s ≤ t) (hg : ρ/2 ≤ η ε*(r.t-t)) : Arc p B 0 ε r t ρ Y := by
  have hp := eta_positive ha.eps
  have he := sub_pos.mp (pos_of_mul_pos_right ((half_pos hρ).trans_le hg) hp.le)
  have hi : Icc t r.t ⊆ Icc s r.t := Icc_subset_Icc_left ht
  exact ⟨⟨he,ha.hit,⟨(by linarith only [hρ,hg]),
    (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl ht) hp.le).trans ha.duration.2⟩,
    fun _ hx => ha.deriv _ (hi hx),fun _ hx => ha.speed _ (hi hx)⟩,
    ha.eps,ha.one,ha.fast.mono hi,ha.slow.mono hi,fun _ hx => ha.velocity _ (hi hx)⟩

lemma room_at (J : Upper.Context h) (P : Seed h x ys τ e g v) (hw : B.δ < W.radius)
    (c : ℝ) (hρ : ρ ∈ Ioo 0 δ)
    (hb : ∀ᶠ i in atTop, Twin p B (e i) δ Y L (Shift.perturbed m ys e i)
      (reference m x e i) (last ip m x e δ i)) :
    ∀ᶠ i in atTop, Room p B (e i) δ Y L (Shift.perturbed m ys e i)
      (reference m x e i) (last ip m x e δ i) (Shift.offset e g c i) (last ip m x e ρ i) ρ := by
  have hi : Icc (ρ/2) (2*ρ) ∈ 𝓝 ρ :=
    Icc_mem_nhds (half_lt_self hρ.1) (by linarith only [hρ.1])
  filter_upwards [hb,(remain_right J P hw c ρ).eventually hi,(remain_left J P ρ).eventually hi,
    edge_room (ip:=ip) (z₀:=contact p 0 m x) P.fine (-c) hρ.2,
    edge_room (ip:=ip) (z₀:=contact p 0 m x) P.fine 0 hρ.2] with i hh h₁ h₂ h₃ h₄
  simp only [remain,Pi.zero_apply,Shift.offset,zero_mul,zero_div,add_zero,neg_mul,neg_div,
    ← sub_eq_add_neg] at h₂ h₃ h₄
  exact ⟨hh,hρ.1,sub_le_iff_le_add.mp h₃,h₄,h₁,h₂⟩

end FoldExit.Restart
