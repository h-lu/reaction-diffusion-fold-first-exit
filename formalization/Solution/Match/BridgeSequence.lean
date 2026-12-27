module

public import Solution.Match.UniformBridge

public section

/-! # Small scaled history all the way to first exit -/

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
variable {b₁ d₁ : ℝ}

lemma earlier_history (P : Travel d x τ ρ A M K e g ξ qs) (hγ : 0 < γ) :
    ∀ᶠ i in atTop, Sustained p (reference m x e i) (qs i) (ξ i) (τ/e i)
      (last ip m x e ρ i) (γ*g i/e i) := by
  have hh := ((eta_at_zero.comp P.fine.eps).pow 2).const_mul (B₀.widthX*d.core K*A)
  simp only [Function.comp_def,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero] at hh
  filter_upwards [P.path,P.fine.pos,hh.eventually (gt_mem_nhds hγ)] with i hi hg ht
  have he := hi.slab.eps
  have hp := eta_positive he
  refine hi.global.mono ((le_div_iff₀ he).mpr ?_)
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right ht.le hg.le)
  nth_rw 2 [← eta_cube he]
  field_simp

lemma Passage.bridges (P : Passage h x ys e g τ c v) (hγ : γ ∈ Ioc (0:ℝ) 1) :
    ∃ ρ ∈ Ioo (0:ℝ) P.δ, ∀ᶠ i in atTop, ∃ T o,
      Bridge h (τ/8) (e i) P.δ P.Y P.L (Shift.perturbed m ys e i) (reference m x e i)
        (τ/e i) (last ip m x e P.δ i) (last ip m x e ρ i) c (g i) γ T o v := by
  obtain ⟨ρ,hρ,hb⟩ := P.pairs γ hγ
  have hp := P.seed
  obtain ⟨A,ha⟩ := hp.translated P.context ⟨hρ.1,hρ.2.le.trans P.range.2⟩
    (half_lt_self hρ.1) (P.live _ (half_pos hρ.1)) c
  obtain ⟨B₀,d,M,K,hc⟩ := ha.travel P.context
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hb,P.late,ha.live,earlier_history hc hγ.1] with i hi hj hk hm
  obtain ⟨T,o,hh⟩ := hi
  have ht := (hk.first _ (right_mem_Icc.mpr hk.order)).clock.2
  have hu := (hk.first _ (left_mem_Icc.mpr hk.order)).param.2.le.trans P.context.unit.le
  exact ⟨T,o,hh,hk,current_slab (c:=c) (σ:=g i) hk ht hj hp.level.1,hu,hm⟩

lemma Passage.histories (P : Passage h x ys e g τ c v) :
    ∃ C > (0:ℝ), ∀ γ ∈ Ioc (0:ℝ) 1, ∀ᶠ i in atTop,
      Slab h (τ/8) (e i) (reference m x e i) (Shift.perturbed m ys e i) (exitShift m x ys e i)
        (τ/e i) (reference m x e i).t ∧
      Sustained p (reference m x e i) (Shift.perturbed m ys e i) (exitShift m x ys e i)
        (τ/e i) (reference m x e i).t (C*(γ*g i)/e i) := by
  obtain ⟨K,hK,H⟩ := modulus_exists h P.seed.level
  refine ⟨4*K+1,by positivity,?_⟩
  intro γ hγ
  obtain ⟨_,_,hb⟩ := P.bridges hγ
  filter_upwards [hb] with i hi
  obtain ⟨_,_,hh⟩ := hi
  exact ⟨hh.full,hh.sustained hK H⟩

end FoldExit.Match
