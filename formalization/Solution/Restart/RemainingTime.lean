module

public import Solution.Restart.ExitPhase

@[expose] public section

/-! # Conversion to reference phase with a vanishing slow displacement -/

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

lemma scaled_offset (he : 0 < ε) (c σ : ℝ) :
    η ε*(c*σ/ε) = c*(σ/η ε^2) := by
  have hp := eta_positive he
  rw [← mul_div_assoc,← mul_div_assoc,div_eq_div_iff he.ne' (sq_pos_of_pos hp).ne']
  linear_combination (c*σ) * eta_cube he

lemma edge_diff (he : 0 < ε) (ip : IncomingParams p) (y z : Contact) (ρ : ℝ) :
    η ε*(edge ip y ε 0-edge ip z ε ρ) =
      (y.T-z.T)/η ε^2+(pole ip 0 y-pole ip 0 z)+ρ := by
  rw [edge,edge,fastTime_eq _ he,fastTime_eq _ he,sub_zero,
    add_sub_add_comm,← sub_div,← sub_div,mul_add,mul_div_cancel₀ _ (eta_positive he).ne']
  have hh := scaled_offset he 1 (y.T-z.T)
  rw [one_mul,one_mul] at hh
  rw [hh]
  ring

abbrev remain (ip : IncomingParams p) (m : Family) (x : Input) (e ξ : ℕ → ℝ)
    (qs : ℕ → Run) (ρ : ℝ) (i : ℕ) :=
  η (e i)*((qs i).t-(last ip m x e ρ i+ξ i))

lemma remain_right (J : Upper.Context h) (P : Seed h x ys τ e g v) (hw : B.δ < W.radius)
    (c ρ : ℝ) :
    Tendsto (remain ip m x e (Shift.offset e g c) (Shift.perturbed m ys e) ρ) atTop (𝓝 ρ) := by
  have h₀ := gap_limit J P.fine (P.live.mono fun _ hi => hi.1)
  have h₁ := (contact_ratio P hw).add ((contact_pole P hw).sub_const (pole ip 0 (contact p 0 m x)))
  have hh := (h₀.add (h₁.add_const ρ)).sub (P.fine.ratio.const_mul c)
  rw [sub_self,zero_add,zero_add,zero_add,mul_zero,sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [P.fine.positive] with i hi
  rw [← edge_diff hi ip _ _ ρ,← scaled_offset hi,poleGap,← mul_add,sub_add_sub_cancel,
    ← mul_sub,sub_sub]
  rfl

lemma remain_left (J : Upper.Context h) (P : Seed h x ys τ e g v) (ρ : ℝ) :
    Tendsto (remain ip m x e 0 (reference m x e) ρ) atTop (𝓝 ρ) := by
  have hh := (gap_limit (ys:=fun _ => x) J P.fine (Eventually.of_forall fun _ => P.base)).add_const ρ
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [P.fine.positive] with i hi
  have ht := edge_diff hi ip (contact p 0 m x) (contact p 0 m x) ρ
  rw [sub_self,sub_self,zero_div,zero_add,zero_add] at ht
  rw [remain,Pi.zero_apply,add_zero,poleGap]
  linear_combination -ht

end FoldExit.Restart
