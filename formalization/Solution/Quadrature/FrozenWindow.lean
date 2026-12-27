module

public import Solution.PoleData.EntryField

@[expose] public section

/-! # Uniform frozen estimates on the whole outgoing segment -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Quadrature
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}
open FoldExit.Remaining
variable {err : Moment h a → ℝ}
variable {Y Y' : Moment h a → ℕ → X} {g₁ g₂ : Moment h a → ℕ → ℝ}
variable {i : Trial h}
open FoldExit.Resolvent
variable {Q : Selection h f} {F₀ : Upper.Context h}
open FoldExit.FiniteValue
variable {d₀ : RangeData h}
variable {z : Contact} {ι : Type} {D' : Type} [NormedAddCommGroup D']
  {U₁ U₂ : Test d₀ → X}
variable {s₀ : ι → ℝ} {V₁ V₂ Y₁ Y₂ : ι → X} {c₁ c₂ : ι → ℝ} {rank : ι → ℕ}
open FoldExit.ExitData FoldExit.AiryPole
open FoldExit.PoleData
variable {D₁ D₂ : ℝ → ℝ}

abbrev width (z : Test d₀) (k : ℕ) := lastGap (chart ip k) (stage z k) B
abbrev speedAt (z : Test d₀) (k : ℕ) := frozenSpeed p k (chart ip k) (stage z k)
abbrev slowAt (z : Test d₀) (k : ℕ) := frozenDiff p k (chart ip k) (stage z k)
abbrev tangent (z : Test d₀) (k : ℕ) := slopeAt ip k (stage z k)

structure Bounds (d₀ : RangeData h) where
  F : Upper.Context h
  N : ℝ
  P : ℝ
  Q : ℝ
  one : 1 ≤ N
  field : 0 < P
  slope : 0 < Q
  extent : ∀ z : Test d₀, ∀ k, width z k ∈ Icc (B.ρ/2) 1
  frames : ∀ z : Test d₀, ∀ k, ∀ y ∈ Icc 0 (width z k),
    Frame ip k (stage z k) (mean z k+y)
  density : ∀ z : Test d₀, ∀ k,
    FrozenEstimates (speedAt z k) (slowAt z k) (curvature z k) (cubicAt z k)
      (tangent z k) (width z k) N P Q

lemma bounds_exist (F : Upper.Context h) (d₀ : RangeData h) : Nonempty (Bounds d₀) := by
  obtain ⟨e,K,C,L,R,U,P,Y,H⟩ := F.box.prepare h.hh F.space F.op
  have he : e/2 ∈ Ioo (0:ℝ) e := ⟨half_pos H.interval.1,half_lt_self H.interval.1⟩
  have hf (z : Test d₀) (k : ℕ) : ∃ w, Flight F.box.layer.S F.box.layer.J F.box.layer.q₀ k (e/2)
      z.x (stage z k) (m.run k (e/2) z.x) F.space F.op (unitOf (e/2)) F.box.M w K C L R U F.box.C := by
    obtain ⟨y,W,w,hv,_⟩ := F.box.layer.correction k z.member
    exact ⟨w,(H.bounds k z.x z.member y W w hv _ he).1⟩
  have hp := H.remainder.pos
  have hg := F.op.hG
  refine ⟨⟨F,F.box.C,sourceCost F.op P,F.op.Gbound*(5/4),F.box.speed.one,
    by unfold sourceCost; positivity,by positivity,?_,?_,?_⟩⟩
  · intro z k
    obtain ⟨_,hr⟩ := hf z k
    exact hr.gap
  · intro z k y hy
    obtain ⟨_,hr⟩ := hf z k
    exact Frame.interval hr.red hr.section
      ⟨le_add_of_nonneg_right hy.1,add_le_of_le_sub_left hy.2⟩
  intro z k
  obtain ⟨_,hr⟩ := hf z k
  exact hr.frozen H.remainder

end FoldExit.Quadrature
