module

public import Solution.Span.ClimbData

@[expose] public section

/-! # A sequence of synchronized orbits with fixed outer and inner constants -/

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

abbrev reference (m : Family) (x : Input) (e : ℕ → ℝ) (i : ℕ) := m.run 0 (e i) x
abbrev last (ip : IncomingParams p) (m : Family) (x : Input) (e : ℕ → ℝ) (ρ : ℝ) (i : ℕ) :=
  edge ip (contact p 0 m x) (e i) ρ

structure Launch (h : Setup ip B m E b θ I) (x : Input) (a τ ρ A : ℝ) (e g ξ : ℕ → ℝ)
    (qs : ℕ → Run) : Prop where
  fine : Fine e g
  base : x ∈ ball p B
  level : a ∈ Ioc (0:ℝ) 1
  time : τ ∈ Ioo (0:ℝ) (contact p 0 m x).T
  phase : ρ ∈ Ioc (0:ℝ) 1
  cost : 0 < A
  live : ∀ᶠ i in atTop,
    Slab h a (e i) (reference m x e i) (qs i) (ξ i) (τ/e i) (last ip m x e ρ i)
  start : ∀ᶠ i in atTop,
    Fields p 2 (ux (reference m x e i) (qs i) (ξ i) (τ/e i))
      (vx (reference m x e i) (qs i) (ξ i) (τ/e i)) (A*g i)

structure Travel (d : FactorsX B₀) (x : Input) (τ ρ A M K : ℝ) (e g ξ : ℕ → ℝ)
    (qs : ℕ → Run) : Prop extends Launch h x a τ ρ A e g ξ qs where
  large : 1 ≤ M
  pos : 0 < K
  path : ∀ᶠ i in atTop, Climb d (reference m x e i) (qs i) (contact p 0 m x)
    M K (e i) (A*g i) (ξ i) (τ/e i) (last ip m x e ρ i)

theorem Launch.travel (P : Launch h x a τ ρ A e g ξ qs) (J : Upper.Context h) :
    ∃ (B₀ : Bounds h a) (d : FactorsX B₀) (M K : ℝ), Travel d x τ ρ A M K e g ξ qs := by
  obtain ⟨B₀⟩ := bounds_exists J P.level
  obtain ⟨d⟩ := factorsX_exists B₀
  obtain ⟨M,hM,K,hK,hh⟩ := (P.fine.scale P.cost).clocks J d P.base P.time.2 P.phase
  refine ⟨B₀,d,M,K,P,hM,hK,?_⟩
  filter_upwards [hh,P.live,P.start] with i h₁ h₂ h₃
  have he := (h₂.first _ (left_mem_Icc.mpr h₂.order)).param
  exact ⟨⟨x,h.H.entry 0 x P.base _ he⟩,h₂,h₃,⟨h₁.1,h₁.2.1⟩,h₁.2.2.1,h₁.2.2.2⟩

def normV (m : Family) (x : Input) (e g ξ : ℕ → ℝ) (qs : ℕ → Run) (i : ℕ) (t : ℝ) :=
  (g i)⁻¹ • vx (reference m x e i) (qs i) (ξ i) t

def normU (m : Family) (x : Input) (e g ξ : ℕ → ℝ) (qs : ℕ → Run) (i : ℕ) (t : ℝ) :=
  (g i)⁻¹ • ux (reference m x e i) (qs i) (ξ i) t

lemma Travel.pre (P : Travel d x τ ρ A M K e g ξ qs) (ht : t ∈ Ico τ (contact p 0 m x).T) :
    ∀ᶠ i in atTop, t/e i ∈ Icc (τ/e i) (cutAt (contact p 0 m x) (e i) M) := by
  filter_upwards [P.fine.positive,P.fine.cut M ht.2] with i he hi
  exact ⟨div_le_div_of_nonneg_right ht.1 he.le,hi⟩

lemma Travel.tail (P : Travel d x τ ρ A M K e g ξ qs) (ht : t ∈ Ico τ (contact p 0 m x).T) :
    ∀ᶠ i in atTop, ∀ u ∈ Icc (t/e i) (last ip m x e ρ i),
      ‖normV m x e g ξ qs i u-normV m x e g ξ qs i (t/e i)‖ ≤
        (d.tail K*η (e i) + 10*d.slowCost*Real.sqrt ((contact p 0 m x).T-t))*A := by
  filter_upwards [P.fine.pos,P.pre ht,P.path] with i hi hp hq u hu
  have hb := hq.slow_tail hp hu
  rw [root,mul_div_cancel₀ _ hq.slab.eps.ne',← mul_assoc _ A] at hb
  rw [normV,normV,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hi),
    ← div_eq_inv_mul,div_le_iff₀ hi]
  exact hb

end FoldExit.Span
