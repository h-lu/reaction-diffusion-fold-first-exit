module

public import Solution.Match.MatchLimit

@[expose] public section

/-! # Uniform matched estimates for a sequence of physical exit pairs -/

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

structure Passage (h : Setup ip B m E b θ I) (x : Input) (ys : ℕ → Input)
    (e g : ℕ → ℝ) (τ c : ℝ) (v : X) where
  seedValue : X
  seed : Seed h x ys τ e g seedValue
  context : Upper.Context h
  δ : ℝ
  Y : ℝ
  L : ℝ
  range : δ ∈ Ioc (0:ℝ) 1
  live : ∀ ρ > (0:ℝ), liveTo ip m x ys e 0 ρ
  pairs : ∀ γ ∈ Ioc (0:ℝ) 1, ∃ ρ ∈ Ioo (0:ℝ) δ, ∀ᶠ i in atTop,
    pairedAt ip B m x ys e g δ Y L ρ c γ v i

lemma passage_exists (J : Upper.Context h) (hw : B.δ < W.radius)
    (R₁ : Linearized W (down p x.2)) (u : X)
    (P : Seed h x ys τ e g (R₁.path (QCLM u) τ)) :
    Nonempty (Passage h x ys e g τ (timeD R₁ u) (fieldD R₁ u)) := by
  obtain ⟨δ,hδ,Y,hY,L,hL,hb⟩ := twins J P hw
  exact ⟨⟨_,P,J,δ,Y,L,hδ,fun _ hρ => live_phase J P hw hρ,
    fun _ hγ => pairing J hw R₁ u P hδ hY hL hb hγ⟩⟩

def exitShift (m : Family) (x : Input) (ys : ℕ → Input) (e : ℕ → ℝ) (i : ℕ) :=
  (Shift.perturbed m ys e i).t-(reference m x e i).t

def endSlow (m : Family) (x : Input) (ys : ℕ → Input) (e : ℕ → ℝ) (i : ℕ) :=
  let r := reference m x e i
  let q := Shift.perturbed m ys e i
  q.v q.t-r.v r.t

def endFast (m : Family) (x : Input) (ys : ℕ → Input) (e : ℕ → ℝ) (i : ℕ) :=
  let r := reference m x e i
  let q := Shift.perturbed m ys e i
  q.u q.t-r.u r.t

lemma Passage.terminal (P : Passage h x ys e g τ c v) :
    Tendsto (fun i => (e i*exitShift m x ys e i/g i,(g i)⁻¹ • endSlow m x ys e i))
      atTop (𝓝 (c,v)) := by
  refine Metric.tendsto_nhds.mpr fun γ hγ => ?_
  let d := min (γ/3) 1
  have hd : d ∈ Ioc (0:ℝ) 1 := ⟨lt_min (by positivity) one_pos,min_le_right _ _⟩
  have h₁ : 2*d < γ := by linarith only [min_le_left (γ/3) 1,hγ]
  obtain ⟨ρ,_,hb⟩ := P.pairs d hd
  filter_upwards [hb,P.seed.fine.pos] with i hi hg
  obtain ⟨T,o,hh⟩ := hi
  have ht : |e i*exitShift m x ys e i-c*g i| ≤ d*g i := hh.time
  have hv : ‖endSlow m x ys e i-g i • v‖ ≤ 2*d*g i := hh.outcome
  rw [Prod.dist_eq,Real.dist_eq,dist_eq_norm,max_lt_iff]
  dsimp only
  rw [show e i*exitShift m x ys e i/g i-c = (e i*exitShift m x ys e i-c*g i)/g i by
    rw [sub_div,mul_div_cancel_right₀ _ hg.ne'],abs_div,
    abs_of_pos hg]
  refine ⟨((div_le_iff₀ hg).mpr ht).trans_lt (by linarith only [hd.1,h₁]),?_⟩
  have hy := normalize hg hv
  rw [smul_sub,inv_smul_smul₀ hg.ne'] at hy
  exact hy.trans_lt h₁

end FoldExit.Match
