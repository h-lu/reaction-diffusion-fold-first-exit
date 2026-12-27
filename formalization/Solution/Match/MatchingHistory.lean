module

public import Solution.Match.MatchedPassage

@[expose] public section

/-! # Comparison times for a prescribed final displacement -/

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

def actualGap (q r : Run) := q.t-r.t

lemma Close.select {t₀ : ℝ} (P : Close p B ε δ Y L q r s t c σ γ T o v)
    (hy : t₀ ∈ Icc t r.t) :
    ∃ x ∈ Icc T q.t, |ε*(o x-t₀)| ≤ γ*σ ∧
      |ε*(x-(t₀+actualGap q r))| ≤ 3*(γ*σ) := by
  have he := P.left.eps
  have hs := P.clock.first.2
  have h₁ : max (o T) t₀ ∈ Icc (o T) (o q.t) :=
    ⟨le_max_left _ _,(max_le hs hy.2).trans_eq P.clock.last.symm⟩
  obtain ⟨x,hx,hm⟩ := intermediate_value_Icc P.start.2 P.clock.cont h₁
  have hp : 0 ≤ γ*σ := (abs_nonneg _).trans P.time
  have h₂ : |ε*(o x-t₀)| ≤ γ*σ := by
    rw [hm,abs_of_nonneg (mul_nonneg he.le (sub_nonneg.mpr (le_max_right _ _)))]
    rw [← max_sub_sub_right,sub_self]
    rcases le_total (o T-t₀) 0 with h₃|h₃
    · rwa [max_eq_right h₃,mul_zero]
    rw [max_eq_left h₃]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hy.1) he.le).trans P.advance
  refine ⟨x,hx,h₂,?_⟩
  have ha := P.timing x hx
  rw [timeGap] at ha
  unfold actualGap
  obtain ⟨h₃,h₄⟩ := abs_le.mp P.time
  obtain ⟨h₅,h₆⟩ := abs_le.mp h₂
  obtain ⟨h₇,h₈⟩ := abs_le.mp ha
  rw [abs_le]
  constructor <;> linarith only [h₃,h₄,h₅,h₆,h₇,h₈]

lemma Close.old_gap (P : Close p B ε δ Y L q r s t c σ γ T o v) (y : ℝ) :
    |ε*((y+c*σ/ε)-(y+actualGap q r))| ≤ γ*σ := by
  rw [add_sub_add_left_eq_sub,mul_sub,mul_div_cancel₀ _ P.left.eps.ne',abs_sub_comm]
  exact P.time

lemma Passage.late (P : Passage h x ys e g τ c v) :
    ∀ᶠ i in atTop, τ/8/e i ≤ τ/e i+exitShift m x ys e i := by
  have hh := P.terminal.fst_nhds.mul P.seed.fine.limit
  rw [mul_zero] at hh
  have hs : Tendsto (fun i => e i*exitShift m x ys e i) atTop (𝓝 0) :=
    hh.congr' (P.seed.fine.pos.mono fun _ hi => div_mul_cancel₀ _ hi.ne')
  filter_upwards [P.seed.fine.positive,hs.eventually (lt_mem_nhds
    (by linarith only [P.seed.time] : τ/8-τ < 0))] with i he hi
  rw [div_le_iff₀' he,mul_add,mul_div_cancel₀ _ he.ne']
  linarith only [hi]

lemma Passage.hit (P : Passage h x ys e g τ c v) :
    ∀ᶠ i in atTop, mean (Shift.perturbed m ys e i) (Shift.perturbed m ys e i).t = B.ρ ∧
      mean (reference m x e i) (reference m x e i).t = B.ρ := by
  obtain ⟨_,_,hb⟩ := P.pairs 1 ⟨one_pos,le_rfl⟩
  filter_upwards [hb] with i hi
  obtain ⟨_,_,hh⟩ := hi
  exact ⟨hh.left.hit,hh.right.hit⟩

end FoldExit.Match
