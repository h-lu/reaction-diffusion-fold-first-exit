module

public import Solution.Shift.ResponseSeed

public section

/-! # An initial segment with room for translations in either direction -/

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
variable {ys : ℕ → Input}

lemma Seed.early (P : Seed h x ys τ e g v) :
    ∀ᶠ i in atTop, ∀ t, τ/8 ≤ e i*t → e i*t ≤ 2*τ →
      Early h (τ/8) (e i) (perturbed m ys e i) t := by
  filter_upwards [P.live] with i hi t ht h₁
  have he := hi.2.1.1
  have hp := (div_pos P.level.1 he).le.trans ((div_le_iff₀' he).mpr ht)
  have hq := ((le_div_iff₀' he).mpr h₁).trans hi.2.2.2
  exact ⟨⟨⟨ys i,hi.1,rfl⟩,hi.2.1,⟨hp,hq⟩,ht⟩,h₁.trans (P.short.trans h.time.2)⟩

lemma Seed.window (P : Seed h x ys τ e g v) (c : ℝ) :
    ∀ᶠ i in atTop, EarlyPair h (τ/8) (e i) (perturbed m ys e i) (offset e g c i)
      (τ/2/e i) (τ/e i) := by
  have hh := (P.fine.limit.const_mul c).abs
  rw [mul_zero,abs_zero] at hh
  have hτ := P.time
  filter_upwards [P.early,P.fine.positive,hh.eventually (gt_mem_nhds
    (by positivity : 0 < τ/4))] with i hi he hc
  have hm (t : ℝ) (ht : t ∈ Icc (τ/2/e i) (τ/e i)) :
      τ/2 ≤ e i*t ∧ e i*t ≤ τ :=
    ⟨(div_le_iff₀' he).mp ht.1,(le_div_iff₀' he).mp ht.2⟩
  refine ⟨div_le_div_of_nonneg_right (half_lt_self hτ).le he.le,?_,?_⟩
  · intro t ht
    exact hi t (by linarith only [(hm _ ht).1,hτ]) (by linarith only [(hm _ ht).2,hτ])
  intro t ht
  have hd : e i*(t+offset e g c i) = e i*t+c*g i := by
    rw [offset,mul_add,mul_div_cancel₀ _ he.ne']
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hc
  exact hi _ (by linarith only [h₁,(hm _ ht).1,hτ,hd]) (by linarith only [h₂,(hm _ ht).2,hτ,hd])

lemma offset_size (he : 0 < ε) (hσ : 0 < σ) (c : ℝ) :
    ε * |c*σ/ε| = |c| * σ := by
  rw [abs_div,abs_of_pos he,mul_div_cancel₀ _ he.ne',abs_mul,abs_of_pos hσ]

lemma Seed.start (P : Seed h x ys τ e g v) (J : Upper.Context h) (c : ℝ) :
    ∃ A > (0:ℝ), startData p m x ys τ e g (offset e g c) A := by
  obtain ⟨B₀⟩ := bounds_exists J P.level
  obtain ⟨C,hC,hb⟩ := early_smoothing B₀ 2
  obtain ⟨L,hL,hf⟩ := P.fields
  refine ⟨C*|c|+L,by positivity,?_⟩
  filter_upwards [P.fine.eps.eventually (usual_eventually B₀),P.window c,hf,
    P.fine.pos] with i he hi hd hg
  have hp := hi.slab.eps
  have hh := hb he hi _ (right_mem_Icc.mpr hi.order) (by
    rw [mul_sub,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']
    norm_num
    linarith only [P.time])
  rw [offset,offset_size hp hg,← mul_assoc] at hh
  simp only [ux,vx,Pi.zero_apply,add_zero] at hd
  have hu := sob_add hh.fast hd.fast
  have hv := sob_add hh.slow hd.slow
  simp only [ux,vx,sub_add_sub_cancel,← add_mul] at hu hv
  exact ⟨hu,hv⟩

end FoldExit.Shift
