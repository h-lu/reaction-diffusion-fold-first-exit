module

public import Solution.Match.ReferenceEnd

@[expose] public section

/-! # All three fields of the normalized exit response -/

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

def imageGap (ip : IncomingParams p) (B : Box) (m : Family) (x : Input)
    (ys : ℕ → Input) (e : ℕ → ℝ) (i : ℕ) :=
  (chart ip).U B.ρ (outputV m (ys i) (e i))-(chart ip).U B.ρ (outputV m x (e i))

lemma Passage.image_limit (P : Passage h x ys e g τ c v) (hw : Member W (down p x.2)) :
    Tendsto (fun i => (g i)⁻¹ • imageGap ip B m x ys e i) atTop
      (𝓝 (sectionD (chart ip) (contact p 0 m x) B v)) := by
  have ht := P.terminal.snd_nhds
  have hh : ∀ᶠ i in atTop, ‖outputV m (ys i) (e i)-outputV m x (e i)‖ ≤ (‖v‖+1)*g i := by
    filter_upwards [ht.norm.eventually (gt_mem_nhds (lt_add_one _)),P.seed.fine.pos]
      with i hi hg
    exact denormalize hg hi.le
  have hd := moving_secants (strict_section hw) P.seed.fine.limit P.seed.fine.pos
    P.slow_end (by positivity) hh (V:=fun _ => v) (tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_iff_norm_sub_tendsto_zero.mp ht))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_zero_iff_norm_tendsto_zero.mp hd)

lemma Passage.fast_end (P : Passage h x ys e g τ c v) (hw : Member W (down p x.2)) :
    Tendsto (fun i => (g i)⁻¹ • endFast m x ys e i) atTop
      (𝓝 (sectionD (chart ip) (contact p 0 m x) B v)) := by
  have ht := P.remainder.add (P.image_limit hw)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [P.hit] with i hi
  rw [← smul_add,remainderAt,residualX,exitShift,add_sub_cancel,remPath,remPath,
    Transport.residual,Transport.residual,refU,refU,← mean,← mean,hi.1,hi.2,
    sub_sub_sub_comm]
  exact congrArg ((g i)⁻¹ • ·) (sub_add_cancel _ _)

def quotient (m : Family) (x : Input) (ys : ℕ → Input) (e g : ℕ → ℝ) (i : ℕ) : Exit :=
  (g i)⁻¹ • (actual 0 m (e i) (ys i)-actual 0 m (e i) x)

theorem passage_limit (J : Upper.Context h) (hw : B.δ < W.radius)
    (R₁ : Linearized W (down p x.2)) (u : X)
    (P : Seed h x ys τ e g (R₁.path (QCLM u) τ)) :
    Tendsto (quotient m x ys e g) atTop (𝓝 (baseD R₁ u)) := by
  obtain ⟨H⟩ := passage_exists J hw R₁ u P
  have ht := H.terminal
  have hu := H.fast_end (ball_member h.hh hw P.base)
  refine (ht.fst_nhds.prodMk_nhds (ht.snd_nhds.prodMk_nhds hu)).congr'
    (Eventually.of_forall fun i => ?_)
  rw [quotient,actual,actual,Run.exit,Run.exit,Prod.mk_sub_mk,Prod.smul_mk,smul_eq_mul,
    ← div_eq_inv_mul,← mul_sub]
  rfl

end FoldExit.Match
