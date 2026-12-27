module

public import Solution.Match.FinalResidual

@[expose] public section

/-! # Convergence of the reference slow field at exit -/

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

def outputV (m : Family) (x : Input) (ε : ℝ) :=
  let r := m.run 0 ε x
  r.v r.t

lemma Passage.slow_end (P : Passage h x ys e g τ c v) :
    Tendsto (fun i => outputV m x (e i)) atTop (𝓝 (contact p 0 m x).v) := by
  have hp := P.seed
  obtain ⟨_,ha⟩ := hp.translated P.context P.range (half_lt_self P.range.1)
    (P.live _ (half_pos P.range.1)) c
  obtain ⟨_,_,_,_,hc⟩ := ha.travel P.context
  have hs : FinalControl (contact p 0 m x).T τ e (last ip m x e P.δ)
      (fun i => (reference m x e i).v) (contact p 0 m x).v :=
    (terminal_iff hp.before.2 hp.fine.positive).mpr (terminal_args hc P.context).snd_nhds
  obtain ⟨_,_,hb⟩ := P.pairs 1 ⟨one_pos,le_rfl⟩
  have hh := (((eta_at_zero.comp hp.fine.eps).pow 2).const_mul (radius+2)).const_mul P.Y
  simp only [Function.comp_def,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero] at hh
  refine Metric.tendsto_nhds.mpr fun γ hγ => ?_
  obtain ⟨t,ht,hd⟩ := hs _ (half_pos hγ)
  filter_upwards [hb,hd,hc.pre (Ioo_subset_Ico_self ht),hc.path,
    hh.eventually (gt_mem_nhds (half_pos hγ))] with i hi hj hk hq ht'
  obtain ⟨T,o,hh⟩ := hi
  have H := hh.right
  have h₁ := hj _ (right_mem_Icc.mpr (hk.2.trans hq.cut.2))
  have h₂ := ((H.displacement le_rfl le_rfl H.time.le).2.trans
    (mul_le_mul_of_nonneg_left (phase_span H.eps H.duration.2) (zero_le_one.trans H.one))).trans_lt ht'
  rw [dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add h₂ h₁).trans_eq (add_halves γ))

lemma strict_section (hw : Member W w) :
    HasStrictFDerivAt ((chart ip).U B.ρ) (sectionD (chart ip) (orbit m w) B) (orbit m w).v := by
  have hi := (W.chart.2.2.2.2.2.2 _ hw.lower_terminal.1 _ hw.section_size).1
  have hc : ContDiffAt ℝ 5 ((chart ip).U B.ρ) (orbit m w).v :=
    hi.2.2.2.2.1.comp (f:=fun v : X => (B.ρ,v)) _ (by fun_prop)
  rw [← hw.section_variation.fderiv]
  exact hc.hasStrictFDerivAt_fderiv (by norm_num)

end FoldExit.Match
