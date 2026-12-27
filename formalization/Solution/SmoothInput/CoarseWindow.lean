module

public import Solution.SmoothInput.CoarseComparison

@[expose] public section

/-! # One positive parameter window with simultaneous control for every rank -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.SmoothInput
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Sensitivity FoldExit.Sampling FoldExit.Separation
variable {W : Domain ip B m} {J : Upper.Context h} {lam : Option ℝ} {hl : 0 < p.L}
  {z z' : ℕ → X} {uₙ : ℕ → X} {T M E' σ : ℝ} {R : ℕ → X → ℝ → Exit}
variable {U : Set X} {F : ℕ → X → ℝ → Exit}
variable {A : Airy} {D : ℕ → Input → Exit} {Y : ℝ} {r₁ r₂ : Run}

structure Interval (h : Setup ip B m E b θ I) (E' : ℝ) : Prop where
  range : E' ∈ Ioc 0 E
  family : realizes p B m E'
  series : ∃ D, expansion p B m AiryAsymp.standardAiry D E'
  control : ∃ Y > (0:ℝ), ∀ ε ∈ Ioo 0 E', SmoothInput.control h ε Y

lemma interval_exists (J : Upper.Context h) :
    ∃ E' > (0:ℝ), Interval h E' := by
  obtain ⟨d,hd,c,_,ha⟩ := J.box.full h.hh J.space J.op
  obtain ⟨hu,_,_,hx⟩ := ha _ le_rfl _ le_rfl
  obtain ⟨r,hr,hc⟩ := J.box.crosses h.hh J.space J.op
  obtain ⟨Y,hy,ht⟩ := terminal_drift J
  obtain ⟨s,hs,hg⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' h.H.hE).mp
    (ht.and (physical_rise J.box h.hh J.space J.op))
  let K := min d (min r s)
  have hk : K ∈ Ioc 0 d := ⟨lt_min hd.1 (lt_min hr.1 hs),min_le_left _ _⟩
  refine ⟨K,hk.1,⟨hk.1,hk.2.trans hd.2⟩,Upper.restrict_realizes hu hk,
    ⟨c,Upper.restrict_expansion hx hk.2⟩,Y,hy,?_⟩
  intro ε he
  have hb := (lt_min_iff.mp (lt_min_iff.mp he.2).2)
  obtain ⟨ht',ho⟩ := hg ⟨he.1,hb.2⟩
  exact ⟨ho,fun n x hx => ⟨(hc n x hx ε ⟨he.1,hb.1⟩).1,ht' n x hx⟩⟩

lemma Interval.param (q : Interval h E') (he : ε ∈ Ioo 0 E') : ε ∈ Ioo 0 E :=
  ⟨he.1,he.2.trans_le q.range.2⟩

lemma Interval.restrict (q : Interval h E') (he : r ∈ Ioc 0 E') : Interval h r := by
  obtain ⟨D,hx⟩ := q.series
  obtain ⟨Y,hy,hc⟩ := q.control
  exact ⟨⟨he.1,he.2.trans q.range.2⟩,Upper.restrict_realizes q.family he,
    ⟨D,Upper.restrict_expansion hx he.2⟩,Y,hy,fun _ ht => hc _ ⟨ht.1,ht.2.trans_le he.2⟩⟩

end FoldExit.SmoothInput
