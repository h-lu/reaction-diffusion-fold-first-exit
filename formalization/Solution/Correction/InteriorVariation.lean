module

public import Solution.Correction.InteriorSource

@[expose] public section

/-! # Repeated parabolic regularization of the first variation -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Correction
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
variable {H : Patch h}
variable {P' : ℝ → X}

def regularFactor (L a : ℝ) := L*3*Smoothing.factor a

lemma regularFactor_pos (hl : 0 < L) (ha : 0 < a) : 0 < regularFactor L a := by
  unfold regularFactor Smoothing.factor
  positivity

lemma regular_step (hl : Gain L) (ha : a ∈ Ioc (0:ℝ) 1) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (he : mild p n 1 0 (Icc 0 T) w V U) (hf : ContinuousOn V (Icc 0 T))
    (hu : ∀ s ∈ Icc 0 T, a/2 ≤ s → Sob p j (U s) C)
    (hb : ∀ s ∈ Icc 0 T, a/2 ≤ s → Sob p j (V s) M)
    (ht : t ∈ Icc 0 T) (ht' : a ≤ t) :
    Sob p (j+1) (U t) (regularFactor L a*(C+M)) := by
  refine (hl.interior (j := 0) (k := j) one_pos le_rfl ht ha (by rwa [one_mul]) hm he hf
    ?_ ?_ hc).mono (by unfold stepBound regularFactor; ring_nf; exact le_rfl)
  · intro s hs hs'
    rw [one_mul] at hs'
    simpa using hb s hs hs'
  intro s hs hs'
  rw [one_mul] at hs'
  simpa using hu s hs hs'

theorem Slice.variation (ha : Slice H a) (j : ℕ) :
    ∃ M > (0:ℝ), ∀ {n x Z P w}, Variation H n x Z P w →
      ∀ t ∈ Icc 0 H.d, a ≤ t → Sob p j (P t) M := by
  induction j generalizing a with
  | zero =>
    obtain ⟨M,hM,hp⟩ := H.variation_zero
    exact ⟨M,hM,fun r t ht _ => hp r t ht⟩
  | succ j ih =>
    obtain ⟨A,hA,hv⟩ := ih ha.half
    obtain ⟨K,hK,hd⟩ := ha.half.drift j
    obtain ⟨C,hC,hs⟩ := ha.half.source j
    obtain ⟨L,hL⟩ := gain_exists
    have := regularFactor_pos hL.1 ha.pos
    refine ⟨regularFactor L a*(A+(K*A+C)),by positivity,?_⟩
    intro n x Z P w r t ht ht'
    refine regular_step hL ⟨ha.pos,ha.width.one⟩ hA.le (by positivity) r.equation
      r.continuous (hv r) ?_ ht ht'
    intro s hs' hs''
    exact sob_add (hd (r.atTime hs') hs'' (r.projected hs') (hv r s hs' hs''))
      (hs (r.atTime hs') hs'')

lemma Slice.drive (ha : Slice H a) (j : ℕ) :
    ∃ M > (0:ℝ), ∀ {n x Z P w}, Variation H n x Z P w →
      ∀ t ∈ Icc 0 H.d, a ≤ t → Sob p j (drive ip m n x P t) M := by
  obtain ⟨A,hA,hv⟩ := ha.variation j
  obtain ⟨K,hK,hd⟩ := ha.drift j
  obtain ⟨C,hC,hs⟩ := ha.source j
  refine ⟨K*A+C,by positivity,?_⟩
  intro n x Z P w r t ht ht'
  exact sob_add (hd (r.atTime ht) ht' (r.projected ht) (hv r t ht ht')) (hs (r.atTime ht) ht')

end FoldExit.Correction
