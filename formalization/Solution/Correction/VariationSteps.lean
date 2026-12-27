module

public import Solution.Correction.InteriorForcing

@[expose] public section

/-! # A diffusion step for the difference of the two first variations -/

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

lemma decrease_loss (hl : Gain L) (ha : a ∈ Ioc (0:ℝ) 1) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (he : mild p n 1 0 (Icc 0 T) w V U) (hf : ContinuousOn V (Icc 0 T))
    (hu : ∀ s ∈ Icc 0 T, a/2 ≤ s → ‖lower p (j+1) (U s)‖ ≤ C)
    (hb : ∀ s ∈ Icc 0 T, a/2 ≤ s → ‖lower p (j+1) (V s)‖ ≤ M)
    (ht : t ∈ Icc 0 T) (ht' : a ≤ t) :
    ‖lower p j (U t)‖ ≤ regularFactor L a*(C+M) := by
  have hh := regular_step hl ha hc hm (lower_mild zero_le_one he (j+1))
    ((lower p (j+1)).continuous.comp_continuousOn hf)
    (fun s hs hs' => sob_zero.mpr (hu s hs hs')) (fun s hs hs' => sob_zero.mpr (hb s hs hs')) ht ht'
  have hv := (lower_low p (show 0+1 ≤ j+1 by omega) _ _).mp hh
  rwa [show j+1-(0+1) = j by omega] at hv

def gapAt (H : Patch h) (a : ℝ) (j : ℕ) (C : ℝ) :=
  ∀ {n x Z Z' P P' w w'}, Leakage.Large p n → tiny p B.b b x →
    Variation H n x Z P w → Variation H 0 x Z' P' w' →
    ∀ t ∈ Icc 0 H.d, a ≤ t → ‖lower p j (P' t-P t)‖ ≤ C*scale p n

lemma gapAt.drive (hg : gapAt H a j C) (ha : Slice H a) (hc : 0 < C) (hj : j ≤ order p+2) :
    ∃ M > (0:ℝ), ∀ {n x Z Z' P P' w w'}, Leakage.Large p n → tiny p B.b b x →
      Variation H n x Z P w → Variation H 0 x Z' P' w' → ∀ t ∈ Icc 0 H.d, a ≤ t →
      ‖lower p j (Correction.drive ip m 0 x P' t-Correction.drive ip m n x P t)‖ ≤ M*scale p n := by
  obtain ⟨A,hA,hv⟩ := ha.variation (tailOrder p)
  obtain ⟨K,hK,hd⟩ := ha.pair_drift (add_pos hA hc)
  obtain ⟨L,hL,hs⟩ := ha.pair_source
  refine ⟨K+L,by positivity,?_⟩
  intro n x Z Z' P P' w w' hn hy r r' t ht ht'
  have hi : Interior H a n x t := ⟨r.atTime ht,ht',hy,hn⟩
  have hp := InteriorPair.of_bounds (hv r t ht ht') (hv r' t ht ht') hc.le
    (hg hn hy r r' t ht ht')
  exact ((hd hi hj (r.projected ht) hp).add (hs hi hj)).gap

lemma gapAt.step (hg : gapAt H (a/2) (j+1) C) (ha : Slice H a) (hc : 0 < C)
    (hj : j+1 ≤ order p+2) : ∃ K > (0:ℝ), gapAt H a j K := by
  obtain ⟨M,hM,hb⟩ := gapAt.drive hg ha.half hc hj
  obtain ⟨L,hL⟩ := gain_exists
  refine ⟨regularFactor L a*(C+M),mul_pos (regularFactor_pos hL.1 ha.pos) (add_pos hc hM),?_⟩
  intro n x Z Z' P P' w w' hn hy r r' t ht ht'
  have hm := Incoming.mild_sub r'.equation (unrestricted r.equation)
  have hf : ContinuousOn (fun s => Correction.drive ip m 0 x P' s -
      Correction.drive ip m n x P s) (Icc 0 H.d) := r'.continuous.sub r.continuous
  have hs := scale_pos p n
  rw [mul_assoc (regularFactor L a),add_mul C]
  have hx := decrease_loss (a := a) (j := j) (U := fun s => P' s-P s)
    (V := fun s => Correction.drive ip m 0 x P' s-Correction.drive ip m n x P s)
    hL ⟨ha.pos,ha.width.one⟩ (mul_nonneg hc.le hs.le) (mul_nonneg hM.le hs.le)
    hm hf (hg hn hy r r') (hb hn hy r r') ht ht'
  exact hx

theorem Slice.variation_gap (ha : Slice H a) (hj : j ≤ order p+2) :
    ∃ K > (0:ℝ), gapAt H a j K := by
  induction hj using Nat.decreasingInduction generalizing a with
  | self =>
    obtain ⟨K,hK,hg⟩ := H.variation_gap
    refine ⟨K,hK,?_⟩
    intro n x Z Z' P P' w w' hn _ r r' t ht _
    exact (hg hn r r' t ht).trans_eq (mul_comm _ _)
  | of_succ j hj ih =>
    obtain ⟨C,hc,hg⟩ := ih ha.half
    exact hg.step ha hc hj

theorem Slice.strong_gap (ha : Slice H a) :
    ∃ C > (0:ℝ), ∀ {n x Z Z' P P' w w'}, Leakage.Large p n → tiny p B.b b x →
      Variation H n x Z P w → Variation H 0 x Z' P' w' →
      ∀ t ∈ Icc 0 H.d, a ≤ t → ‖P' t-P t‖ ≤ C*scale p n := by
  obtain ⟨C,hc,hg⟩ := ha.variation_gap (Nat.zero_le _)
  exact ⟨C,hc,fun hn hy r r' t ht ht' => by simpa only [lower_zero] using hg hn hy r r' t ht ht'⟩

end FoldExit.Correction
