module

public import Solution.Quadrature.GraphValues

public section

/-! # Comparison of reaction fields evaluated along the graph -/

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
variable {J : Bounds d₀}
variable {W₀ : Type} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  {f₁ f₂ : ℝ → W₀}

lemma mean_zero_pair (hu : SmoothPair p s₀ V₁ V₂) :
    SmoothPair p s₀ (fun i => FoldExit.Q (V₁ i)) (fun i => FoldExit.Q (V₂ i)) := by
  obtain ⟨A,hA,hb⟩ := hu.pair
  refine ⟨⟨A,hA,fun i => ⟨(norm_Q_le _).trans (hb i).1,(norm_Q_le _).trans (hb i).2.1,
    (q_dist _ _).trans (hb i).2.2⟩⟩,?_⟩
  intro j
  obtain ⟨C,hC,hc⟩ := hu.full j
  exact ⟨C,hC,fun i => sob_Q (hc i)⟩

lemma reaction_pair (hR : Region ip R) (hf : regularOn φ R)
    (hu : SmoothPair p s₀ V₁ V₂) (hv : SmoothPair p s₀ Y₁ Y₂)
    (hl : ∀ i, Range p R ip.R_inc 0 (V₁ i) (Y₁ i))
    (hr : ∀ i, Range p R ip.R_inc 0 (V₂ i) (Y₂ i)) :
    SmoothPair p s₀ (fun i => react p φ 0 (V₁ i) (Y₁ i))
      (fun i => react p φ 0 (V₂ i) (Y₂ i)) := by
  constructor
  · obtain ⟨A,hA,ha⟩ := hu.pair
    obtain ⟨C,hC,hc⟩ := hv.pair
    obtain ⟨M,hM,hm⟩ := tame_reaction ip.rp.fc.fb.hL hf 0 ip.hR_inc_pos.le hR.cover
    obtain ⟨L,hL,hb⟩ := field_lip ip.rp.fc.fb.hL hf ip.hR_inc_pos.le hR.cover 0
      (add_pos hA hC).le
    have hw₁ (i) : Fields p 0 (V₁ i) (Y₁ i) (A+C) :=
      ⟨sob_zero.mpr ((ha i).1.trans (le_add_of_nonneg_right hC.le)),
       sob_zero.mpr ((hc i).1.trans (le_add_of_nonneg_left hA.le))⟩
    have hw₂ (i) : Fields p 0 (V₂ i) (Y₂ i) (A+C) :=
      ⟨sob_zero.mpr ((ha i).2.1.trans (le_add_of_nonneg_right hC.le)),
       sob_zero.mpr ((hc i).2.1.trans (le_add_of_nonneg_left hA.le))⟩
    have hs (i) : 0 ≤ s₀ i := hu.pair.nn i
    refine pair_of (mul_pos (one_pos.trans_le hM) (add_pos one_pos (add_pos hA hC)))
      (fun i => ⟨(hm (hl i).small (hl i).fast (hl i).slow (hw₁ i).fast (hw₁ i).slow).norm,
        (hm (hr i).small (hr i).fast (hr i).slow (hw₂ i).fast (hw₂ i).slow).norm⟩)
      (mul_pos hL (add_pos hA hC)) ?_
    intro i
    rw [mul_assoc,add_mul]
    exact (hb (hr i) (hl i) (hw₂ i) (hw₁ i)
      ⟨sob_zero.mpr ((ha i).2.2.trans (le_add_of_nonneg_right (mul_nonneg hC.le (hs i)))),
       sob_zero.mpr ((hc i).2.2.trans (le_add_of_nonneg_left (mul_nonneg hA.le (hs i))))⟩).norm
  apply regular_of
  intro j
  obtain ⟨A,hA,ha⟩ := hu.full j
  obtain ⟨C,hC,hc⟩ := hv.full j
  obtain ⟨M,hM,hm⟩ := tame_reaction ip.rp.fc.fb.hL hf j ip.hR_inc_pos.le hR.cover
  have ha' := one_pos.trans_le hA
  have hc' := one_pos.trans_le hC
  refine ⟨M*(1+(A+C)),mul_pos (one_pos.trans_le hM) (by positivity),?_⟩
  intro i
  exact hm (hr i).small (hr i).fast (hr i).slow
    ((ha i).mono (le_add_of_nonneg_right hc'.le)) ((hc i).mono (le_add_of_nonneg_left ha'.le))

lemma slow_pair (hi : Inputs gp s₀ c₁ c₂ V₁ V₂) : SmoothPair p s₀ V₁ V₂ := by
  obtain ⟨C,hC,hb⟩ := hi.close
  exact ⟨⟨C,hC,fun i => ⟨(norm_snd_le _).trans (hb i).1,(norm_snd_le _).trans (hb i).2.1,
    (norm_snd_le _).trans (hb i).2.2⟩⟩,hi.full⟩

end FoldExit.Quadrature
