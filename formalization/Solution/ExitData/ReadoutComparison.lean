module

public import Solution.ExitData.ContactSolution

@[expose] public section

/-! # The projected elliptic solve and the stable scalar coefficient -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.ExitData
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

lemma transform_pair (hu : SmoothPair p Test.rate U₁ U₂) :
    SmoothPair p Test.rate (fun z : Test d₀ => transform z z.n (U₁ z))
      (fun z => transform z 0 (U₂ z)) := by
  obtain ⟨d⟩ := clocks_exist h
  have hv : SmoothPair p Test.rate (fun z : Test d₀ => nullAt ip z.n (stage z z.n))
      (fun z => nullAt ip 0 (stage z 0)) := by
    refine ⟨test_compare d₀ (d.compare (sample_null h (p.h+1))),regular_of ?_⟩
    intro j
    obtain ⟨A,hA,ha⟩ := smooth_null h j
    exact ⟨A,hA,fun z => ha 0 _ z.member⟩
  exact hu.sub (hv.smul hu.avg)

lemma consistency (d₀ : RangeData h) :
    SmoothPair p Test.rate (fun z : Test d₀ => forcing z z.n (solution z 0))
      (fun z => forcing z 0 (solution z 0)) :=
  transform_pair ((load_pair d₀).add (partialU_pair
    (repeat_pair (fun z => (test_pos z).le) (solution_regular d₀))))

lemma solution_fixed (z : Test d₀) (k : ℕ) :
    solution z k = -negLapInv p ip.rp.fc.fb.hL (forcing z k (solution z k)) := by
  obtain ⟨hm,hl⟩ := solution_data z k
  exact (eq_negLapInv_of_lap ip.rp.fc.fb.hL hm hl).trans (map_neg _ _)

lemma solution_gap (z : Test d₀) :
    ‖solution z z.n-solution z 0‖ ≤ 2*(μ p 1)⁻¹*
      ‖forcing z z.n (solution z 0)-forcing z 0 (solution z 0)‖ := by
  let D := solution z z.n-solution z 0
  let J := forcing z z.n (solution z 0)-forcing z 0 (solution z 0)
  let N := negLapInv p ip.rp.fc.fb.hL
  have he : D = -N (transform z z.n (partialU z z.n D)) + -N J := by
    calc
      D = -N (forcing z z.n (solution z z.n)) - -N (forcing z 0 (solution z 0)) :=
        congrArg₂ (· - ·) (solution_fixed z z.n) (solution_fixed z 0)
      _ = _ := by simp only [D,J,forcing,map_add,map_sub]; abel
  have h₃ : ‖N J‖ ≤ (μ p 1)⁻¹*‖J‖ :=
    (N.le_opNorm J).trans (mul_le_mul_of_nonneg_right (norm_negLapInv_le _) (norm_nonneg _))
  have ht := (congrArg norm he).le.trans (norm_add_le _ _)
  rw [norm_neg,norm_neg] at ht
  obtain ⟨ha,hv⟩ := (input_red h.H z.n z.member).contact_domain
  have hh := norm_stableContr_le ip.rp.fc.fb.hL ip.rp.fc.fb.gp z.n ha hv
  have h₄ : ‖N (transform z z.n (partialU z z.n D))‖ ≤ 1/2*‖D‖ :=
    (ContinuousLinearMap.le_opNorm _ D).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  change ‖D‖ ≤ 2*(μ p 1)⁻¹*‖J‖
  linarith

lemma solution_pair (d₀ : RangeData h) :
    SmoothPair p Test.rate (fun z : Test d₀ => solution z z.n) (fun z => solution z 0) := by
  obtain ⟨A,hA,ha⟩ := solution_size d₀
  obtain ⟨K,hK,hb⟩ := (consistency d₀).pair
  have := mu_pos ip.rp.fc.fb.hL one_pos
  refine ⟨pair_of hA ha (by positivity : 0 < 2*(μ p 1)⁻¹*K) ?_,solution_regular d₀⟩
  intro z
  rw [mul_assoc]
  exact (solution_gap z).trans (mul_le_mul_of_nonneg_left (hb z).2.2 (by positivity))

abbrev response (z : Test d₀) (k : ℕ) :=
  readout p k (chart ip k) (stage z k) (solution z k)

theorem response_pair (d₀ : RangeData h) :
    paired Test.rate (fun z : Test d₀ => response z z.n) (fun z => response z 0) :=
  ((partialU_pair (solution_pair d₀)).add (partialE_pair d₀)).avg

end FoldExit.ExitData
