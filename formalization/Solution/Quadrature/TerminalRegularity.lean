module

public import Solution.Quadrature.FullArc

public section

/-! # Smooth dependence of the terminal graph correction -/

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

lemma field_sob (J : Bounds d₀) (j : ℕ) :
    ∃ C ≥ slowDensityCost J.N J.P J.Q, ∀ z : Test d₀, ∀ t ∈ Ioc 0 (width z 0),
      Sob p j (field z 0 t) (C/t^2) := by
  obtain ⟨A,hA,ha⟩ := full_difference J j
  obtain ⟨K,hK,hk⟩ := (test_slope J.F d₀).2 j
  have hK' := one_pos.trans_le hK
  refine ⟨max (slowDensityCost J.N J.P J.Q) (8*A+4*K),le_max_left _ _,fun z t ht => ?_⟩
  have hv := J.density z 0
  have hp := ht.1
  have hu := ht.2.trans (J.extent z 0).2
  have ht₂ := sq_pos_of_pos hp
  have he : t^2/4 ≤ curvature z 0*t := by
    nlinarith only [mul_le_mul_of_nonneg_left hu hp.le,
      mul_le_mul_of_nonneg_right hv.fold.1 hp.le]
  refine (sob_sub (sob_smul (ha z t (Ioc_subset_Icc_self ht)) (speedAt z 0 t)⁻¹)
    (sob_smul (hk z) (curvature z 0*t)⁻¹)).mono ?_
  rw [abs_of_pos (inv_pos.mpr (hv.pos ht)),abs_of_pos
    (inv_pos.mpr (mul_pos hv.kpos hp))]
  refine (add_le_add (mul_le_mul_of_nonneg_right
    (inv_anti₀ (by positivity) (hv.lower t ht)) hA.le)
    (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) he) hK'.le)).trans ?_
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le_max_right _ _) ht₂.le)
  rw [inv_div,inv_div]
  ring

lemma increment_regular (J : Bounds d₀) :
    regularFamily p (fun z : Test d₀ => increment z 0) := by
  apply regular_of
  intro j
  obtain ⟨C,hC,hc⟩ := field_sob J ((j+j)+(j+j))
  have ht := (field_cost J).trans_le hC
  refine ⟨2*C,by positivity,fun z => ?_⟩
  exact sob_accumulated ⟨(J.positive z 0).le,(J.extent z 0).2⟩
    (J.density z 0).slow ht.le hC (hc z)

theorem terminal_smooth (J : Bounds d₀) (Q : Selection h f) :
    SmoothPair p Test.rate (fun z : Test d₀ => terminal Q z z.n) (fun z => terminal Q z 0) :=
  ⟨terminal_pair J Q,((test_velocities d₀).2.smul (arrival_pair J Q)).add
    ((entry_pair J.F d₀ Q).full.add ((shift_pair J).full.add (increment_regular J)))⟩

theorem terminal_section (J : Bounds d₀) (Q : Selection h f) :
    SmoothPair p Test.rate
      (fun z : Test d₀ => sectionD (chart ip z.n) (stage z z.n) B (f z.n z.x).2.1)
      (fun z => sectionD (chart ip 0) (stage z 0) B (f 0 z.x).2.1) := by
  apply section_pair
  exact (terminal_smooth J Q).congr (fun z => (terminal_eq Q z z.n).symm)
    (fun z => (terminal_eq Q z 0).symm)

end FoldExit.Quadrature
