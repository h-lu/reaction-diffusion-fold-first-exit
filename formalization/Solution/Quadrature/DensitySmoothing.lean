module

public import Solution.Quadrature.ExitSlowCoordinate

public section

/-! # Spatial interpolation for integrals on the full outgoing arc -/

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

lemma sob_midpoint (h₀ : ‖w‖ ≤ C) (h₁ : Sob p (j+j) w A) :
    Sob p j w (Real.sqrt (C*A)) := by
  have hc := (norm_nonneg _).trans h₀
  refine ⟨Real.sqrt_nonneg _,fun N => ?_⟩
  rw [Real.sq_sqrt (mul_nonneg hc h₁.nn)]
  have hlow := (sob_zero (p:=p) |>.mpr h₀).finite N
  have hhigh := h₁.finite N
  simp only [weights,pow_zero,one_mul] at hlow
  simp only [weights,pow_add,← sq] at hhigh
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range N)
    (fun i => w i) (fun i => q p i^j * w i)
  simp only [mul_pow] at hcs
  refine le_trans (le_of_eq ?_) (hcs.trans (mul_le_mul
    (Real.sqrt_le_iff.mpr ⟨hc,hlow⟩) (Real.sqrt_le_iff.mpr ⟨h₁.nn,hhigh⟩)
    (Real.sqrt_nonneg _) hc))
  exact Finset.sum_congr rfl fun i _ => by ring

lemma sob_root_loss (ht : 0 < t) (h₀ : ‖w‖ ≤ C)
    (h₁ : Sob p ((j+j)+(j+j)) w (C/t^2)) :
    Sob p j w (C*(Real.sqrt t)⁻¹) := by
  have hc := (norm_nonneg _).trans h₀
  have hh := sob_midpoint h₀ h₁
  rw [← mul_div_assoc,← sq,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hc,Real.sqrt_sq ht.le] at hh
  have hv := sob_midpoint h₀ hh
  rw [← mul_div_assoc,← sq,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hc,div_eq_mul_inv] at hv
  exact hv

lemma root_weight (hd : 0 ≤ d) :
    IntervalIntegrable (fun x => (Real.sqrt x)⁻¹) volume 0 d ∧
    (∫ x in (0:ℝ)..d, (Real.sqrt x)⁻¹) = 2*Real.sqrt d := by
  have he : ∀ x ∈ uIcc (0:ℝ) d, x^(-(1/2:ℝ)) = (Real.sqrt x)⁻¹ := by
    rw [uIcc_of_le hd]
    intro x hx
    rw [Real.rpow_neg hx.1,Real.sqrt_eq_rpow]
  exact ⟨(intervalIntegral.intervalIntegrable_rpow' (r := -(1/2:ℝ)) (by norm_num)).congr
    (fun x hx => he x (uIoc_subset_uIcc hx)), by
      rw [← intervalIntegral.integral_congr he,integral_rpow (Or.inl (by norm_num :
        (-1:ℝ) < -(1/2:ℝ))),show -(1/2:ℝ)+1 = 1/2 by norm_num,← Real.sqrt_eq_rpow,
        ← Real.sqrt_eq_rpow,Real.sqrt_zero]
      ring⟩

lemma sob_accumulated (hd : d ∈ Icc (0:ℝ) 1) (hf : BoundedDensity V d A)
    (hc : 0 ≤ C) (h₀ : A ≤ C)
    (hv : ∀ t ∈ Ioc (0:ℝ) d, Sob p ((j+j)+(j+j)) (V t) (C/t^2)) :
    Sob p j (accumulated V d) (2*C) := by
  apply of_lift
  intro N
  obtain ⟨hi,he⟩ := root_weight hd.1
  rw [accumulated,← (lift p N j).intervalIntegral_comp_comm (hf.integral (right_mem_Icc.mpr hd.1))]
  refine (intervalIntegral.norm_integral_le_of_norm_le hd.1 ?_ (hi.const_mul C)).trans ?_
  · exact Eventually.of_forall fun t ht =>
      lift_bound (sob_root_loss ht.1 ((hf.bound t ht).trans h₀) (hv t ht)) N
  rw [intervalIntegral.integral_const_mul,he]
  nlinarith only [mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hd.2) hc]

end FoldExit.Quadrature
