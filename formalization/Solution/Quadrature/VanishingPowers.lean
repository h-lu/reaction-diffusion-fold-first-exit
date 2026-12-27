module

public import Solution.Quadrature.PointInputs

@[expose] public section

/-! # Integrating a vanishing bound from the left endpoint -/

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

lemma vanish_step {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {u v : ℝ → D}
    (hc : 0 ≤ C) (hu : u 0 = 0) (hd : ∀ x ∈ Icc 0 t, HasDerivAt u (v x) x)
    (hv : ∀ x ∈ Icc 0 t, ‖v x‖ ≤ C*x^j) :
    ∀ x ∈ Icc 0 t, ‖u x‖ ≤ C*x^(j+1) := by
  intro x hx
  have hs : Icc 0 x ⊆ Icc 0 t := Icc_subset_Icc_right hx.2
  have hb (y) (hy : y ∈ Icc 0 x) : ‖v y‖ ≤ C*x^j :=
    (hv y (hs hy)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1 hy.2 j) hc)
  have he := (convex_Icc (0:ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := u) (f' := v) (fun y hy => (hd y (hs hy)).hasDerivWithinAt)
    hb (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1)
  simpa only [hu,sub_zero,Real.norm_of_nonneg hx.1,pow_succ,mul_assoc] using he

structure Jet3 (f : ℝ → ℝ) (t k : ℝ) (f₁ f₂ f₃ : ℝ → ℝ) : Prop where
  zero : f 0 = 0
  first : f₁ 0 = 0
  second : f₂ 0 = 2*k
  slope : ∀ x ∈ Icc 0 t, HasDerivAt f (f₁ x) x
  change : ∀ x ∈ Icc 0 t, HasDerivAt f₁ (f₂ x) x
  rate : ∀ x ∈ Icc 0 t, HasDerivAt f₂ (f₃ x) x

lemma compare_jets {f g f₁ f₂ f₃ g₁ g₂ g₃ : ℝ → ℝ} (hf : Jet3 f t a f₁ f₂ f₃)
    (hg : Jet3 g t b g₁ g₂ g₃) (hc : 0 ≤ C) (hb : ∀ x ∈ Icc 0 t, ‖f₃ x-g₃ x‖ ≤ C) :
    ∀ x ∈ Icc 0 t, ‖(f x-a*x^2)-(g x-b*x^2)‖ ≤ C*x^3 := by
  have h₂ := vanish_step (t := t) (j := 0) (u := fun x => (f₂ x-2*a)-(g₂ x-2*b))
    (v := fun x => f₃ x-g₃ x) hc (by simp [hf.second,hg.second])
    (fun x hx => ((hf.rate x hx).sub_const _).sub ((hg.rate x hx).sub_const _))
    (fun x hx => by simpa using hb x hx)
  have h₁ := vanish_step (u := fun x => (f₁ x-2*a*x)-(g₁ x-2*b*x)) hc
    (by simp [hf.first,hg.first]) (by
      intro x hx
      simpa only [mul_one] using! ((hf.change x hx).sub ((hasDerivAt_id' x).const_mul (2*a))).sub
        ((hg.change x hx).sub ((hasDerivAt_id' x).const_mul (2*b)))) h₂
  refine vanish_step (u := fun x => (f x-a*x^2)-(g x-b*x^2)) hc
    (by simp [hf.zero,hg.zero]) ?_ h₁
  intro x hx
  have hd (a : ℝ) : HasDerivAt (fun y => a*y^2) (2*a*x) x :=
    (((hasDerivAt_id' x).pow 2).const_mul a).congr_deriv (by norm_num; ring)
  exact ((hf.slope x hx).sub (hd a)).sub ((hg.slope x hx).sub (hd b))

end FoldExit.Quadrature
