module

public import Solution.Remaining.RootSlope

@[expose] public section

/-! # Cancellation of the singular denominator in the derivative of the squared slope -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Remaining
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
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}

def meanFlow (ip : IncomingParams p) (n : ℕ) (v w : X) :=
  -fieldRate ip n v w / slope ip n v

def squareFlow (ip : IncomingParams p) (n : ℕ) (v w : X) :=
  2*(slope ip n v * mixedRate ip n v w - fieldRate ip n v w * curvature ip n v)

lemma slope_negative (hr : AtRoot ip n v) : slope ip n v < 0 := by
  rw [slope_eq hr.toRootField]
  exact (hr.lower.2.2.2.2.2.2 hr.positive).2.2

lemma mean_deriv (hr : AtRoot ip n (U t)) (hp : proj n w = w)
    (hd : HasDerivWithinAt U w (Iic t) t) :
    HasDerivWithinAt (fun r => low ip n (U r)) (meanFlow ip n (U t) w) (Iic t) t := by
  have hh := ((hr.lower.2.2.2.2.2.2 hr.positive).2.1.differentiableAt
    (by norm_num)).hasFDerivAt
  rw [meanFlow,slope_eq hr.toRootField,rate_eq hr.toRootField]
  exact (hh.comp_hasDerivWithinAt t hd).congr_deriv
    (fderiv_low_eq ip.rp.fc n hr.lower hr.positive hp)

lemma square_deriv (hr : AtRoot ip n (U t)) (hp : proj n w = w)
    (hd : HasDerivWithinAt U w (Iic t) t) :
    HasDerivWithinAt (fun r => slope ip n (U r)^2) (squareFlow ip n (U t) w) (Iic t) t := by
  have hx := domain_hist (point_mem hr.toRootField)
  obtain ⟨_,_,hf⟩ := (extended_control ip.rp.fc.fb.hL ip.rp.fc.fb.gp).vary_step
  have h₁ := (hf n _ hx).diff (by decide)
  have h₂ := h₁.hasFDerivAt.comp_hasDerivWithinAt t ((mean_deriv hr hp hd).prodMk hd)
  have he : ∀ a : ℝ, (a,w) = a • ((1:ℝ),(0:X))+((0:ℝ),w) := by intro a; simp
  change HasDerivWithinAt (fun r => slope ip n (U r))
    (fderiv ℝ (vary (meanMap ip.rp.fc) n) (point ip n (U t))
      (meanFlow ip n (U t) w,w)) _ _ at h₂
  rw [he,map_add,map_smul,smul_eq_mul] at h₂
  refine (h₂.pow 2).congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  change 2*slope ip n (U t)*(meanFlow ip n (U t) w*curvature ip n (U t)+mixedRate ip n (U t) w) = _
  have hs := (slope_negative hr).ne
  unfold squareFlow meanFlow
  field_simp
  ring

lemma slope_cont (h : Setup ip B m E b θ I) (n : ℕ) (hx : x ∈ ball p B) :
    ContinuousOn (fun t => slope ip n (slowPath p m n x t)) (Icc 0 (contact p n m x).T) := by
  have hr := input_red h.H n hx
  obtain ⟨_,_,hf⟩ := (extended_control ip.rp.fc.fb.hL ip.rp.fc.fb.gp).vary_step
  have hc := hr.red.2.2.2.1.prodMk hr.red.2.1.2.1
  intro t ht
  exact ((hf n _ (domain_hist (point_mem (hr.field t ht)))).diff
    (by decide)).continuousAt.comp_continuousWithinAt (f := fun s => point ip n (slowPath p m n x s)) (hc t ht)

end FoldExit.Remaining
