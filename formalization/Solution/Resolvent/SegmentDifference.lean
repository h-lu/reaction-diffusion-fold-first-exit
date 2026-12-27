module

public import Solution.Resolvent.SegmentBounds

public section

/-! # A common initial time with two independent initial values -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Resolvent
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

lemma translated_sub {l : ℕ} {u₀ v₀ : X} {f g u v : ℝ → X}
    (hu : mild p n 1 a (Icc a T) u₀ f u) (hv : mild p l 1 a (Icc a T) v₀ g v) :
    mild p 0 1 a (Icc a T) (u₀ - v₀) (fun r => f r - g r) (fun r => u r - v r) := by
  refine ⟨by simp [hu.1, hv.1], hu.2.1.sub hv.2.1, fun t ht => ?_⟩
  obtain ⟨_, hiu, hequ⟩ := hu.2.2 t ht
  obtain ⟨_, hiv, heqv⟩ := hv.2.2 t ht
  have hsub_pt : ∀ r ∈ uIcc a t,
      heat p (1 * (t - r)) (f r) - heat p (1 * (t - r)) (g r) = heat p (1 * (t - r)) (f r - g r) := by
    intro r hr; rw [uIcc_of_le ht.1] at hr
    have ht0 : 0 ≤ 1 * (t - r) := by linarith [hr.2]
    rw [← heatCLM_eq_heat p _ ht0, ← heatCLM_eq_heat p _ ht0, ← heatCLM_eq_heat p _ ht0, ← map_sub]
  refine ⟨proj_zero _,
    (hiu.sub hiv).congr (fun r hr => hsub_pt r (uIoc_subset_uIcc hr)), ?_⟩
  change u t - v t = _
  have ht0 : 0 ≤ 1 * (t - a) := by linarith [ht.1]
  have hhd : heat p (1 * (t - a)) (u₀ - v₀) = heat p (1 * (t - a)) u₀ - heat p (1 * (t - a)) v₀ := by
    rw [← heatCLM_eq_heat p _ ht0, ← heatCLM_eq_heat p _ ht0, ← heatCLM_eq_heat p _ ht0, map_sub]
  have hsub : (∫ r in a..t, heat p (1 * (t - r)) (f r)) -
      ∫ r in a..t, heat p (1 * (t - r)) (g r) =
      ∫ r in a..t, heat p (1 * (t - r)) (f r - g r) := by
    rw [← intervalIntegral.integral_sub hiu hiv]; exact intervalIntegral.integral_congr hsub_pt
  rw [hequ, heqv, hhd, ← hsub]; abel

end FoldExit.Resolvent
