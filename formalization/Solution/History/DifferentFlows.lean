module

public import Solution.History.WeightedPulse

public section

/-! # Difference inequality for stable flows with two different projections -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.History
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
variable {J : Quadrature.Bounds d₀}
variable {W₀ : Type} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  {f₁ f₂ : ℝ → W₀}
open FoldExit.Quadrature
variable {o : ℝ → ℝ} {Z₀ : ℝ → ℝ → X} {z₀ : Test d₀}
open FoldExit.Outgoing
variable {D₀' : Tracks d₀ f}
variable (D : Tracks d₀ f)
variable {L₁ L₂ : ℝ → X →L[ℝ] X}

lemma damp_difference (hu : avg u = 0) (hv : avg v = 0) (ht : 0 ≤ t) :
    ‖heat p t u-heat p t v‖ ≤ Real.exp (-μ p 1*t)*‖u-v‖ := by
  rw [← heatCLM_eq_heat p _ ht,← heatCLM_eq_heat p _ ht,← map_sub,heatCLM_eq_heat]
  refine heat_mean_zero p ?_ ht
  change avg u-avg v = 0
  rw [hu,hv,sub_self]

lemma difference_kernel (h₁ : StableFlow p n L₁) (h₂ : StableFlow p k L₂)
    (ht : t ≤ 0) (hx : s ≤ t)
    (hb : ‖L₁ s v - L₂ s v‖ ≤ A) :
    ‖heat p (t-s) (L₁ s u)-heat p (t-s) (L₂ s v)‖ ≤
      Real.exp (-μ p 1*(t-s))*(A+μ p 1/2*‖u-v‖) := by
  have hs := hx.trans ht
  refine (damp_difference (h₁.mean _ hs _) (h₂.mean _ hs _) (sub_nonneg.mpr hx)).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [add_comm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (L₁ s v) _).trans (add_le_add ?_ hb)
  rw [← map_sub]
  exact ((L₁ s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h₁.bound s hs) (norm_nonneg _))

lemma difference_decay (h₁ : StableFlow p n L₁) (h₂ : StableFlow p k L₂)
    (hu : Evolves p n L₁ s u U) (hv : Evolves p k L₂ s v V)
    (hu₀ : avg u = 0) (hv₀ : avg v = 0) (ht : t ∈ Icc s 0)
    (hc : ContinuousOn G (Icc s 0)) (hb : ∀ x ∈ Icc s 0, ‖L₁ x (V x)-L₂ x (V x)‖ ≤ G x) :
    ‖U t-V t‖ ≤ Real.exp (-μ p 1*(t-s))*‖u-v‖ +
      ∫ x in s..t, Real.exp (-μ p 1*(t-x))*(G x+μ p 1/2*‖U x-V x‖) := by
  obtain ⟨_,hi,he⟩ := hu.2.2 t ht
  obtain ⟨_,hj,hf⟩ := hv.2.2 t ht
  simp only [one_mul] at hi hj he hf
  rw [he,hf,add_sub_add_comm,← intervalIntegral.integral_sub hi hj]
  refine (norm_add_le _ _).trans
    (add_le_add (damp_difference hu₀ hv₀ (sub_nonneg.mpr ht.1)) ?_)
  have hr : Icc s t ⊆ Icc s 0 := Icc_subset_Icc_right ht.2
  have ha : ContinuousOn (fun x => Real.exp (-μ p 1*(t-x))*(G x+μ p 1/2*‖U x-V x‖))
      (Icc s t) := by
    exact (ContinuousOn.mul (by fun_prop) (hc.add
      (continuousOn_const.mul (hu.cont.sub hv.cont).norm))).mono hr
  exact intervalIntegral.norm_integral_le_of_norm_le ht.1
    (ae_of_all _ fun x hx => difference_kernel h₁ h₂ ht.2 hx.2 (hb x (hr (Ioc_subset_Icc_self hx))))
    (ha.intervalIntegrable_of_Icc ht.1)

end FoldExit.History
