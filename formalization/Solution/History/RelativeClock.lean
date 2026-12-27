module

public import Solution.History.RelativeVelocity

@[expose] public section

/-! # Comparing elapsed times across unequal terminal displacements -/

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

def lip (ρ : ℝ) := ((ρ/2)^2/8)⁻¹

lemma lip_pos (hρ : 0 < B.ρ) : 0 < lip B.ρ := by unfold lip; positivity

lemma cap_bound (J : Bounds d₀) (z : Test d₀) (hl : z.active l) :
    clockMap z l (width z l)-clockMap z l (common z) ≤ lip B.ρ*|width z z.n-width z 0| := by
  have hc : B.ρ/2 ≤ common z := le_min (J.extent z _).1 (J.extent z _).1
  have hw : width z l-common z ≤ |width z z.n-width z 0| := by
    unfold common
    have he := abs_nonneg (width z z.n-width z 0)
    have hm := le_abs_self (width z z.n-width z 0)
    have hn := neg_le_abs (width z z.n-width z 0)
    rw [min_def]
    rcases hl with rfl|rfl <;> split <;> linarith only [he,hm,hn]
  have hs : Icc (common z) (width z l) ⊆ Ioc 0 (width z l) :=
    fun _ hy => ⟨(J.common_pos z).trans_le hy.1,hy.2⟩
  have hρ := h.H.hρ
  have hv := scalar_majorant (c:=clockMap z l) (h:=fun y => lip B.ρ*y)
    (common_le z hl) (fun y hy => (clock_rate J (hs hy)).continuousAt.continuousWithinAt)
    (continuous_const.mul continuous_id).continuousOn (by
      intro y hy
      have ht := hs (Ioo_subset_Icc_self hy)
      refine ⟨_,_,clock_rate J ht,(hasDerivAt_id' y).const_mul _,?_⟩
      rw [mul_one,lip]
      exact inv_anti₀ (by positivity) ((div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (half_pos hρ).le (hc.trans hy.1.le) 2) (by norm_num)).trans
          ((J.density z l).lower _ ht)))
  rw [← mul_sub] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left hw (lip_pos hρ).le)

lemma common_clock (J : Bounds d₀) (hk : z₀.active k) (hl : z₀.active l)
    (hv : Relative z₀ k l C) (hx : a ∈ Ioc 0 (common z₀)) :
    clockMap z₀ l (common z₀)-clockMap z₀ l a ≤
    (1+C*z₀.rate)*(clockMap z₀ k (common z₀)-clockMap z₀ k a) := by
  have hs : Icc a (common z₀) ⊆ Ioc 0 (common z₀) := fun _ hy => ⟨hx.1.trans_le hy.1,hy.2⟩
  have hd (i) (hi : z₀.active i) (y) (hy : y ∈ Icc a (common z₀)) :=
    clock_rate J (z₀:=z₀) (k:=i) (Ioc_subset_Ioc_right (common_le z₀ hi) (hs hy))
  rw [mul_sub]
  refine scalar_majorant (h:=fun y => (1+C*z₀.rate)*clockMap z₀ k y) hx.2
    (fun y hy => (hd l hl y hy).continuousAt.continuousWithinAt)
    (fun y hy => ((hd k hk y hy).const_mul _).continuousAt.continuousWithinAt) ?_
  intro y hy
  have ht := Ioo_subset_Icc_self hy
  exact ⟨_,_,hd l hl y ht,(hd k hk y ht).const_mul _,hv y (hs ht)⟩

lemma distance_ordered (J : Bounds d₀) (z : Test d₀) (hk : z.active k) (hl : z.active l)
    (hv : Relative z k l C) (hc : 0 < C) (ha : a ∈ Ioc 0 (width z k))
    (hb : r ∈ Ioc 0 (width z l)) (he : a ≤ r)
    (ht : clockMap z k a-clockMap z k (width z k) = t)
    (hr : clockMap z l r-clockMap z l (width z l) = t)
    (hw : a ≤ common z) :
    |a-r| ≤ 3*J.N*(lip B.ρ*|width z z.n-width z 0|+C*z.rate*(-t)) := by
  have hx : a ∈ Ioc 0 (width z l) := ⟨ha.1,he.trans hb.2⟩
  have h₁ := common_clock J hk hl hv ⟨ha.1,hw⟩
  have h₂ := clock_mono J z k ⟨J.common_pos z,common_le z hk⟩
    ⟨J.positive z k,le_rfl⟩ (common_le z hk)
  have h₃ := cap_bound J z hl
  have h₄ := (test_inputs d₀).close.nn z
  have hn := one_pos.trans_le J.one
  refine ((J.density z l).inverse (J.extent z l).2 hx hb).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  change |clockMap z l a-clockMap z l r| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr (clock_mono J z l hx hb he))]
  linarith only [h₁,h₃,hr,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1+C*z.rate by positivity),
    congrArg ((1+C*z.rate)*·) ht]

end FoldExit.History
