module

public import Solution.Remaining.SlopeSystem

@[expose] public section

/-! # Backward recovery of the relative slope from the squared slope -/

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

def meanCost (L : ℝ) := (2*L+1)*Real.exp (exponent L)

lemma meanCost_pos (hl : 0 < L) : 0 < meanCost L := by unfold meanCost; positivity

lemma SlopeSystem.mean_bound (S : SlopeSystem a T δ L F G) (hs : s ∈ Icc a T) :
    |F s| ≤ meanCost L*δ := by
  let K := exponent L
  let w := weight K T
  have hk : 0 < K := exponent_pos S.pos
  have hc : ContinuousOn (fun x => |F x| / w x) (Icc a T) :=
    S.mean.abs.div (weight_cont K T).continuousOn (fun t _ => (weight_pos _ _ _).ne')
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨s,hs⟩ hc
  let M := |F t|/w t
  have hp : 0 ≤ M := div_nonneg (abs_nonneg _) (weight_pos _ _ _).le
  have hb (x : ℝ) (hx : x ∈ Icc a T) : |F x| ≤ M*w x :=
    (div_le_iff₀ (weight_pos _ _ _)).mp (hm hx)
  have he : M*w t = |F t| := div_mul_cancel₀ _ (weight_pos _ _ _).ne'
  have hl := S.pos
  have hd := S.scale
  have h₁ : M*w t ≤ L*δ + (δ+M)/2*w t := he.trans_le (S.envelope hp hb ht)
  have h₂ : M ≤ (2*L+1)*δ := by
    apply le_of_mul_le_mul_right _ (weight_pos K T t)
    have hv := le_mul_of_one_le_right (mul_pos hl hd).le (weight_one hk.le T t)
    change L*δ ≤ L*δ*w t at hv
    linarith only [h₁,hv]
  have hw : w s ≤ Real.exp K := Real.exp_le_exp.mpr (mul_le_of_le_one_right hk.le
    (Real.sqrt_le_one.mpr ((sub_le_sub_left hs.1 T).trans S.time)))
  exact (hb s hs).trans ((mul_le_mul h₂ hw (weight_pos _ _ _).le (by positivity)).trans_eq
    (by unfold meanCost K; ring))

lemma SlopeSystem.squared_bound (S : SlopeSystem a T δ L F G) (hs : s ∈ Icc a T) :
    |G s| ≤ (L*(1+meanCost L))*δ*(T-s) := by
  rw [mul_assoc L,add_mul,one_mul]
  exact S.distance hs (mul_nonneg (meanCost_pos S.pos).le S.scale.le)
    (fun _ ht => S.mean_bound ⟨hs.1.trans ht.1.le,ht.2.le⟩)

lemma slope_relative (hα : 0 < α) (hr : 0 < r)
    (hu : α*Real.sqrt r ≤ -d₁) (hv : α*Real.sqrt r ≤ -d₂)
    (hb : |d₁^2-d₂^2| ≤ C*r) :
    |d₁-d₂| ≤ C/α * Real.sqrt r := by
  have hs := Real.sqrt_pos.mpr hr
  have hx : α*Real.sqrt r ≤ |d₁+d₂| := by
    have := mul_pos hα hs
    linarith only [hu,hv,this,neg_le_abs (d₁+d₂)]
  apply le_of_mul_le_mul_right _ (mul_pos hα hs)
  refine (mul_le_mul_of_nonneg_left hx (abs_nonneg (d₁-d₂))).trans ?_
  rw [← abs_mul,mul_comm (d₁-d₂),← sq_sub_sq]
  exact hb.trans_eq (by field_simp; rw [Real.sq_sqrt hr.le])

end FoldExit.Remaining
