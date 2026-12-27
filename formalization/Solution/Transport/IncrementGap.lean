module

public import Solution.Transport.UniformLift

public section

/-! # A joint increment estimate with no additive Taylor remainder -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Transport
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T e σ L D₀ : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
  {r r' : Run} {h : Setup ip B m E b θ I} {H : OperatorWindow ip}

variable {z₁ z₂ w₁ w₂ : JointDomain} {f : JointDomain → X}

lemma segment_inside (hz : ‖z₁‖ < R) (hw : ‖w₁‖ < R) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖mix z₁ w₁ t‖ < R :=
  (mix_norm (a := z₁) (b := w₁) (le_max_left _ _) (le_max_right _ _) ht).trans_lt
    (max_lt hz hw)

lemma segment_deriv (z w : JointDomain) (s : ℝ) : HasDerivAt (mix z w) (w-z) s := by
  have h := (((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id' s)).smul_const z).add
    ((hasDerivAt_id' s).smul_const w)
  simp only [zero_sub,neg_smul,one_smul,neg_add_eq_sub] at h
  exact h

lemma segment_gap (hz : ‖z₁-z₂‖ ≤ C) (hw : ‖w₁-w₂‖ ≤ C) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖mix z₁ w₁ t-mix z₂ w₂ t‖ ≤ C := by
  rw [show mix z₁ w₁ t-mix z₂ w₂ t = mix (z₁-z₂) (w₁-w₂) t by
    simp only [mix,smul_sub]; abel]
  exact mix_norm hz hw ht

lemma segment_step (h : DerivativeBall f R L) (hl : 0 ≤ L)
    (hz₁ : ‖z₁‖ < R) (hw₁ : ‖w₁‖ < R) (hz₂ : ‖z₂‖ < R) (hw₂ : ‖w₂‖ < R)
    (hz : ‖z₁-z₂‖ ≤ C) (hw : ‖w₁-w₂‖ ≤ C)
    (hu : ‖w₁-z₁‖ ≤ A) (hv : ‖w₂-z₂‖ ≤ A) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖fderiv ℝ f (mix z₁ w₁ t) (w₁-z₁) - fderiv ℝ f (mix z₂ w₂ t) (w₂-z₂)
      - fderiv ℝ f z₁ (w₁-z₁-(w₂-z₂))‖ ≤ 3*L*A*C := by
  let d₁ := fderiv ℝ f (mix z₁ w₁ t)
  let d₂ := fderiv ℝ f (mix z₂ w₂ t)
  let d := fderiv ℝ f z₁
  have h₁ := segment_inside hz₁ hw₁ ht
  have h₂ := segment_inside hz₂ hw₂ ht
  have hh : ‖mix z₁ w₁ t-z₁‖ ≤ A := by
    rw [show mix z₁ w₁ t-z₁ = t • (w₁-z₁) by
      simp only [mix,smul_sub,sub_smul,one_smul]; abel,norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hu
  have hd : ‖w₁-z₁-(w₂-z₂)‖ ≤ C+C := by
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add hw hz)
  have he : ‖d₁-d‖ ≤ L*A := (h.lip _ _ h₁ hz₁).trans (mul_le_mul_of_nonneg_left hh hl)
  have he' : ‖d₁-d₂‖ ≤ L*C := (h.lip _ _ h₁ h₂).trans
    (mul_le_mul_of_nonneg_left (segment_gap hz hw ht) hl)
  rw [show d₁ (w₁-z₁) - d₂ (w₂-z₂) - d (w₁-z₁-(w₂-z₂)) =
    (d₁-d) (w₁-z₁-(w₂-z₂)) + (d₁-d₂) (w₂-z₂) by simp only [sub_apply,map_sub]; abel]
  exact (norm_add_le _ _).trans ((add_le_add
    (((d₁-d).le_opNorm _).trans (mul_le_mul he hd (norm_nonneg _) ((norm_nonneg _).trans he)))
    (((d₁-d₂).le_opNorm _).trans (mul_le_mul he' hv (norm_nonneg _) ((norm_nonneg _).trans he')))).trans_eq
      (by ring))

lemma increment_gap (h : DerivativeBall f R L) (hl : 0 ≤ L)
    (hz₁ : ‖z₁‖ < R) (hw₁ : ‖w₁‖ < R) (hz₂ : ‖z₂‖ < R) (hw₂ : ‖w₂‖ < R)
    (hz : ‖z₁-z₂‖ ≤ C) (hw : ‖w₁-w₂‖ ≤ C)
    (hu : ‖w₁-z₁‖ ≤ A) (hv : ‖w₂-z₂‖ ≤ A) :
    ‖f w₁ - f z₁ - (f w₂-f z₂) - fderiv ℝ f z₁ (w₁-z₁-(w₂-z₂))‖ ≤ 3*L*A*C := by
  let D := fderiv ℝ f z₁ (w₁-z₁-(w₂-z₂))
  let g := fun t => f (mix z₁ w₁ t) - f (mix z₂ w₂ t) - t • D
  have hd (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt g
      (fderiv ℝ f (mix z₁ w₁ s) (w₁-z₁) - fderiv ℝ f (mix z₂ w₂ s) (w₂-z₂) - D) s := by
    have hd₁ := (h.diff _ (segment_inside hz₁ hw₁ hs)).hasFDerivAt.comp_hasDerivAt s
      (segment_deriv _ _ s)
    have hd₂ := (h.diff _ (segment_inside hz₂ hw₂ hs)).hasFDerivAt.comp_hasDerivAt s
      (segment_deriv _ _ s)
    have hx := (hd₁.sub hd₂).sub ((hasDerivAt_id' s).smul_const D)
    rw [one_smul] at hx
    exact hx
  have hmv := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le (f := g)
    (fun s hs => (hd s hs).differentiableAt) (fun s hs => by
      rw [(hd s hs).deriv]
      exact segment_step h hl hz₁ hw₁ hz₂ hw₂ hz hw hu hv hs)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [g,mix,sub_self,zero_smul,zero_add,sub_zero,one_smul,add_zero,norm_one,mul_one] at hmv
  rw [sub_sub_sub_comm (f w₁),sub_right_comm]
  exact hmv

end FoldExit.Transport
