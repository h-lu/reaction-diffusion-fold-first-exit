module

public import Solution.Accuracy.JointLower
public import Solution.Inner.PassageData

@[expose] public section

/-! # A lower Taylor estimate along a segment -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Wave
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate MeasureTheory
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t s T C c K E : ℝ} {n k : ℕ} {x y : Input} {m : Family} {z z' : Contact}
    {r r' : Run} {v w : X} {u u' f g : ℝ → X} {d : ℝ → ℝ}
variable {R L M a b δ α l σ : ℝ} {u₀ v₀ : X}

abbrev Point := ℝ × ℝ × ℝ

def hessian (f : Reaction) (z : Point) := fderiv ℝ (fderiv ℝ f) z

lemma monotone_derivative {F G : ℝ → ℝ}
    (h : ∀ s ∈ Icc a b, HasDerivAt F (G s) s) (hg : ∀ s ∈ Icc a b, 0 ≤ G s) :
    MonotoneOn F (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun _ hs => (h _ hs).continuousAt.continuousWithinAt)
    (fun _ hs => (h _ (interior_subset hs)).differentiableAt.differentiableWithinAt)
  intro s hs
  rw [(h s (interior_subset hs)).deriv]
  exact hg s (interior_subset hs)

lemma quadratic_lower {F G H : ℝ → ℝ}
    (h : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt F (G s) s)
    (h' : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt G (H s) s)
    (hl : ∀ s ∈ Icc (0:ℝ) 1, 2*c ≤ H s) :
    c ≤ F 1 - F 0 - G 0 := by
  have hm := monotone_derivative (fun s hs => (h' s hs).sub ((hasDerivAt_id' s).const_mul (2*c)))
    (fun s hs => sub_nonneg.mpr (by simpa only [mul_one] using hl s hs))
  have hh (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) := ((h s hs).sub ((hasDerivAt_id' s).const_mul (G 0))).sub
    (((hasDerivAt_id' s).pow 2).const_mul c)
  have hp : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ G s - G 0 * 1 - c * (↑(2:ℕ) * s ^ (2-1) * 1) := by
    intro s hs
    have he := hm (left_mem_Icc.mpr zero_le_one) hs hs.1
    norm_num at he ⊢
    linarith only [he]
  have hl' := monotone_derivative hh hp (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_le_one
  norm_num at hl'
  linarith only [hl']

lemma hessian_lower {f : Reaction} {x y : Point} (hx : ‖x‖ < R) (hy : ‖y‖ < R)
    (hd : ∀ z, ‖z‖ < R → ContDiffAt ℝ ∞ f z)
    (hl : ∀ z, ‖z‖ < R → 2*c ≤ hessian f z (y-x) (y-x)) :
    c ≤ f y - f x - fderiv ℝ f x (y-x) := by
  let z : ℝ → Point := fun s => x + s • (y-x)
  have hz (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ‖z s‖ < R := by
    rw [← mem_ball_zero_iff,show z s = (1-s) • x + s • y by dsimp [z]; module]
    exact (convex_ball (0:Point) R) (mem_ball_zero_iff.mpr hx)
      (mem_ball_zero_iff.mpr hy) (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have dz (s : ℝ) : HasDerivAt z (y-x) s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (y-x)).const_add x
  have h := quadratic_lower (c := c) (F := fun s => f (z s)) (G := fun s => fderiv ℝ f (z s) (y-x))
    (fun s hs => ((hd _ (hz s hs)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (dz s))
    (fun s hs => ((((hd _ (hz s hs)).fderiv_right (by simp : (1:WithTop ℕ∞)+1 ≤ ∞)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s (dz s)).clm_apply (hasDerivAt_const s (y-x)))
    (fun s hs => by simp only [ContinuousLinearMap.map_zero,add_zero]; exact hl _ (hz s hs))
  simpa [z] using h

lemma fast_hessian (ha : admissible p) : hessian p.f 0 (1,0,0) (1,0,0) = 2 := by
  let z : ℝ → Point := fun s => (s,0,0)
  have hz (s : ℝ) : HasDerivAt z (1,0,0) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s (0,0))
  have h : (fun s => fderiv ℝ p.f (z s) (1,0,0)) =ᶠ[𝓝 0] deriv (fun s => p.f (s,0,0)) := by
    filter_upwards [((hz 0).continuousAt.tendsto.eventually ha.2.2.choose_spec.2)] with s hs
    exact ((contDiffAt_f_reaction hs.1.1).differentiableAt (by simp) |>.hasFDerivAt
      |>.comp_hasDerivAt s (hz s)).deriv.symm
  have hf : ContDiffAt ℝ ∞ p.f (z 0) := contDiffAt_f_reaction ha.2.2.choose_spec.2.self_of_nhds.1.1
  have hd : HasDerivAt (fun s => fderiv ℝ p.f (z s) (1,0,0))
      (hessian p.f 0 (1,0,0) (1,0,0)) 0 := by
    have h₁ := (((hf.fderiv_right (by simp : (1:WithTop ℕ∞)+1 ≤ ∞)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt 0 (hz 0)).clm_apply (hasDerivAt_const 0 (1,0,0))
    simpa only [map_zero,add_zero] using! h₁
  have ht := (hd.congr_of_eventuallyEq h.symm).deriv
  have h₂ := d11_f_eq_two ha
  rw [iteratedDeriv_succ,iteratedDeriv_one] at h₂
  exact ht.symm.trans h₂

end FoldExit.Wave
