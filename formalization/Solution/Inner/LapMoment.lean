module

public import Solution.Inner.HeatMoment

@[expose] public section

/-! # A uniform short-time estimate for the endpoint Laplacian -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {n : ℕ} {a s t d b R M : ℝ} {v w Z : X} {u f : ℝ → X}

def heatBound (p : Model) (v : X) (M : ℝ) : Prop :=
  ∀ d, 0 ≤ d → ‖heat p d v - v‖ ≤ Real.sqrt d * M

lemma lap_moment (hl : lap p (u t) Z)
    (hm : mild p n 1 s (Icc s t) v f u) (hc : ContinuousOn f (Icc s t))
    (hM : 0 ≤ M) (hd : 0 < d) (hs : s ≤ t-d)
    (hf : ∀ r ∈ Ioo (t-d) t, heatBound p (f r) M) :
    ‖Z - lapHeat p 1 d (u (t-d))‖ ≤ 2*M*Real.sqrt d := by
  let D := backwardLap p u Z t
  have ht : MapsTo (fun r : ℝ => t-r^2) (Icc 0 (Real.sqrt d)) (Icc s t) := by
    intro r hr
    have hr₂ := pow_le_pow_left₀ hr.1 hr.2 2
    rw [Real.sq_sqrt hd.le] at hr₂
    exact ⟨hs.trans (sub_le_sub_left hr₂ t),sub_le_self _ (sq_nonneg _)⟩
  have hdc (j : ℕ) : ContinuousOn (fun r => D r j) (Icc 0 (Real.sqrt d)) := by
    let e : X →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 j
    have hv := e.continuous.comp_continuousOn (hm.2.1.comp (by fun_prop) ht)
    simp only [D,backwardLap_apply hl]
    have he : Continuous (fun r : ℝ => -μ p j * Real.exp (-μ p j * r^2)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))
    exact he.continuousOn.mul hv
  have hb : ‖D (Real.sqrt d)-D 0‖ ≤ (2*M)*(Real.sqrt d-0) := by
    apply coordinate_estimate (Real.sqrt_nonneg _) (by positivity) hdc
    intro r hr
    have hr₂ := pow_lt_pow_left₀ hr.2 hr.1.le (by decide : 2 ≠ 0)
    rw [Real.sq_sqrt hd.le] at hr₂
    have hx := sub_lt_sub_left hr₂ t
    refine ⟨(2*r) • heatGenerator p (r^2) (f (t-r^2)),
      generator_bound hr.1 (hf _ ⟨hx,sub_lt_self _ (sq_pos_of_pos hr.1)⟩),?_⟩
    exact fun j => (backwardLap_deriv hl hm hc hr.1 (hs.trans_lt hx) j).hasDerivWithinAt
  rw [norm_sub_rev]
  simpa [D,backwardLap,(Real.sqrt_pos.mpr hd).ne',Real.sq_sqrt hd.le] using hb

end FoldExit.Inner
