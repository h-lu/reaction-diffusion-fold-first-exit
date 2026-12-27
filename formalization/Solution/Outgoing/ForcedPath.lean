module

public import Solution.Outgoing.LinearEvolution
public import Solution.Incoming.CoordinateEstimate

@[expose] public section

/-! # Coordinate equations with an error in the stable forcing -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Outgoing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming MeasureTheory
variable {p : Model} {n : ℕ} {A : ℝ → X →L[ℝ] X} {s t T C l d a b K : ℝ} {u v w : X}
    {y z f g F : ℝ → X} {Y Z : ℝ → ℝ → X}

def hasRates (p : Model) (y : ℝ → X) (t : ℝ) (v : X) :=
  ∀ j, HasDerivWithinAt (fun x => y x j) (-μ p j*y t j+v j) (Iic t) t

structure ForcedPath (p : Model) (n : ℕ) (A : ℝ → X →L[ℝ] X) (f y : ℝ → X) (l d : ℝ) : Prop where
  start : l ≤ 0
  nonneg : 0 ≤ d
  continuous : ContinuousOn y (Icc l 0)
  mean : ∀ t ∈ Icc l 0, avg (y t) = 0
  projected : ∀ t ∈ Icc l 0, proj n (y t) = y t
  rates : ∀ t ∈ Ioo l 0, ∃ u : X, hasRates p y t u ∧ ‖u-(f t+A t (y t))‖ ≤ d

lemma hasRates.of_lap (hy : HasDerivWithinAt y v (Iic t) t)
    (hl : lap p (y t) (v-u)) : hasRates p y t u := by
  intro j
  have h : HasDerivWithinAt (fun x => y x j) (v j) (Iic t) t :=
    (coordCLM j).hasFDerivAt.comp_hasDerivWithinAt t hy
  exact h.congr_deriv (by
    have hh : v j-u j = -μ p j*y t j := hl j
    linarith only [hh])

lemma hasRates.heat (h : hasRates p y s u) (hs : s < t) (j : ℕ) :
    HasDerivWithinAt (fun x => heat p (t-x) (y x) j) (heat p (t-s) u j) (Iic s) s := by
  have hh := (((hasDerivAt_id' s).const_sub t).const_mul (-μ p j)).exp
  have hd := hh.hasDerivWithinAt.mul (h j)
  refine HasDerivWithinAt.congr (hd.congr_deriv ?_) ?_ ?_
  · rw [heat_apply _ _ (sub_nonneg.mpr hs.le)]
    ring
  · intro x hx
    rw [heat_apply _ _ (sub_nonneg.mpr ((show x ≤ s from hx).trans hs.le))]
    rfl
  rw [heat_apply _ _ (sub_nonneg.mpr hs.le)]
  rfl

lemma rate_increment (hst : s ≤ t) (hd : 0 ≤ d) (hy : ContinuousOn y (Icc s t))
    (hv : y s = 0) (hf : ∀ a ∈ Ioo s t, ∃ u : X, hasRates p y a u ∧ ‖u‖ ≤ d) :
    ‖y t‖ ≤ d*(t-s) := by
  let w := fun x => heat p (t-x) (y x)
  have hw : ContinuousOn w (Icc s t) := continuousOn_heat_apply_pair p
    (continuousOn_const.sub continuousOn_id) (fun _ hx => sub_nonneg.mpr hx.2) hy
  have hu := coordinate_estimate (f := w) hst hd
    (fun j => (coordCLM j).continuous.comp_continuousOn hw) (by
      intro x hx
      obtain ⟨u,hr,hu⟩ := hf x hx
      exact ⟨_,(norm_heat_le p (sub_nonneg.mpr hx.2.le) u).trans hu,hr.heat hx.2⟩)
  have hz : heat p (t-s) 0 = 0 := by
    rw [← heatCLM_eq_heat p _ (sub_nonneg.mpr hst),map_zero]
  simpa only [w,sub_self,heat_zero,hv,hz,sub_zero] using hu

end FoldExit.Outgoing
