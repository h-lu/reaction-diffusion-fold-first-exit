module

public import Solution.Sensitivity.ReducedDomain

@[expose] public section

/-! # The linear equation and its square-root estimate along PDE trajectories -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Sensitivity
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation MeasureTheory
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family}
  {w w' v v' u u' y ξ η : X} {g : Chart} {z z' : Contact}
  {T S t s c b σ r δ d K L A C M E a ε : ℝ} {n j k : ℕ}
  {f f' U V Z : ℝ → X} {G : ℝ → X →L[ℝ] X} {D : LagBall ip}
  {ι : Type} {l : Filter ι}
variable {W : Domain ip B m}

lemma Member.red (h : Member W w) : reduced p 0 (graph ip) (orbit m w) w :=
  h.window.red

lemma Member.equation (h : Member W w) :
    mild p 0 1 0 (Icc 0 (orbit m w).T) w
      (fun t => reaction ip ((orbit m w).path t)) (orbit m w).path := by
  have he := h.red.2.1
  rwa [proj_zero] at he

lemma Member.height (h : Member W w) (ht : t ∈ Ico 0 (orbit m w).T) :
    ((orbit m w).T-t)/8 ≤ (graph ip).height ((orbit m w).path t) := by
  by_cases hh : B.b/4 ≤ t
  · change _ ≤ (buildChart ip.rp.fc 0).height _
    linarith only [(h.tube.path t ⟨hh,ht.2⟩).2.2.2,ht.2]
  have hx : t ≤ B.b/2 := by linarith only [W.level.1,hh]
  change _ ≤ (buildChart ip.rp.fc 0).height _
  linarith only [(h.window.strip t ⟨ht.1,hx⟩).2.1,W.level.1,h.window.hi,ht.1]

lemma Member.regular (h : Member W w) (ht : t ∈ Ico 0 (orbit m w).T) :
    ContDiffAt ℝ 2 (reaction ip) ((orbit m w).path t) :=
  slow_twice ip.rp.fc.fb.hL W.chart (h.red.2.2.1 t (Ico_subset_Icc_self ht))
    (h.red.2.2.2.2.1 t ht)

lemma Member.generator (h : Member W w) :
    Generator (orbit m w).T (2*W.op.linear) (coefficient ip (orbit m w)) := by
  have ha := W.op.linear_pos
  refine ⟨h.time,by positivity,?_,?_⟩
  · intro t ht
    exact ((h.regular ht).fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).continuousAt
      |>.comp_continuousWithinAt ((h.equation.2.1.mono Ico_subset_Icc_self) t ht)
  intro t ht u
  have hr := sub_pos.mpr ht.2
  have hr' := (sub_le_self _ ht.1).trans h.time.2
  have ht' := Ico_subset_Icc_self ht
  have hf := h.window.field t ht'
  have hh : ((orbit m w).T-t)/2/4 ≤ (graph ip).height ((orbit m w).path t) := by
    linarith only [h.height ht]
  have hb := slow_derivative_sqrt (D:=W.D) W.chart hf.lower (h.window.path t ht').1
    ((h.window.path t ht').2.trans (half_lt_self W.D.hR)) (half_pos hr)
    ((half_lt_self hr).le.trans hr') hh (proj_zero u) (hf.bounds W.op).joint
  have hs : Real.sqrt ((orbit m w).T-t) ≤ 2 * Real.sqrt (((orbit m w).T-t)/2) := by
    rw [Real.sqrt_div hr.le]
    have ha' : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm 2]
    exact mul_le_mul_of_nonneg_left ha' (Real.sqrt_nonneg _)
  change ‖_‖ ≤ W.op.linear * ‖u‖ / _ at hb
  refine hb.trans ?_
  rw [weight,← div_eq_mul_inv,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg ha.le (norm_nonneg u))]

abbrev Linearized (W : Domain ip B m) (w : X) :=
  Evolution p (orbit m w).T (2*W.op.linear) (coefficient ip (orbit m w))

lemma Member.linearized (h : Member W w) : Nonempty (Linearized W w) :=
  evolution_exists h.generator p

end FoldExit.Sensitivity
