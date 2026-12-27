module

public import Solution.Homogeneous.DiagonalMass

@[expose] public section

/-! # Exact scalar evolution on the open time interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Homogeneous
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
open FoldExit.Sensitivity FoldExit.Correction
variable {W : Domain ip B m}
open FoldExit.Tails

def uncoupled (T : ℝ) (G : ℝ → X →L[ℝ] X) :=
  ∀ t ∈ Ico 0 T, ∀ u j, G t u j = diagonal G j t * u j

lemma multiplier_cont (p : Model) (h : Generator T K G) (j : ℕ) :
    ContinuousOn (multiplier p G j) (Icc 0 T) := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le h.time.1.le).mp
    (diagonal_integrable h j)
  rw [← uIcc_of_le h.time.1.le] at hi
  have hc := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le h.time.1.le] at hc
  exact Real.continuous_exp.comp_continuousOn (hc.sub ((continuousOn_const (c:=μ p j)).mul continuousOn_id))

lemma multiplier_deriv (p : Model) (h : Generator T K G) (j : ℕ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (multiplier p G j) (multiplier p G j t*(diagonal G j t-μ p j)) t := by
  have hc := diagonal_cont h j
  have hi := (hc.mono (initial_segment (Ioo_subset_Ico_self ht))).intervalIntegrable_of_Icc
    (μ:=volume) ht.1.le
  have hm := (hc.mono Ioo_subset_Ico_self).stronglyMeasurableAtFilter
    (μ:=volume) isOpen_Ioo t ht
  have hd := intervalIntegral.integral_hasDerivAt_right hi hm
    (hc.continuousAt (Ico_mem_nhds ht.1 ht.2))
  simpa only [mul_one,Pi.sub_apply] using! (hd.sub ((hasDerivAt_id' t).const_mul (μ p j))).exp

lemma diagonal_flow (h : Generator T K G) (hd : uncoupled T G)
    (hy : Solves p T G y U) (ht : t ∈ Ico 0 T) (j : ℕ) :
    U t j = multiplier p G j t*y j := by
  let a := multiplier p G j
  have ha := multiplier_pos p G j
  have hm := mild_mono hy (initial_segment ht)
  have hc := h.cont.mono (initial_segment ht)
  let F := fun x => U x j / a x
  have hF : ContinuousOn F (Icc 0 t) :=
    ((coordCLM j).continuous.comp_continuousOn hm.2.1).div
      ((multiplier_cont p h j).mono (Icc_subset_Icc_right ht.2.le)) (fun x _ => (ha x).ne')
  have hf : ∀ x ∈ Ioo 0 t, HasDerivAt F 0 x := by
    intro x hx
    have hy' := hasDerivAt_coord_mild hm (hc.clm_apply hm.2.1) hx j
    rw [hd x ⟨hx.1.le,hx.2.trans ht.2⟩] at hy'
    refine (hy'.div (multiplier_deriv p h j ⟨hx.1,hx.2.trans ht.2⟩) (ha x).ne').congr_deriv ?_
    ring
  have he : (∫ _ in (0:ℝ)..t, (0:ℝ)) = F t-F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hF hf intervalIntegrable_const
  have he' : F t = F 0 := sub_eq_zero.mp (by simpa using he.symm)
  have hz : a 0 = 1 := by simp [a,multiplier]
  unfold F at he'
  rw [hm.1,hz,div_one,div_eq_iff (ha t).ne'] at he'
  rw [mul_comm]
  exact he'

end FoldExit.Homogeneous
