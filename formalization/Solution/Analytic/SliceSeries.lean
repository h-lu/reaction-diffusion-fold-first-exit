module

public import Solution.Analytic.HomogeneousField
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

/-! # A series for the nonlinear part with its first two coefficients removed -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Analytic
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
variable {p : Model} {n k j l : ℕ} {r t s a b c R M A C L K : ℝ} {u v w y : X}
variable {P : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ}

lemma analytic_slice (hx : analyticZero p) : AnalyticAt ℝ (r0Slice p) 0 := by
  have he : r0Slice p = fun x : ℝ × ℝ => p.f (x.1,x.2,0)+x.2 := by
    funext x
    simp only [r0Slice,Model.f]
    ring
  rw [he]
  exact hx.self_of_nhds.2.add analyticAt_snd

lemma slice_linear (ha : admissible p) (hf : HasFPowerSeriesAt (r0Slice p) P 0) (x : ℝ × ℝ) :
    P 1 (fun _ => x) = 0 := by
  have hh := hf.fderiv_eq
  rw [show fderiv ℝ (r0Slice p) 0 = 0 from fderiv_r0Slice_zero ha] at hh
  exact DFunLike.congr_fun hh.symm x

structure Series (p : Model) (P : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ) (R : ℝ) : Prop where
  pos : 0 < R
  coeff : Summable fun n : ℕ => ‖P (n+2)‖*R^n
  sum : ∀ x : ℝ × ℝ, ‖x‖ < R →
    HasSum (fun n => P (n+2) (fun _ => x)) (r0Slice p x)

theorem slice_series (ha : admissible p) (hx : analyticZero p) :
    ∃ P R, Series p P R := by
  obtain ⟨P,hf⟩ := analytic_slice hx
  have hl := slice_linear ha hf
  obtain ⟨T,hT⟩ := hf
  obtain ⟨R,hR,h⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hT.r_pos
  have hr : 0 < (R:ℝ) := by exact_mod_cast hR
  refine ⟨P,R,hr,?_,?_⟩
  · have hb := P.summable_norm_mul_pow (h.trans_le hT.r_le)
    have hu := (summable_nat_add_iff 2).mpr hb
    refine (hu.div_const ((R:ℝ)^2)).congr ?_
    intro n
    rw [pow_add]
    field_simp
  intro x hx'
  have hv : x ∈ Metric.eball (0 : ℝ × ℝ) T := by
    rw [Metric.mem_eball]
    apply lt_trans _ h
    rw [eDist_eq_eNorm_sub,eNorm_lt_coe,sub_zero]
    exact hx'
  have hg := (hasSum_nat_add_iff' 2).mpr (hT.hasSum hv)
  rw [Finset.sum_range_succ,Finset.sum_range_one,hT.coeff_zero,hl,
    show r0Slice p 0 = 0 from r0Slice_zero ha,zero_add,zero_add,sub_zero] at hg
  exact hg

end FoldExit.Analytic
