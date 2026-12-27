module

public import Solution.Inner.FactorIdentity

@[expose] public section

/-! # Uniform lower and upper estimates at positive pole distance -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {k ν₀ c m d b χ K e a s t r L C : ℝ} {q : ScalarData}

structure PoleControl (q : ScalarData) (C : ℝ) : Prop where
  one : 1 ≤ C
  freq : betaOf q.k q.ν ≤ C
  values : ∀ s ∈ Ico (-64) q.pole, let r := q.pole-s
    r ≤ C*q.Y s ∧ q.Y s ≤ C*r ∧ r*|q.W s| ≤ C ∧
      |logYFun q.k q.ν s| ≤ |Real.log r|+C

lemma PoleControl.pos (h : PoleControl q C) : 0 < C := zero_lt_one.trans_le h.one

lemma pole_control (K : ℝ) :
    ∃ C ≥ (1:ℝ), ∀ q : ScalarData, q.bounded K → PoleControl q C := by
  obtain ⟨C,hc,h⟩ := factor_bounds K
  refine ⟨C,hc,?_⟩
  intro q hq
  have hh : (q.k,q.ν,(0:ℝ)) ∈ parameterSet K :=
    ⟨hq.fold,hq.drift,le_rfl,radius_pos.le⟩
  refine ⟨hc,(h _ hh).2.2.2.2,?_⟩
  intro s hs r
  have hr : r ∈ Ioc (0:ℝ) radius := (pole_bounds hq hs).1
  let x := (q.k,q.ν,r)
  have hx : x ∈ parameterSet K := ⟨hq.fold,hq.drift,hr.1.le,hr.2⟩
  obtain ⟨ha,ha',hw,hl,_⟩ := h x hx
  obtain ⟨hy,h₁,h₂⟩ := factors_eq hq hs.2
  refine ⟨?_,?_,?_,?_⟩
  · rw [hy,mul_left_comm]
    exact le_mul_of_one_le_right hr.1.le ((inv_le_iff_one_le_mul₀ (amplitude_pos hx)).mp ha')
  · rw [hy,mul_comm C]
    exact mul_le_mul_of_nonneg_left ha hr.1.le
  · rw [← abs_of_pos hr.1,← abs_mul,h₁]
    exact hw
  rw [h₂]
  exact (abs_add_le _ _).trans (add_le_add le_rfl hl)

lemma log_radius (hr : r ∈ Ioc (0:ℝ) radius) :
    r*|Real.log r| ≤ 1+radius^2 := by
  have hv := Real.log_le_sub_one_of_pos (inv_pos.mpr hr.1)
  rw [Real.log_inv] at hv
  rw [show r*|Real.log r| = |r*Real.log r| by rw [abs_mul,abs_of_pos hr.1],abs_le]
  have hl := mul_le_mul_of_nonneg_left hv hr.1.le
  rw [mul_sub,mul_inv_cancel₀ hr.1.ne'] at hl
  constructor
  · linarith only [hl,hr.1,sq_nonneg radius]
  linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr.1) hr.1.le,
    sq_le_sq₀ hr.1.le radius_pos.le |>.mpr hr.2,hr.1]

end FoldExit.Inner
