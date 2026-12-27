module

public import Solution.Curvature.AxisSlope

@[expose] public section

/-! # The physical multiplier in the omitted-pair response -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Sampling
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
open FoldExit.Homogeneous
variable {φ : Reaction} {h : State} {Y Z₁ Z₂ : ℝ → X}
variable {θ : ℝ} {I : Leakage.Branch} {H : Setup ip B m E b θ I}
open FoldExit.Curvature
variable {lam : Option ℝ} {x : Input}

def factor (p : Model) (j : ℕ) := Real.sqrt (q p j) / Real.sqrt 2

def pattern (p : Model) (j : ℕ) := flat 1 + factor p j • axis j

lemma factor_pos (p : Model) (j : ℕ) : 0 < factor p j :=
  div_pos (Real.sqrt_pos.mpr (q_pos p j)) (by positivity)

lemma axis_value (p : Model) (j : ℕ) (x : ℝ) :
    value p (axis j) x = mode p j x / Real.sqrt (q p j) := by
  rw [value,tsum_eq_single j]
  · simp [coef,axis_apply,div_eq_mul_inv,mul_comm]
  intro k hk
  simp [coef,axis_apply,hk]

lemma pattern_value (hl : 0 < p.L) (j : ℕ) (x : ℝ) :
    value p (pattern p j) x = 1 + mode p j x / Real.sqrt 2 := by
  rw [pattern,value_add hl,Spectral.value_flat,value_smul,axis_value,factor]
  have h := (Real.sqrt_pos.mpr (q_pos p j)).ne'
  field_simp

def mix (hl : 0 < p.L) (j : ℕ) : X →L[ℝ] X :=
  QCLM.comp (mulXCLM p hl (pattern p j))

lemma mix_apply (hl : 0 < p.L) (j : ℕ) (w : X) :
    mix hl j w = Q (mulX p (pattern p j) w) := by
  rw [mix,ContinuousLinearMap.comp_apply,mulXCLM_apply,QCLM_eq_Q]

lemma mix_flat (hl : 0 < p.L) (hj : 0 < j) (a : ℝ) :
    mix hl j (flat a) = (a*factor p j) • axis j := by
  have hq : Q (flat 1) = 0 := by rw [Q,avg_flat,sub_self]
  rw [mix_apply,mulX_comm,mulX_flat p hl,← QCLM_eq_Q,pattern,map_smul,map_add,
    map_smul,QCLM_eq_Q,hq,QCLM_eq_Q,axis_Q hj,zero_add,smul_smul]

lemma mix_flat_coef (hl : 0 < p.L) (hj : 0 < j) (a : ℝ) (k : ℕ) :
    coef p (mix hl j (flat a)) k = if k = j then a / Real.sqrt 2 else 0 := by
  rw [mix_flat hl hj,coef,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,axis_apply]
  split
  · subst k
    have h := (Real.sqrt_pos.mpr (q_pos p j)).ne'
    unfold factor
    field_simp
  simp

lemma mixed_coordinates (hl : 0 < p.L) (u : X) :
    Memℓp (mixedCoords p u) 2 ∧ mix hl 1 u = Q (bundle (mixedCoords p u)) := by
  have he : mixedCoords p u = pointwise p (fun z => z.1 * z.2.1) 0 (pattern p 1) u := by
    simp only [mixedCoords,pointwise,pattern_value hl]
  rw [he,mix_apply]
  exact ⟨mulX_mem p hl _ _,rfl⟩

end FoldExit.Sampling
