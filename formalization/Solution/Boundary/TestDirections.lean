module

public import Solution.Boundary.TestSpace

@[expose] public section

/-! # Realizing the five prescribed variations by smooth test directions -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Boundary

set_option autoImplicit false
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming
open FoldExit.Observation FoldExit.Estimate FoldExit.Regularity FoldExit.Smoothing
open FoldExit.ReducedError FoldExit.Tails FoldExit.LocalFlow FoldExit.Leakage FoldExit.Sensitivity FoldExit.Kernel
open FoldExit.Coupling FoldExit.Background FoldExit.Principal FoldExit.Detection

variable {p : Model} {B D : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {W : Sensitivity.Domain ip B m} {hl : 0 < p.L}
  {u v w z : X} {ys : ℕ → Input} {ts ss : ℕ → ℝ}
  {φ ψ : Reaction} {lam : Option ℝ} {fast : Bool} {Z Y : X →L[ℝ] X}


open FoldExit.Dual FoldExit.Stationary FoldExit.Homogeneous FoldExit.Curvature FoldExit.Density
variable {ι : Type} {l : Filter ι} {r : ι → ℝ} {vs : ι → X} {u' v' w' z' : X}

variable {D₁ D₂ : Five}
open FoldExit.Correction

lemma root_at_center (W : Sensitivity.Domain ip B m) : AtRoot ip 0 (flat B.b) := by
  have hw := flat_member W
  have hr : AtRoot ip 0 ((central B m).path 0) :=
    ⟨hw.window.field _ (left_mem_Icc.mpr hw.time.1.le),
      hw.red.2.2.2.2.1 _ (left_mem_Ico.mpr hw.time.1)⟩
  rwa [central_path W (left_mem_Icc.mpr hw.time.1.le),sub_zero] at hr

lemma root_regular (h : Setup ip B m E b θ I) (W : Sensitivity.Domain ip B m) :
    ContDiffAt ℝ 2 (m.graph 0).lower (flat B.b) := by
  rw [h.H.graph]
  have hr := root_at_center W
  exact Relaxation.root_twice W hr.toRootField hr.positive

lemma root_column (h : Setup ip B m E b θ I) (W : Sensitivity.Domain ip B m) (j : ℕ) :
    fderiv ℝ (m.graph 0).lower (flat B.b) (axis j) = rootSymbol p B j • axis j := by
  rw [h.H.graph]
  have he := (homogeneous_lower ip.rp 0 h.H.hb).2.2
  ext k
  rw [lower_factor (root_at_center W) he,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,axis_apply]
  split
  · subst k; rfl
  rw [mul_zero,mul_zero]

lemma lap_axis (p : Model) (j : ℕ) : lap p (axis j) (-μ p j • axis j) := by
  intro i
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,axis_apply]
  split
  · subst i; rfl
  rw [mul_zero,mul_zero]

def modeTest (ip : IncomingParams p) (B : Box) (m : Family) (hh : 1 ≤ p.h)
    (hj : 0 < j) : Test ip B m where
  raw := elevated p j
  secondV := -μ p j • axis j
  field := symbol ip B m j • axis j
  secondA := symbol ip B m j • (-μ p j • axis j)
  mean := by simp [avg,elevated,axis_apply,hj.ne]
  bound := by
    rw [down_elevated hh]
    have hs : smooth p (axis j) := by
      refine SmoothInput.finite_smooth (u:=0) p ⟨j+1,?_⟩
      intro i hi
      simp [axis_apply,show i ≠ j by omega]
    exact ⟨_,SmoothInput.smooth_order hs 6⟩
  slow := by rw [down_elevated hh]; exact lap_axis p j
  response := by
    intro i
    rw [down_elevated hh,axis_Q hj,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,axis_apply]
    split
    · subst i; rfl
    rw [mul_zero,mul_zero]
  curvature := smul_lap (lap_axis p j) _

lemma mode_traces (h : Setup ip B m E b θ I) (W : Sensitivity.Domain ip B m) (hj : 0 < j) :
    (modeTest ip B m h.hh hj).traces = atLeft ip.rp.fc.fb.hL (axis j) • column ip B m j := by
  simp only [Test.traces,modeTest,down_elevated h.hh,root_column h W,map_smul,smul_eq_mul,
    column,Prod.smul_mk]
  ext <;> ring

lemma mode_nonzero (hl : 0 < p.L) (hj : 0 < j) : atLeft hl (axis j) ≠ 0 := by
  rw [atLeft_apply,Sampling.axis_value,mode,ite_eq_right hj.ne',edge,neg_add_cancel,
    mul_zero,zero_div,Real.cos_zero,mul_one]
  exact div_ne_zero (by positivity) (Real.sqrt_pos.mpr (q_pos p j)).ne'

theorem prescribe (h : Setup ip B m E b θ I) (W : Sensitivity.Domain ip B m)
    (hy : dy p.f (state p B) ≠ 0) (y : Five) :
    ∃ T : Test ip B m, T.traces = y := by
  let S := results ip B m h.hh (modeTest ip B m h.hh (j:=1) one_pos)
  change y ∈ S
  refine all_columns W h.H.hb.1 hy ?_ _
  intro j hj
  have hh : atLeft ip.rp.fc.fb.hL (axis j) • column ip B m j ∈ S :=
    ⟨_,mode_traces h W hj⟩
  simpa only [inv_smul_smul₀ (mode_nonzero ip.rp.fc.fb.hL hj)] using
    S.smul_mem (atLeft ip.rp.fc.fb.hL (axis j))⁻¹ hh

end FoldExit.Boundary
