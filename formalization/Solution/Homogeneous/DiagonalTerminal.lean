module

public import Solution.Homogeneous.DiagonalFlow

@[expose] public section

/-! # Positive exponentially damped endpoint multipliers at homogeneous data -/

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

lemma diagonal_terminal (P : Evolution p T K G) (hd : uncoupled T G) (y : X) (j : ℕ) :
    P.final y j = multiplier p G j T*y j := by
  have ht : Tendsto (fun d => T-d) (𝓝[>] (0:ℝ)) (𝓝[Icc 0 T] T) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_sub T
    filter_upwards [Ioo_mem_nhdsGT P.coeff.time.1] with d hr
    exact ⟨sub_nonneg.mpr hr.2.le,sub_le_self _ hr.1.le⟩
  have hm := ((multiplier_cont p P.coeff j) T (right_mem_Icc.mpr P.coeff.time.1.le)).tendsto.comp ht
  refine tendsto_nhds_unique_of_eventuallyEq
    (((coordCLM j).continuous.tendsto _).comp (P.limit y)) (hm.mul_const (y j)) ?_
  filter_upwards [Ioo_mem_nhdsGT P.coeff.time.1] with d hr
  exact diagonal_flow P.coeff hd (P.solution y) ⟨sub_nonneg.mpr hr.2.le,sub_lt_self _ hr.1⟩ j

def gain (ip : IncomingParams p) (B : Box) (m : Family) (j : ℕ) :=
  multiplier p (coefficient ip (central B m)) j (central B m).T

lemma gain_pos (ip : IncomingParams p) (B : Box) (m : Family) (j : ℕ) :
    0 < gain ip B m j := multiplier_pos _ _ _ _

lemma gain_decay (W : Domain ip B m) (j : ℕ) :
    gain ip B m j ≤ growth (2*W.op.linear)*Real.exp (-μ p j*B.b) := by
  have hh := multiplier_bound p (flat_member W).generator j
  rw [← central_time W]
  exact hh

lemma central_final (P : Linearized W (flat B.b)) (y : X) (j : ℕ) :
    P.final y j = gain ip B m j*y j :=
  diagonal_terminal P (fun _ ht => central_diagonal W ht) _ _

lemma final_axis (P : Linearized W (flat B.b)) (j : ℕ) :
    P.final (axis j) = gain ip B m j • axis j := by
  ext k
  rw [central_final,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,axis_apply]
  split
  · subst k; rfl
  simp

end FoldExit.Homogeneous
