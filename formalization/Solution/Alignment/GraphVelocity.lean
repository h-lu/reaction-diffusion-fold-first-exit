module

public import Solution.Alignment.VelocityTest

public section

/-! # Isolating the fluctuating part of the graph tangent -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Alignment
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T e σ L D₀ : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
  {r r' : Run} {h : Setup ip B m E b θ I} {H : OperatorWindow ip}
variable {Y : ℝ} {u' v' V W : X}
variable {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ}
variable {P : Transport.Paths h l e σ}
open FoldExit.Transport FoldExit.AiryPole FoldExit.AiryAsymp
variable {G₀ : SpatialWindow ip} {a U D₁ δ ξ τ : ℝ} {q : ScalarData} {g : Chart}
open FoldExit.Crossing
variable {u₀ v₀ f g₀ Z : X} {N₀ R₀ : ℝ}

lemma graph_deriv (fc : FoldChartParams p) (n : ℕ) (a : ℝ) (hv : ‖v‖ < fc.fb.gp.R_g) :
    ‖deriv (fun b => (buildChart fc n).U b v) a-flat 1‖ ≤ 1/4 := by
  let g := buildChart fc n
  have hd : DifferentiableAt ℝ (fun b => g.fluct b v) a :=
    ((contDiffAt_graphFluct_five fc.fb.hL fc.fb.gp n a hv).comp a
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  have h₀ : HasDerivAt flat (flat 1) a :=
    Geometry.flatCLM.hasFDerivAt.comp_hasDerivAt a (hasDerivAt_id a)
  have hu : HasDerivAt (fun b => g.U b v) (flat 1+deriv (fun b => g.fluct b v) a) a :=
    h₀.add hd.hasDerivAt
  rw [hu.deriv,add_sub_cancel_left]
  exact norm_deriv_graphFluct_a_le fc.fb.hL fc.fb.gp n a hv

lemma avg_dist (f g : X) : |avg f-avg g| ≤ ‖f-g‖ :=
  lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) (f-g) 0

lemma flat_dist (a b : ℝ) : ‖flat a-flat b‖ = |a-b| := by
  change ‖Geometry.flatCLM a-Geometry.flatCLM b‖ = _
  rw [← map_sub,Geometry.flatCLM_apply,Spectral.norm_flat]

lemma graph_source (f g d : X) (hf : 0 ≤ avg f) (hd : ‖d-flat 1‖ ≤ 1/4) :
    ‖f-g+avg g • d-flat (avg f)‖ ≤ avg f/4+9/4*‖f-g‖ := by
  have ha := avg_dist f g
  have hb : |avg g| ≤ avg f+‖f-g‖ := by
    have h := abs_sub_abs_le_abs_sub (avg g) (avg f)
    rw [abs_of_nonneg hf,abs_sub_comm] at h
    linarith only [h,ha]
  have hh : flat (avg g) = avg g • flat 1 := by rw [← flat_smul,mul_one]
  have hh' : ‖avg g • d-flat (avg g)‖ ≤ (avg f+‖f-g‖)*(1/4) := by
    rw [hh,← smul_sub,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hb hd (norm_nonneg _) (add_nonneg hf (norm_nonneg _))
  have ht := norm_sub_le_norm_sub_add_norm_sub (avg g • d) (flat (avg g)) (flat (avg f))
  rw [flat_dist,abs_sub_comm] at ht
  rw [add_sub_assoc]
  exact (norm_add_le _ _).trans (by linarith only [ha,hh',ht])

lemma fluctuation_eq (hl : lap p u (W-f)) (hg : lap p y (avg g₀ • v-g₀)) :
    lap p (u-y) (Q W-(f-g₀+avg g₀ • v-flat (avg f))) := by
  have he : avg W = avg f := by
    have ht := hl 0
    rw [lp.coeFn_sub,Pi.sub_apply,mu_zero,neg_zero,zero_mul] at ht
    exact sub_eq_zero.mp ht
  rw [Q,he,show W-flat (avg f)-(f-g₀+avg g₀ • v-flat (avg f)) =
    W-f-(avg g₀ • v-g₀) by abel]
  exact lap_subtract hl hg

end FoldExit.Alignment
