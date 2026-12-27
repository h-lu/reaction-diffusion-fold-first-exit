module

public import Solution.Alignment.GraphVelocity

@[expose] public section

/-! # Control of transverse fast velocity on the increasing section -/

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

structure Tube (ip : IncomingParams p) (n : ℕ) (e : ℝ) (u v : X) (Y : ℝ) : Prop where
  param : e ∈ Ioo 0 ip.R_inc
  path : (avg u,v) ∈ Inner.domain ip.rp.fc.fb.gp
  fast : ‖u‖ < ip.R_inc
  slow : ‖v‖ < ip.R_inc
  graph : ‖(buildChart ip.rp.fc n).U (avg u) v‖ < ip.R_inc
  size : ‖u-(buildChart ip.rp.fc n).U (avg u) v‖ ≤ Y*e
  one : 1 ≤ Y

lemma Tube.invariant (q : Tube ip n e u v Y) :
    invariantAt p n (buildChart ip.rp.fc n) (avg u) v :=
  invariantAt_of_fluct_eq ip.rp.fc.fb.hL ip.rp.fc.fb.gp n _ rfl
    (domain_iff.mp q.path).1 (domain_iff.mp q.path).2

lemma Tube.force (q : Tube ip n e u v Y) (H : OperatorWindow ip) :
    ‖F p n e u v - F p n 0 ((buildChart ip.rp.fc n).U (avg u) v) v‖ ≤ H.Fbound*(Y*e) := by
  have he := q.param.1
  refine (reaction_lip (H.fast n) (joint_mem (by rw [abs_of_pos he]; exact q.param.2)
    q.fast q.slow) (joint_zero_mem q.graph q.slow)).trans (mul_le_mul_of_nonneg_left ?_ H.hF.le)
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,sub_self,norm_zero,
    Real.norm_eq_abs,abs_of_pos he]
  exact max_le (le_mul_of_one_le_left he.le q.one)
    (max_le q.size ((norm_nonneg _).trans q.size))

structure ConeScale (H : OperatorWindow ip) (e a Y M : ℝ) : Prop extends Scale e a where
  laplace : (2*Y*(32*M+1))*a^16 ≤ 1/128
  force : (9/4*H.Fbound*Y)*a^32 ≤ 1/128

lemma cone_scale (H : OperatorWindow ip) (Y M : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ConeScale H e (unitOf e) Y M := by
  have hp : (0:ℝ) < 1/128 := by norm_num
  filter_upwards [scale_eventually,small_power (2*Y*(32*M+1)) (by decide : 0 < 16) hp,
    small_power (9/4*H.Fbound*Y) (by decide : 0 < 32) hp]
    with e hs hl hf
  exact ⟨hs,hl.le,hf.le⟩

lemma Tube.cone (q : Tube ip n e u v Y) (j : ConeScale H e a Y M)
    (hs : η e^2/16 ≤ avg (F p n e u v)) (hl : lap p u (W-F p n e u v))
    (hw : Sob p 8 W M) : ‖Q W‖ ≤ avg (F p n e u v)/2 := by
  let g := buildChart ip.rp.fc n
  let f := F p n e u v
  let h := F p n 0 (g.U (avg u) v) v
  have hp := eta_positive q.param.1
  have hf : 0 ≤ avg f := (by positivity : 0 ≤ η e^2/16).trans hs
  by_cases h₀ : ‖Q W‖ ≤ η e^2/32
  · exact h₀.trans (by linarith only [hs])
  have hx := small_test j.toScale q.size (fluctuation_eq hl q.invariant.2.2.2.2.2)
    (sob_Q hw) (le_of_not_ge h₀) j.laplace
  have hb := graph_source f h _ hf (graph_deriv ip.rp.fc n (avg u)
    (hist_mem.mp (domain_hist q.path)))
  have h₁ : 9/4*‖f-h‖ ≤ η e^2/128 := by
    refine (mul_le_mul_of_nonneg_left (q.force H) (by norm_num : (0:ℝ) ≤ 9/4)).trans ?_
    have hh : (9/4*H.Fbound*Y)*η e ≤ 1/128 := by rw [j.eta]; exact j.force
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (η e)),
      congrArg (fun t => (9/4*H.Fbound*Y)*t) (eta_cube q.param.1)]
  change ‖Q W‖ ≤ avg f/2
  change η e^2/16 ≤ avg f at hs
  exact hx.trans ((add_le_add le_rfl hb).trans (by linarith only [h₁,hs]))

end FoldExit.Alignment
