module

public import Solution.Transport.IncrementGap

@[expose] public section

/-! # One full graph for both projected and unprojected profiles -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Transport
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T e σ L D₀ : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
  {r r' : Run} {h : Setup ip B m E b θ I} {H : OperatorWindow ip}
variable {Y : ℝ} {u' v' V W : X}

abbrev chart (ip : IncomingParams p) := buildChart ip.rp.fc 0

def refU (ip : IncomingParams p) (u v : X) := (chart ip).U (avg u) v

def residual (ip : IncomingParams p) (u v : X) := u - refU ip u v

def inc (ip : IncomingParams p) (e : ℝ) (u v : X) :=
  F p 0 e u v - F p 0 0 (refU ip u v) v

structure Shadow (ip : IncomingParams p) (e : ℝ) (u v : X) (Y : ℝ) : Prop where
  param : e ∈ Ioo 0 ip.R_inc
  path : (avg u,v) ∈ Inner.domain ip.rp.fc.fb.gp
  fast : ‖u‖ < ip.R_inc
  slow : ‖v‖ < ip.R_inc
  graph : ‖refU ip u v‖ < ip.R_inc
  size : ‖residual ip u v‖ ≤ Y*e
  one : 1 ≤ Y

lemma Shadow.invariant (q : Shadow ip e u v Y) :
    invariantAt p 0 (chart ip) (avg u) v :=
  invariantAt_of_fluct_eq ip.rp.fc.fb.hL ip.rp.fc.fb.gp 0 _ rfl
    (domain_iff.mp q.path).1 (domain_iff.mp q.path).2

lemma Shadow.joint (q : Shadow ip e u v Y) : ‖(e,u,v)‖ < ip.R_inc :=
  joint_mem (by rw [abs_of_pos q.param.1]; exact q.param.2) q.fast q.slow

lemma Shadow.delta (q : Shadow ip e u v Y) :
    ‖(e,u,v) - ((0:ℝ),refU ip u v,v)‖ ≤ Y*e := by
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,sub_self,norm_zero,
    Real.norm_eq_abs,abs_of_pos q.param.1]
  exact max_le (le_mul_of_one_le_left q.param.1.le q.one)
    (max_le q.size ((norm_nonneg _).trans q.size))

lemma Shadow.source (q : Shadow ip e u v Y) (H : OperatorWindow ip) :
    ‖inc ip e u v‖ ≤ H.Fbound*(Y*e) :=
  (reaction_lip (H.fast 0) q.joint (joint_zero_mem q.graph q.slow)).trans
    (mul_le_mul_of_nonneg_left q.delta H.hF.le)

lemma base_dist (hu : ‖u-u'‖ ≤ A) (hv : ‖v-v'‖ ≤ A) :
    ‖(avg u,v)-(avg u',v')‖ ≤ A := by
  rw [Prod.norm_def]
  exact max_le ((lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0)
    (u-u') 0).trans hu) hv

lemma Shadow.dist (q : Shadow ip e u v Y) (q' : Shadow ip e u' v' Y)
    (S : SurfaceBounds ip.rp.fc K) (hu : ‖u-u'‖ ≤ A) (hv : ‖v-v'‖ ≤ A) :
    ‖refU ip u v-refU ip u' v'‖ ≤ K*A :=
  (S.pair 0 (hist_mem.mp (domain_hist q.path)) (hist_mem.mp (domain_hist q'.path))
    (base_dist hu hv)).1

lemma Shadow.reaction (q : Shadow ip e u v Y) (q' : Shadow ip e u' v' Y)
    (S : SurfaceBounds ip.rp.fc K) (H : OperatorWindow ip)
    (hu : ‖u-u'‖ ≤ A) (hv : ‖v-v'‖ ≤ A) :
    ‖inc ip e u v-inc ip e u' v'‖ ≤ μ p 1/8 * ‖residual ip u v-residual ip u' v'‖ +
      3*H.Fbound*(Y*e)*(K*A) := by
  have ha := (norm_nonneg _).trans hu
  have hk := le_mul_of_one_le_left ha S.one
  have hz := ha.trans hk
  have h₁ := increment_gap (H.fast 0) H.hF.le (joint_zero_mem q.graph q.slow) q.joint
    (joint_zero_mem q'.graph q'.slow) q'.joint (C := K*A)
    (by rw [Prod.norm_def]; exact max_le (by simp [hz]) (by
      rw [Prod.norm_def]; exact max_le (q.dist q' S hu hv) (hv.trans hk)))
    (by rw [Prod.norm_def]; exact max_le (by simp [hz]) (by
      rw [Prod.norm_def]; exact max_le (hu.trans hk) (hv.trans hk))) q.delta q'.delta
  let d := residual ip u v-residual ip u' v'
  have heq : (e,u,v)-((0:ℝ),refU ip u v,v)-((e,u',v')-((0:ℝ),refU ip u' v',v')) =
      ((0:ℝ),d,(0:X)) := by
    simp [Prod.mk_sub_mk,d,residual]
  rw [heq,← partial_fast (H.fast 0) q.graph q.slow d] at h₁
  let L := fderiv ℝ (fun x => F p 0 0 x v) (refU ip u v)
  have hb : ‖L‖ ≤ μ p 1/8 :=
    (norm_fderiv_F_u_le_graph ip.rp.fc.fb.hL ip.rp.fc.fb.gp 0
      (domain_iff.mp q.path).1 (domain_iff.mp q.path).2).trans (by linarith only [ip.rp.fc.fb.gp.hDu_small])
  rw [show inc ip e u v-inc ip e u' v' =
    L d + (inc ip e u v-inc ip e u' v'-L d) by abel]
  exact (norm_add_le _ _).trans
    (add_le_add (L.le_of_opNorm_le hb d) h₁)

end FoldExit.Transport
