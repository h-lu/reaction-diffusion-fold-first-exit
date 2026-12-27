module

public import Solution.Inner.JointComposition

@[expose] public section

/-! # Relating the uncut mean velocity to the projected reaction on the chart -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {hL : 0 < p.L} {gp : GraphParams p} {n k : ℕ}
    {x y : ℝ × X} {α β B C : ℝ}

def domain (gp : GraphParams p) : Set (ℝ × X) :=
  Metric.ball 0 gp.A_g ×ˢ Metric.ball 0 gp.V_g

lemma domain_open (gp : GraphParams p) : IsOpen (domain gp) :=
  Metric.isOpen_ball.prod Metric.isOpen_ball

lemma domain_convex (gp : GraphParams p) : Convex ℝ (domain gp) :=
  (convex_ball 0 _).prod (convex_ball 0 _)

lemma domain_iff : x ∈ domain gp ↔ |x.1| < gp.A_g ∧ ‖x.2‖ < gp.V_g := by
  simp [domain,Metric.mem_ball,Real.norm_eq_abs]

lemma domain_hist (hx : x ∈ domain gp) : x ∈ histSet gp :=
  hist_mem.mpr ((domain_iff.mp hx).2.trans_le gp.hV_le_R)

def graphInputs (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ) (x : ℝ × X) :=
  ((x.1,jointFluct hL gp n x),x)

def jointSpeed (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ) (x : ℝ × X) :=
  avg (F p n 0 (jointGraph hL gp n x) x.2)

def meanSlow := avgCLM.comp (ContinuousLinearMap.snd ℝ ℝ X)

lemma uncut (hL : 0 < p.L) (n : ℕ) (hx : x ∈ domain gp) :
    jointSpeed hL gp n =ᶠ[𝓝 x]
      (avgCLM ∘ histNonlin p gp n ∘ graphInputs hL gp n) - ⇑meanSlow := by
  filter_upwards [(domain_open gp).mem_nhds hx] with y hy
  obtain ⟨ha,hv⟩ := domain_iff.mp hy
  have hu := (norm_graphU_lt hL gp n ha hv).le.trans (half_le_self gp.hR_pos.le)
  have he := gp.hcut_eq n _ _ hu (hv.trans_le gp.hV_le_R)
  have hs : avgCLM (proj n y.2) = avgCLM y.2 := by
    change proj n y.2 0 = y.2 0
    rw [proj_apply,ite_eq_left (Nat.eq_zero_or_pos n)]
  change avgCLM (F p n 0 (graphU p hL gp n y.1 y.2) y.2) =
    avgCLM (cutoffNonlin p gp.R_g n (graphU p hL gp n y.1 y.2,y.2)) - avgCLM y.2
  rw [he,map_add,hs,add_sub_cancel_right]

lemma mean_norm : ‖avgCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul]
    exact lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) u 0

lemma meanSlow_norm : ‖meanSlow‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]
    exact (ContinuousLinearMap.le_of_opNorm_le _ mean_norm y.2).trans
      (by rw [one_mul]; exact le_max_right _ _)

end FoldExit.Inner
