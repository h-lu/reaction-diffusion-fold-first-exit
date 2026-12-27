module

public import Solution.SmoothGraph.MeanVariation

@[expose] public section

/-! # Mean velocity on the extended graph, with uniform derivative bounds -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.SmoothGraph
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails MeasureTheory
variable {p : Model} {k i j n N l : ℕ} {d s t T C L A K M R e a η : ℝ}
    {w y v : X} {gp : GraphParams p}
open scoped BoundedContinuousFunction
open FoldExit.Inner
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℕ → ℝ × X → E} {x x' : ℝ × X} {hL : 0 < p.L} {B D : ℝ}

def extended (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ) : ℝ × X → ℝ :=
  (avgCLM ∘ histNonlin p gp n ∘ graphInputs hL gp n) - ⇑meanSlow

lemma extended_control (hL : 0 < p.L) (gp : GraphParams p) :
    controlled gp (extended hL gp) 4 := by
  obtain ⟨N,hN,hn⟩ := hist_jets gp
  obtain ⟨M,hM,h⟩ := GraphInputs_bound hL gp
  have hC : 1 ≤ chainCost 4 (1+N) M :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      mul_nonneg (chains_nonneg i) (by positivity))
  refine ⟨chainCost 4 (1+N) M + 1,hC.trans (le_add_of_nonneg_right zero_le_one),?_⟩
  intro n x hx
  have hx' := hx
  have hg : JetBound 4 (histNonlin p gp n) (graphInputs hL gp n x) (1+N) :=
    ⟨le_add_of_nonneg_right hN,(nonlin_smooth gp n _ hx').of_le (by norm_num),
      fun j _ hj => (hn n _ _ hx' j (hj.trans (by decide))).trans
        (le_add_of_nonneg_left zero_le_one)⟩
  have H := ((hg.comp (h n x hx')).post avgCLM mean_norm).sub
    (JetBound.linear meanSlow le_rfl meanSlow_norm)
  exact H

lemma extended_comparison (hL : 0 < p.L) (gp : GraphParams p) :
    precise gp (extended hL gp) := by
  intro l
  refine ⟨2*l,?_⟩
  intro A ha
  obtain ⟨K,hK,h⟩ := graph_comparison hL gp l A ha
  have hc := gp.hC₁_pos
  have hr := gp.hR_pos
  refine ⟨(2*gp.C₁*gp.R_g)*K,by positivity,?_⟩
  intro n x hv hy
  have hp (u : X) : avgCLM (projCLM n u) = avgCLM u := by
    rw [projCLM_eq_proj]
    change proj n u 0 = u 0
    rw [proj_apply,ite_eq_left (Nat.eq_zero_or_pos n)]
  simp only [extended,Pi.sub_apply,Function.comp_apply,sub_sub_sub_cancel_right]
  rw [hist_projection gp n,Function.comp_apply,hp]
  rw [← map_sub]
  refine (ContinuousLinearMap.le_of_opNorm_le _ mean_norm _).trans ?_
  rw [one_mul]
  have hd := histNonlin_lip_z gp 0 (q := x) (z₁ := (graphInputs hL gp n x).1)
    (z₂ := (graphInputs hL gp 0 x).1) (hv.trans_lt (half_lt_self hr))
  refine hd.trans ?_
  simp only [graphInputs,jointFluct,Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,
    max_eq_right (norm_nonneg _)]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h n x.1 _ hv hy) (by positivity)

lemma surface_control (hL : 0 < p.L) (gp : GraphParams p) :
    controlled gp (jointGraph hL gp) 4 := by
  obtain ⟨M,hM,h⟩ := graph_regular hL gp
  refine ⟨M,hM,fun n x hx => ⟨hM,?_,fun j hj hj' => (h n x hx j hj hj').1⟩⟩
  exact (contDiffAt_graphU_five hL gp n x.1 (hist_mem.mp hx)).of_le (by norm_num)

lemma surface_comparison (hL : 0 < p.L) (gp : GraphParams p) :
    precise gp (jointGraph hL gp) := by
  intro l
  refine ⟨2*l,?_⟩
  intro A ha
  obtain ⟨K,hK,h⟩ := graph_comparison hL gp l A ha
  refine ⟨K,hK,fun n x hv hy => ?_⟩
  rw [jointGraph,jointGraph,graphU,graphU,add_sub_add_left_eq_sub]
  exact h n _ _ hv hy

lemma quarter_bound (hx : x ∈ Inner.domain gp) : ‖x.2‖ ≤ gp.R_g / 4 := by
  refine (domain_iff.mp hx).2.le.trans (gp.hV_le_ctrl.trans ?_)
  exact div_le_div_of_nonneg_left gp.hR_pos.le (by norm_num)
    (by linarith only [gp.hC_v_pos])

lemma extended_eq (hL : 0 < p.L) (n : ℕ) (hx : x ∈ Inner.domain gp) :
    extended hL gp n =ᶠ[𝓝 x] jointSpeed hL gp n := (uncut hL n hx).symm

lemma extended_mean (hL : 0 < p.L) (n : ℕ) (hx : (a,v) ∈ Inner.domain gp) :
    (fun s => extended hL gp n (s,v)) =ᶠ[𝓝 a] fun s => jointSpeed hL gp n (s,v) :=
  (extended_eq hL n hx).comp_tendsto (continuousAt_id.prodMk continuousAt_const).tendsto

end FoldExit.SmoothGraph
