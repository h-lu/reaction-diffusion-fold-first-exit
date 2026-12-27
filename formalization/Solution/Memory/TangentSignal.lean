module

public import Solution.Memory.ReactionLine
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! # Differentiating the normal balance at the homogeneous fold -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Memory
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Inner FoldExit.AiryPole FoldExit.AiryAsymp MeasureTheory
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {n : ℕ} {g : Chart}
    {z : Contact} {x x' : Input} {u u' : Exit} {v w w' : X} {E : ℝ} {F₀ : PassageBox ip B m E}
variable {a b s t r T d c K L M δ ε : ℝ} {y y' W W' : ℝ → X} {ξ ξ' h i : X}
    {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ} {A : OperatorWindow ip}
variable {fc : FoldChartParams p} {U : ℝ} {j : ℕ}

def tangentLine (g : Chart) (t : ℝ) :=
  fderiv ℝ (surface g) ((0:ℝ),(0:X)+t • first) (1,0)

set_option maxHeartbeats 600000 in
lemma tangent_diff {G : ℝ × X → (ℝ × X →L[ℝ] X)}
    (h : DifferentiableAt ℝ G (0,0)) :
    DifferentiableAt ℝ (fun t : ℝ => G (0,(0:X)+t • first) (1,0)) 0 := by
  have hl : HasDerivAt (fun t : ℝ => ((0:ℝ),(0:X)+t • first)) (0,first) 0 := by
    simpa only [one_smul] using (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk
      (((hasDerivAt_id' (0:ℝ)).smul_const first).const_add (0:X))
  have hg : DifferentiableAt ℝ G (0,(0:X)+(0:ℝ) • first) := by simpa using h
  let L : (ℝ × X →L[ℝ] X) →L[ℝ] X := ContinuousLinearMap.apply ℝ X ((1:ℝ),(0:X))
  have hd := hg.hasFDerivAt.comp_hasDerivAt 0 hl
  exact (L.hasFDerivAt.comp_hasDerivAt 0 hd).differentiableAt

lemma tangent_line (fc : FoldChartParams p) :
    DifferentiableAt ℝ (tangentLine (buildChart fc 0)) 0 := by
  obtain ⟨K,H⟩ := surface_bounds fc
  have h₀ := H.point 0 0 (show ‖(0:X)‖ < fc.fb.gp.R_g by simpa using fc.fb.gp.hR_pos)
  apply tangent_diff (G := fderiv ℝ (surface (buildChart fc 0)))
  exact h₀.derivative.diff (by decide)

lemma tangent_identity (fc : FoldChartParams p) (j : ℕ) :
    let g := buildChart fc 0
    let v := fun t : ℝ => (0:X)+t • first
    let f := lineForce p g 0 0 first
    (fun t => coordCLM j (avgCLM (f t) • tangentLine g t - f t)) =ᶠ[𝓝 0]
      (fun t => -μ p j * coordCLM j (g.U 0 (v t))) := by
  intro g v f
  have ht : Continuous (fun t => ‖v t‖) := by unfold v; fun_prop
  filter_upwards [ht.continuousAt.eventually (gt_mem_nhds (by simpa [v] using fc.fb.gp.hV_pos :
    ‖v 0‖ < fc.fb.gp.V_g))] with t ht'
  have hi : invariantAt p 0 g 0 (v t) :=
    invariantAt_graphChart fc.fb.hL fc.fb.gp 0 (by simpa using fc.fb.gp.hA_pos) ht'
  have hd : DifferentiableAt ℝ (surface g) (0,v t) :=
    hi.2.2.2.2.1.differentiableAt (by norm_num)
  have he : tangentLine g t = deriv (fun b => g.U b (v t)) 0 := (surface_a hd).symm
  rw [he]
  exact hi.2.2.2.2.2 j

lemma lift_lap (H : LinearFeedback p) (fc : FoldChartParams p) :
    lap p (liftV (buildChart fc 0) 0 0 first) first := by
  let g := buildChart fc 0
  let f := lineForce p g 0 0 first
  obtain ⟨hf,hd⟩ := force_zero H fc
  have hz : DifferentiableAt ℝ (surface g) (0,0) :=
    (contDiffAt_graphU_five fc.fb.hL fc.fb.gp 0 0
      (by rw [norm_zero]; exact fc.fb.gp.hR_pos : ‖(0:X)‖ < fc.fb.gp.R_g)).differentiableAt
        (by norm_num)
  have ha : HasDerivAt (fun s => avgCLM (f s)) 0 0 := by
    have he : avgCLM (-first) = 0 := by rw [map_neg,show avgCLM first = 0 from first_avg,neg_zero]
    exact he ▸ (avgCLM.hasFDerivAt.comp_hasDerivAt 0 hd)
  have he := (ha.smul (tangent_line fc).hasDerivAt).sub hd
  have hm : avgCLM (f 0) = 0 := by unfold f; rw [hf,map_zero]
  simp only [hm,zero_smul,add_zero,sub_neg_eq_add,zero_add] at he
  intro j
  have h₁ := (coordCLM j).hasFDerivAt.comp_hasDerivAt 0 he
  have h₂ := ((coordCLM j).hasFDerivAt.comp_hasDerivAt 0 (lift_line hz first)).const_mul (-μ p j)
  exact h₁.unique (h₂.congr_of_eventuallyEq (tangent_identity fc j))

end FoldExit.Memory
