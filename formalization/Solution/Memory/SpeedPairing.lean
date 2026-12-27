module

public import Solution.Memory.SignalLift

public section

/-! # Exact field derivative of the mean speed and its normalized readout -/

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

lemma speed_rate (H : LinearFeedback p) (fc : FoldChartParams p)
    (hv : ‖v‖ < fc.fb.gp.R_g) (a : ℝ) (hh : avg h = 0) :
    let g := buildChart fc 0
    fderiv ℝ (speed p 0 g a) v h = 2 * pairing H g (a,v) (g.U a v-flat a) h := by
  intro g
  have hd : DifferentiableAt ℝ (surface g) (a,v) :=
    (contDiffAt_graphU_five fc.fb.hL fc.fb.gp 0 a hv).differentiableAt (by norm_num)
  have hu : DifferentiableAt ℝ (g.U a) v :=
    hd.comp v (differentiableAt_const a |>.prodMk (differentiableAt_id (𝕜 := ℝ)))
  have hs : DifferentiableAt ℝ (speed p 0 g a) v := by
    have he : speed p 0 g a = fun w => avgCLM (mulXCLM p H.length (g.U a w) (g.U a w)-w) := by
      funext w
      rw [speed,H.F_eq]
      rfl
    rw [he]
    exact avgCLM.differentiableAt.comp v
      (((mulXCLM p H.length).differentiableAt.comp v hu |>.clm_apply hu).sub differentiableAt_id)
  have hy : HasDerivAt (fun t : ℝ => v+t • h) h 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const h).const_add v
  have hl := (show DifferentiableAt ℝ (speed p 0 g a) (v+(0:ℝ) • h) by simpa using hs
    ).hasFDerivAt.comp_hasDerivAt 0 hy
  simp only [zero_smul,add_zero] at hl
  have hf := avgCLM.hasFDerivAt.comp_hasDerivAt 0 (force_line H hd h)
  rw [hl.unique hf]
  have hm : avgCLM (liftV g a v h) = 0 := lift_mean fc hv a h
  simp only [pairing,map_sub,sub_apply,mulXCLM_apply,mulX_flat p H.length,map_smul,hm,
    show avgCLM h = 0 from hh,smul_eq_mul,mul_zero,sub_zero]

end FoldExit.Memory
