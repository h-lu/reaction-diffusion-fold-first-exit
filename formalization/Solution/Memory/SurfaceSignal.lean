module

public import Solution.Memory.ContactTransport

@[expose] public section

/-! # Slow-direction derivative of the fast surface and its mean -/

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

def liftV (g : Chart) (a : ℝ) (v h : X) := fderiv ℝ (surface g) (a,v) (0,h)

lemma lift_line (hd : DifferentiableAt ℝ (surface g) (a,v)) (h : X) :
    HasDerivAt (fun t : ℝ => g.U a (v+t • h)) (liftV g a v h) 0 := by
  have hl : HasDerivAt (fun t : ℝ => (a,v+t • h)) (0,h) 0 := by
    simpa only [one_smul] using (hasDerivAt_const (0:ℝ) a).prodMk
      (((hasDerivAt_id' (0:ℝ)).smul_const h).const_add v)
  have hh := ((show DifferentiableAt ℝ (surface g) (a,v+(0:ℝ) • h) by simpa using hd).hasFDerivAt
    |>.comp_hasDerivAt (0:ℝ) hl)
  simp only [zero_smul,add_zero] at hh
  exact hh

lemma lift_mean (fc : FoldChartParams p) (hv : ‖v‖ < fc.fb.gp.R_g) (a : ℝ) (h : X) :
    avg (liftV (buildChart fc 0) a v h) = 0 := by
  let g := buildChart fc 0
  have hd : DifferentiableAt ℝ (surface g) (a,v) :=
    (contDiffAt_graphU_five fc.fb.hL fc.fb.gp 0 a hv).differentiableAt (by norm_num)
  have hl := avgCLM.hasFDerivAt.comp_hasDerivAt 0 (lift_line hd h)
  have he : avgCLM ∘ (fun t : ℝ => g.U a (v+t • h)) =ᶠ[𝓝 0] fun _ => a := by
    have ht : Continuous (fun t : ℝ => ‖v+t • h‖) := by fun_prop
    filter_upwards [ht.continuousAt.eventually (gt_mem_nhds (by simpa using hv :
      ‖v+(0:ℝ) • h‖ < fc.fb.gp.R_g))] with t ht'
    exact avg_graphU fc.fb.hL fc.fb.gp 0 a ht'
  exact hl.unique ((hasDerivAt_const (0:ℝ) a).congr_of_eventuallyEq he)

lemma zero_surface (fc : FoldChartParams p) : (buildChart fc 0).U 0 0 = 0 := by
  have hz := graphFluct_flat fc.fb.hL fc.fb.gp 0 0 0 (by simpa using fc.fb.gp.hR_pos)
  rw [flat_zero] at hz
  change flat 0+graphFluct p fc.fb.hL fc.fb.gp 0 0 0 = 0
  rw [hz,flat_zero,add_zero]

end FoldExit.Memory
