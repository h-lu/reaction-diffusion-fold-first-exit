module

public import Solution.Memory.SurfaceSignal

@[expose] public section

/-! # Differentiating the unprojected quadratic reaction along a field direction -/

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

def lineForce (p : Model) (g : Chart) (a : ℝ) (v h : X) (s : ℝ) :=
  F p 0 0 (g.U a (v+s • h)) (v+s • h)

lemma force_line (H : LinearFeedback p) (hd : DifferentiableAt ℝ (surface g) (a,v)) (h : X) :
    HasDerivAt (lineForce p g a v h)
      ((2:ℝ) • mulX p (g.U a v) (liftV g a v h)-h) 0 := by
  have hh := lift_line hd h
  have hy : HasDerivAt (fun t : ℝ => v+t • h) h 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const h).const_add v
  have hf := (((mulXCLM p H.length).hasFDerivAt.comp_hasDerivAt 0 hh).clm_apply hh).sub hy
  simp only [Function.comp_apply,zero_smul,add_zero,mulXCLM_apply] at hf
  rw [two_smul,mulX_comm p (g.U a v) (liftV g a v h)]
  unfold lineForce
  simp only [H.F_eq,mulXCLM_apply]
  rw [mulX_comm p (g.U a v) (liftV g a v h)] at hf
  exact hf

lemma force_zero (H : LinearFeedback p) (fc : FoldChartParams p) :
    lineForce p (buildChart fc 0) 0 0 first 0 = 0 ∧
    HasDerivAt (lineForce p (buildChart fc 0) 0 0 first) (-first) 0 := by
  have hd : DifferentiableAt ℝ (surface (buildChart fc 0)) (0,0) :=
    (contDiffAt_graphU_five fc.fb.hL fc.fb.gp 0 0
      (by rw [norm_zero]; exact fc.fb.gp.hR_pos : ‖(0:X)‖ < fc.fb.gp.R_g)).differentiableAt
        (by norm_num)
  have hf := force_line H hd first
  rw [zero_surface,← mulXCLM_apply p H.length,map_zero] at hf
  exact ⟨by simp only [lineForce,zero_smul,add_zero,zero_surface,H.F_eq,map_zero,sub_zero],by simpa using hf⟩

end FoldExit.Memory
