module

public import Solution.Sensitivity.StopVariation

@[expose] public section

/-! # Fréchet derivative of all three reduced PDE observables at fixed mean -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Sensitivity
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
variable {W : Domain ip B m}

lemma Member.lower_terminal (hw : Member W w) :
    onLower p 0 (graph ip) (orbit m w).v :=
  hw.red.2.2.1 _ (right_mem_Icc.mpr hw.time.1.le)

lemma Member.section_size (hw : Member W w) : |B.ρ| < (graph ip).A := by
  have hl := hw.lower_terminal
  have hk : -(graph ip).A < (graph ip).low (orbit m w).v := (abs_lt.mp hl.2.1).1
  exact abs_lt.mpr ⟨(hk.trans_le hl.2.2.2.1).trans hw.simple.2.2.1,
    (le_max_left _ _).trans_lt W.chart.1⟩

lemma Member.section_variation (hw : Member W w) :
    HasFDerivAt ((graph ip).U B.ρ) (sectionD (graph ip) (orbit m w) B) (orbit m w).v := by
  have hi := (W.chart.2.2.2.2.2.2 _ hw.lower_terminal.1 _ hw.section_size).1
  have hd : DifferentiableAt ℝ (surface (graph ip)) (B.ρ,(orbit m w).v) :=
    hi.2.2.2.2.1.differentiableAt (by norm_num)
  have he := hd.hasFDerivAt.comp (g:=surface (graph ip)) (f:=fun v : X => (B.ρ,v))
    (orbit m w).v ((hasFDerivAt_const B.ρ _).prodMk (hasFDerivAt_id _))
  convert he using 1
  · rfl
  ext1 y
  exact surface_v hd y

def baseD (P : Linearized W w) : X →L[ℝ] Exit :=
  (timeD P).prod ((fieldD P).prod ((sectionD (graph ip) (orbit m w) B).comp (fieldD P)))

theorem Member.base_variation (hw : Member W w) (P : Linearized W w) :
    HasFDerivAt (fun y => base 0 B m (w+Q y)) (baseD P) (0:X) := by
  have hv := hw.field_variation P
  have hs : HasFDerivAt ((graph ip).U B.ρ) (sectionD (graph ip) (orbit m w) B)
      (orbit m (w+Q 0)).v := by
    rw [← QCLM_eq_Q,map_zero,add_zero]
    exact hw.section_variation
  simp only [base,W.eq]
  exact (hw.time_variation P).prodMk (hv.prodMk (hs.comp (f:=fun y => (orbit m (w+Q y)).v) (0:X) hv))

end FoldExit.Sensitivity
