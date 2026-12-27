module

public import Solution.Sensitivity.TerminalContinuity

@[expose] public section

/-! # Continuity of the normal and observation section derivatives -/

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

def minimum (ip : IncomingParams p) (z : X) := (graph ip).hgt ((graph ip).fold z) z

lemma Member.min_regular (hw : Member W w) :
    ContDiffAt ℝ 4 (minimum ip) (Q (orbit m w).v) :=
  hgt_min_contDiffAt ip.rp.fc 0 hw.lower_terminal.1.2.2

lemma height_formula (ip : IncomingParams p) :
    (graph ip).height = fun v => avgCLM v-minimum ip (QCLM v) := by
  funext v
  rw [QCLM_eq_Q]
  rfl

lemma Member.height_regular (hw : Member W w) :
    ContDiffAt ℝ 4 (graph ip).height (orbit m w).v := by
  rw [height_formula]
  have hh := hw.min_regular
  rw [← QCLM_eq_Q] at hh
  exact avgCLM.contDiff.contDiffAt.sub (hh.comp _ QCLM.contDiff.contDiffAt)

lemma Member.section_regular (hw : Member W w) :
    ContDiffAt ℝ 5 ((graph ip).fluct B.ρ) (orbit m w).v := by
  have hi := (W.chart.2.2.2.2.2.2 _ hw.lower_terminal.1 _ hw.section_size).1
  have hd : ContDiffAt ℝ 5 ((graph ip).U B.ρ) (orbit m w).v :=
    hi.2.2.2.2.1.comp (f:=fun v => (B.ρ,v)) _ (contDiffAt_const.prodMk contDiffAt_id)
  simpa only [Chart.U,add_sub_cancel_left] using hd.sub (contDiffAt_const (c:=flat B.ρ))

lemma apply_limit {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : X →L[ℝ] F} {R : ι → X →L[ℝ] F} {x : ι → X} (hr : Tendsto R l (𝓝 A))
    (hx : Tendsto x l (𝓝 y)) : Tendsto (fun i => R i (x i)) l (𝓝 (A y)) := by
  have h : Continuous (fun q : (X →L[ℝ] F) × X => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (h.tendsto _).comp (hr.prodMk_nhds hx)

end FoldExit.Sensitivity
