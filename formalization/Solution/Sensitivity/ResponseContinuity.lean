module

public import Solution.Sensitivity.ChartContinuity
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! # Continuous response to jointly varying entrance profiles and directions -/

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

variable {x q₀ : ι → X}

theorem baseD_limit (hw : Member W w) (P : Linearized W w)
    (hx : Tendsto x l (𝓝 w)) (hm : ∀ᶠ i in l, Member W (x i))
    (R : ∀ i, Linearized W (x i)) (hV : Tendsto (fun i => (orbit m (x i)).V) l (𝓝 (orbit m w).V))
    (hq : Tendsto q₀ l (𝓝 y)) :
    Tendsto (fun i => baseD (R i) (q₀ i)) l (𝓝 (baseD P y)) := by
  have hv := terminal_limit hw hx hm
  have hn := ((hw.height_regular.fderiv_right
    (by norm_num : (1:WithTop ℕ∞)+1 ≤ 4)).continuousAt.tendsto).comp hv
  have hs := ((hw.section_regular.fderiv_right
    (by norm_num : (1:WithTop ℕ∞)+1 ≤ 5)).continuousAt.tendsto).comp hv
  have h₁ := apply_limit (terminal_operator_limit hw P hx hm R)
    ((QCLM.continuous.tendsto _).comp hq)
  have h₂ := apply_limit hn hV
  have ht : Tendsto (fun i => timeD (R i) (q₀ i)) l (𝓝 (timeD P y)) :=
    (h₂.inv₀ hw.transverse.ne).neg.mul (apply_limit hn h₁)
  have hf : Tendsto (fun i => fieldD (R i) (q₀ i)) l (𝓝 (fieldD P y)) :=
    h₁.add (ht.smul hV)
  have hg := apply_limit hs hf
  exact ht.prodMk_nhds (hf.prodMk_nhds hg)

abbrev derivative (B : Box) (m : Family) (w : X) :=
  fderiv ℝ (fun y => base 0 B m (w+Q y)) (0:X)

theorem Member.derivative_spec (hw : Member W w) :
    HasFDerivAt (fun y => base 0 B m (w+Q y)) (derivative B m w) (0:X) := by
  obtain ⟨P⟩ := hw.linearized
  exact (hw.base_variation P).differentiableAt.hasFDerivAt

theorem response_limit (hw : Member W w)
    (hx : Tendsto x l (𝓝 w)) (hm : ∀ i, Member W (x i)) (hc : 0 < C)
    (hs : Sob p 4 (orbit m w).v C) (hb : ∀ᶠ i in l, Sob p 4 (orbit m (x i)).v C)
    (hq : Tendsto q₀ l (𝓝 y)) :
    Tendsto (fun i => derivative B m (x i) (q₀ i)) l (𝓝 (derivative B m w y)) := by
  obtain ⟨P⟩ := hw.linearized
  let R := fun i => Classical.choice (hm i).linearized
  have hu := Eventually.of_forall (f:=l) hm
  have hv := velocity_limit hw hx hu hc hs hb
  have he : derivative B m w = baseD P := (hw.base_variation P).fderiv
  rw [he]
  exact (baseD_limit hw P hx hu R hv hq).congr (fun i =>
    DFunLike.congr_fun ((hm i).base_variation (R i)).fderiv.symm (q₀ i))

end FoldExit.Sensitivity
