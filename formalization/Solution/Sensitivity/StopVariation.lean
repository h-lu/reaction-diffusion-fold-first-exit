module

public import Solution.Sensitivity.HeightVariation

@[expose] public section

/-! # Solving for the two derivatives from transversality -/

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

def timeD (P : Linearized W w) : X →L[ℝ] ℝ :=
  (-(normal ip (orbit m w) (orbit m w).V)⁻¹) •
    ((normal ip (orbit m w)).comp (P.final.comp QCLM))

def fieldD (P : Linearized W w) : X →L[ℝ] X :=
  P.final.comp QCLM+(timeD P).smulRight (orbit m w).V

lemma Member.time_variation (hw : Member W w) (P : Linearized W w) :
    HasFDerivAt (fun y => (orbit m (w+Q y)).T) (timeD P) (0:X) := by
  let N := normal ip (orbit m w)
  have hn : N (orbit m w).V ≠ 0 := hw.transverse.ne
  have h₁ := N.hasFDerivAt.comp (0:X) (hw.corrected_variation P)
  have h₂ := (h₁.sub hw.normal_variation).const_smul (-(N (orbit m w).V)⁻¹)
  rw [sub_zero] at h₂
  refine h₂.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  change _ = -(N (orbit m w).V)⁻¹ * (N ((orbit m (w+Q y)).v-
    (orbit m (w+Q y)).T • (orbit m w).V) - N (orbit m (w+Q y)).v)
  rw [map_sub,map_smul,smul_eq_mul]
  field_simp
  ring

lemma Member.field_variation (hw : Member W w) (P : Linearized W w) :
    HasFDerivAt (fun y => (orbit m (w+Q y)).v) (fieldD P) (0:X) := by
  have hd := (hw.corrected_variation P).add ((hw.time_variation P).smul_const (orbit m w).V)
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun y => (sub_add_cancel _ _).symm)

lemma Member.tangent_plane (hw : Member W w) (P : Linearized W w) (y : X) :
    normal ip (orbit m w) (fieldD P y) = 0 := by
  have he := (normal ip (orbit m w)).hasFDerivAt.comp (0:X) (hw.field_variation P)
  exact DFunLike.congr_fun (he.unique hw.normal_variation) y

end FoldExit.Sensitivity
