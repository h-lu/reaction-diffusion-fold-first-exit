module

public import Solution.ExitData.LowerJetDirection

public section

/-! # Mixed scalar coefficient as the transverse derivative of the speed slope -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.ExitData
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}
open FoldExit.Remaining
variable {err : Moment h a → ℝ}
variable {Y Y' : Moment h a → ℕ → X} {g₁ g₂ : Moment h a → ℕ → ℝ}
variable {i : Trial h}
open FoldExit.Resolvent
variable {Q : Selection h f} {F₀ : Upper.Context h}
open FoldExit.FiniteValue
variable {d₀ : RangeData h}
variable {z : Contact} {ι : Type} {D' : Type} [NormedAddCommGroup D']
  {U₁ U₂ : Test d₀ → X}

lemma mixed_direction (hx : SmoothGraph.base fc n z ∈ Inner.domain fc.fb.gp) (w : X) :
    mixed fc n z w = fderiv ℝ (vary (meanMap fc) n) (SmoothGraph.base fc n z) (0,w) := by
  let x := SmoothGraph.base fc n z
  let f := jointSpeed fc.fb.hL fc.fb.gp n
  obtain ⟨C,_,hb⟩ := speed_regular fc.fb.hL fc.fb.gp
  have hf := hb n x hx
  have he : fderiv ℝ (meanMap fc n) =ᶠ[𝓝 x] fderiv ℝ f := (extended_eq fc.fb.hL n hx).fderiv
  let L := ContinuousLinearMap.apply ℝ ℝ ((1:ℝ),(0:X))
  have he' : vary (meanMap fc) n =ᶠ[𝓝 x] L ∘ (fderiv ℝ f) :=
    he.mono fun y hy => congrArg L hy
  have hd := (L.hasFDerivAt.comp x (hf.derivative.diff (by decide)).hasFDerivAt).fderiv
  rw [he'.fderiv_eq,hd]
  exact (hf.smooth.isSymmSndFDerivAt (by norm_num)).eq (1,0) (0,w)

lemma test_mixed (d₀ : RangeData h) :
    paired Test.rate (fun z : Test d₀ => mixed ip.rp.fc z.n (stage z z.n) (stage z z.n).V)
      (fun z => mixed ip.rp.fc 0 (stage z 0) (stage z 0).V) := by
  have hh := extended_control ip.rp.fc.fb.hL ip.rp.fc.fb.gp
  have he := extended_comparison ip.rp.fc.fb.hL ip.rp.fc.fb.gp
  obtain ⟨hv,hr⟩ := test_velocities d₀
  have hp := third_order_direction (test_inputs d₀) (test_floor d₀) hh.vary_step
    (he.vary_step hh (by decide)) hv hr
  exact hp.congr (fun z => (mixed_direction (base_domain z z.n) _).symm)
    (fun z => (mixed_direction (base_domain z 0) _).symm)

end FoldExit.ExitData
