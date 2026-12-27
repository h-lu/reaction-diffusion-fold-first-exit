module

public import Solution.Correction.ReducedMass

@[expose] public section

/-! # The lower derivative as a solution of the shifted elliptic problem -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Correction
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
variable {H : Patch h}

abbrev lowerU (fc : FoldChartParams p) (n : ℕ) (v : X) := (buildChart fc n).lower v
abbrev lowerD (fc : FoldChartParams p) (n : ℕ) (v : X) :=
  fderiv ℝ (buildChart fc n).lower v
abbrev fastV (p : Model) (n : ℕ) (u v : X) := fderiv ℝ (fun v' => F p n 0 u v') v

lemma lowerD_eq (ho : onLower p n (buildChart fc n) v)
    (hh : 0 < (buildChart fc n).height v) (hs : safe p 0 (lowerU fc n v) v)
    (hp : proj n w = w) :
    lowerD fc n v w = solveLin fc n v (-fastV p n (lowerU fc n v) v w) := by
  rw [lowerD,← duNeg1_invQ_eq_fderiv_lower fc n ho hh hp]
  have hi := invQCLM_fderiv_F_v fc.fb.hL n hs hp
  have ha := avg_fderiv_F_v_eq_inner fc.fb.hL n hs hp
  let g := buildChart fc n
  let M := mulXNeg1CLM p fc.fb.hL n (graphFv p fc.fb.hL fc.fb.gp n (g.low v) v)
  let q := fastV p n (lowerU fc n v) v w
  change invQCLM p q = M (invQCLM p w) at hi
  change avg q = inner ℝ (M (invQCLM p w)) (flat 1) at ha
  change _ = solveLin fc n v (-q)
  simp only [duNeg1,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply,smul_apply,smul_eq_mul,
    solveStableNeg1CLM_apply]
  rw [solveLin]
  rw [neg_neg,hi,show avg (-q) = -avg q from rfl,ha]
  congr 2
  rw [real_inner_comm]
  exact (show ∀ a b c : ℝ, -a⁻¹*(b+c) = (-c-b)/a by intros; ring) _ _ _

end FoldExit.Correction
