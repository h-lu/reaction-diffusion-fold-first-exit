module

public import Solution.Correction.LowerLinear

@[expose] public section

/-! # Pointwise forms of the two sources in the first variation -/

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

abbrev slowD (ip : IncomingParams p) (n : ℕ) (v : X) :=
  fderiv ℝ (slow p n (buildChart ip.rp.fc n)) v

lemma AtRoot.chain (hr : AtRoot ip n v) (hc : chartOK p n (buildChart ip.rp.fc n) B)
    (w : X) :
    let u := lowerU ip.rp.fc n v
    slowD ip n v w =
      fderiv ℝ (fun u' => G p n 0 u' v) u (lowerD ip.rp.fc n v w) +
      fderiv ℝ (fun v' => G p n 0 u v') v w := by
  intro u
  let g := buildChart ip.rp.fc n
  let F := fun y : X × X => G p n 0 y.1 y.2
  have hf : DifferentiableAt ℝ F (u,v) :=
    ((contDiffAt_G ip.rp.fc.fb.hL n hr.safe).comp (u,v)
      ((contDiffAt_const (c := (0:ℝ))).prodMk contDiffAt_id)).differentiableAt (by simp)
  have hi := (hr.lower_diff hc hr.positive).hasFDerivAt
  have h₁ := (hf.hasFDerivAt.comp (f := fun y : X => (g.lower y,y)) v
    (hi.prodMk (hasFDerivAt_id _))).fderiv
  have h₂ := (hf.hasFDerivAt.comp (f := fun y : X => (y,v)) u
    ((hasFDerivAt_id _).prodMk (hasFDerivAt_const v _))).fderiv
  have h₃ := (hf.hasFDerivAt.comp (f := fun y : X => (u,y)) v
    ((hasFDerivAt_const u _).prodMk (hasFDerivAt_id _))).fderiv
  change fderiv ℝ (F ∘ fun y => (g.lower y,y)) v w =
    fderiv ℝ (F ∘ fun y => (y,v)) u (lowerD ip.rp.fc n v w) +
    fderiv ℝ (F ∘ fun y => (u,y)) v w
  rw [h₁,h₂,h₃]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply,zero_apply,← map_add,Prod.mk_add_mk,zero_add,add_zero]

lemma AtRoot.source (hr : AtRoot ip n v) (hc : chartOK p n (buildChart ip.rp.fc n) B)
    (hR : Region ip R) (hv : Range p R ip.R_inc 0 (lowerU ip.rp.fc n v) v) (w : X) :
    let u := lowerU ip.rp.fc n v
    slowD ip n v w = proj n (Q (row p (rx p p.g u v) (ry p p.g u v)
      (lowerD ip.rp.fc n v w) w)) := by
  intro u
  have hL := ip.rp.fc.fb.hL
  rw [hr.chain hc,fderiv_G_u hL n hr.safe,fderiv_G_v hL n hr.safe,
    row,← QCLM_eq_Q (_+_),map_add,QCLM_eq_Q,QCLM_eq_Q,← projCLM_eq_proj n (_+_),
    map_add,projCLM_eq_proj,projCLM_eq_proj]
  rw [← derivative_product hL (hR.slow.partial (1,0,0)) hv,
    ← derivative_product hL (hR.slow.partial (0,1,0)) hv]
  rfl

lemma AtRoot.correction (hr : AtRoot ip n v) (hR : Region ip R)
    (hv : Range p R ip.R_inc 0 (lowerU ip.rp.fc n v) v) :
    let u := lowerU ip.rp.fc n v
    incomingK ip.rp.fc n v = proj n (Q (specMul p (rx p p.g u v) (incomingR ip.rp.fc n v)+
      re p p.g u v)) := by
  intro u
  have hL := ip.rp.fc.fb.hL
  rw [incomingK,G₁,deriv_G_e hL n hr.safe,fderiv_G_u hL n hr.safe,
    ← QCLM_eq_Q (_+_),map_add,QCLM_eq_Q,QCLM_eq_Q,← projCLM_eq_proj n (_+_),
    map_add,projCLM_eq_proj,projCLM_eq_proj]
  rw [← derivative_product hL (hR.slow.partial (1,0,0)) hv]
  rfl

end FoldExit.Correction
