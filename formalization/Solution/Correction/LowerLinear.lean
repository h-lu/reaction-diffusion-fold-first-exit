module

public import Solution.Correction.LowerEquation

@[expose] public section

/-! # Common linear equation for spatial changes and the lag -/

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

def Linear (p : Model) (n : ℕ) (a w d : X) :=
  proj n w = w ∧ lap p w (-proj n (specMul p a w+d))

abbrev rx (p : Model) (φ : Reaction) (u v : X) := react p (dx φ) 0 u v
abbrev ry (p : Model) (φ : Reaction) (u v : X) := react p (dy φ) 0 u v
abbrev re (p : Model) (φ : Reaction) (u v : X) := react p (de φ) 0 u v

structure AtRoot (ip : IncomingParams p) (n : ℕ) (v : X) : Prop extends RootField ip n v where
  positive : 0 < (buildChart ip.rp.fc n).height v

lemma AtRoot.safe (hr : AtRoot ip n v) : safe p 0 (lowerU ip.rp.fc n v) v :=
  ip.hsafe_ball 0 ⟨le_rfl,ip.he_safe_pos.le⟩ _ _ hr.graph hr.small

lemma Patch.root (H : Patch h) (n : ℕ) (hx : x ∈ ball p B) (ht : t ∈ Icc 0 H.d) :
    AtRoot ip n (slowPath p m n x t) := by
  have hu := input_red h.H n hx
  exact ⟨hu.field _ ⟨ht.1,ht.2.trans (H.stop n hx).le⟩,
    hu.red.2.2.2.2.1 t ⟨ht.1,ht.2.trans_lt (H.stop n hx)⟩⟩

lemma AtRoot.linear (hr : AtRoot ip n v) (hp : proj n w = w) :
    let u := lowerU ip.rp.fc n v
    Linear p n (rx p p.f u v) (lowerD ip.rp.fc n v w) (specMul p (ry p p.f u v) w) := by
  intro u
  have hL := ip.rp.fc.fb.hL
  have hu := hr.toRootField.lower
  have he := lowerD_eq hu hr.positive hr.safe hp
  have hi : proj n (-fastV p n u v w) = -fastV p n u v w := by
    rw [fastV,fderiv_F_v_eq_mulX hL n hr.safe,← projCLM_eq_proj n (-_),
      map_neg,projCLM_eq_proj,proj_idem]
  obtain ⟨hw,hl⟩ := solveLin_spec ip.rp.fc n hu hr.positive hi
  rw [← he] at hw hl
  refine ⟨hw,?_⟩
  rw [fastV,fderiv_F_v_eq_mulX hL n hr.safe,fderiv_F_u_eq_mulX hL n hr.safe,
    mul_eq hL,mul_eq hL] at hl
  rw [← projCLM_eq_proj,map_add,projCLM_eq_proj,projCLM_eq_proj,neg_add_rev,← sub_eq_add_neg]
  exact hl

lemma AtRoot.lag (hr : AtRoot ip n v) (hl : lap p v (w-slowAt ip n v)) :
    let u := lowerU ip.rp.fc n v
    Linear p n (rx p p.f u v) (incomingR ip.rp.fc n v)
      (re p p.f u v-lowerD ip.rp.fc n v w) := by
  intro u
  have hL := ip.rp.fc.fb.hL
  have hu := hr.toRootField.lower
  obtain ⟨_,hp,hd,_⟩ := incomingK_spec ip.rp.fc n hu hr.positive hr.safe hl
  have hw := proj_lower_deriv ip.rp.fc n hu hr.positive w
  rw [F₁,deriv_F_e hL n hr.safe,fderiv_F_u_eq_mulX hL n hr.safe,mul_eq hL] at hd
  refine ⟨hp,?_⟩
  rw [lowerD,← projCLM_eq_proj,map_add,map_sub,projCLM_eq_proj,projCLM_eq_proj,
    projCLM_eq_proj,hw,neg_add_rev,neg_sub,← sub_eq_add_neg]
  exact hd

end FoldExit.Correction
