module

public import Solution.Remaining.RelativeSlope

@[expose] public section

/-! # The derivative of the graph speed along the attracting branch -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Remaining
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
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}

abbrev point (ip : IncomingParams p) (n : ℕ) (v : X) := (low ip n v,v)
abbrev slope (ip : IncomingParams p) (n : ℕ) (v : X) :=
  vary (meanMap ip.rp.fc) n (point ip n v)
abbrev curvature (ip : IncomingParams p) (n : ℕ) (v : X) :=
  vary (vary (meanMap ip.rp.fc)) n (point ip n v)
abbrev fieldRate (ip : IncomingParams p) (n : ℕ) (v w : X) :=
  fderiv ℝ (meanMap ip.rp.fc n) (point ip n v) (0,w)
abbrev mixedRate (ip : IncomingParams p) (n : ℕ) (v w : X) :=
  fderiv ℝ (vary (meanMap ip.rp.fc) n) (point ip n v) (0,w)

lemma point_mem (hv : RootField ip n v) : point ip n v ∈ Inner.domain ip.rp.fc.fb.gp :=
  in_domain ip hv.mean hv.small

lemma slope_eq (hv : RootField ip n v) :
    slope ip n v = deriv (fun a => speed p n (buildChart ip.rp.fc n) a v) (low ip n v) := by
  obtain ⟨_,_,hf⟩ := extended_control ip.rp.fc.fb.hL ip.rp.fc.fb.gp
  have hd := (hf n _ (domain_hist (point_mem hv))).diff (by decide)
  have he := extended_mean ip.rp.fc.fb.hL n (point_mem hv)
  exact (vary_eq (f := meanMap ip.rp.fc) (n := n) (a := low ip n v) hd).trans he.deriv_eq

lemma rate_eq (hv : RootField ip n v) (w : X) :
    fieldRate ip n v w =
      fderiv ℝ (speed p n (buildChart ip.rp.fc n) (low ip n v)) v w := by
  obtain ⟨_,_,hf⟩ := speed_regular ip.rp.fc.fb.hL ip.rp.fc.fb.gp
  have hx := point_mem hv
  rw [fieldRate,meanMap,(extended_eq ip.rp.fc.fb.hL n hx).fderiv_eq]
  exact congrArg (fun L : X →L[ℝ] ℝ => L w) (second_partial ((hf n _ hx).diff (by decide))).symm

def slopeFloor : ℝ := (5/12)*Real.sqrt (4/11)*Real.sqrt (1/8)

lemma slopeFloor_pos : 0 < slopeFloor := by unfold slopeFloor; positivity

lemma slope_lower (h : Setup ip B m E b θ I) (n : ℕ) (hx : x ∈ ball p B)
    (ht : t ∈ Icc 0 (contact p n m x).T) :
    slopeFloor*Real.sqrt ((contact p n m x).T-t) ≤ -slope ip n (slowPath p m n x t) := by
  have hr := (input_red h.H n hx).field t ht
  have he := height_time (h.H.entry n x hx _ ⟨half_pos h.H.hE,half_lt_self h.H.hE⟩) ht
  rw [slope_eq hr,slopeFloor,mul_assoc _ (Real.sqrt (1/8)),← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/8)]
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((by ring :
    (1:ℝ)/8*((contact p n m x).T-t)=((contact p n m x).T-t)/8).trans_le he))
      (by positivity)).trans (speed_deriv_a_lower_bounds ip.rp.fc n hr.lower).1

lemma slope_end (h : Setup ip B m E b θ I) (n : ℕ) (hx : x ∈ ball p B) :
    slope ip n (contact p n m x).v = 0 := by
  have hr := input_red h.H n hx
  have hv : RootField ip n (contact p n m x).v := hr.field _ (right_mem_Icc.mpr hr.red.1.le)
  have hc := h.H.charts n
  rw [h.H.graph] at hc
  rw [slope_eq hv,low,hr.contact_low]
  exact deriv_speed_critical_eq_zero ip.rp.fc n _ (B := B) hc.1 hc.2.1 hv.lower.1 hr.red.2.2.2.2.2.1

end FoldExit.Remaining
