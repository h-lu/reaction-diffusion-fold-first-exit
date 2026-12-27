module

public import Solution.Analytic.AbsorbDistance

@[expose] public section

/-! # The common analytic neighborhood and its heat trajectories -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Analytic
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
variable {Y Y' W : ℝ × X} {F₀ : ℝ × X → ℝ} {ρ : ℝ}
open FoldExit.CoeffError

structure Window (h : Setup ip B m E b θ I) where
  ctx : Upper.Context h
  zero : ZeroSlow ip
  affine : I.idx = none
  δ : ℝ
  A : ℝ
  C : ℝ
  size : Size ip.rp.fc.fb.gp δ A C
  level : B.ρ ≤ δ
  one : B.δ ≤ 1
  room : B.b+B.δ ≤ budget ip.rp.fc.fb.gp δ

abbrev exponent (p : Model) (B : Box) := heatRadius p B.b/8
abbrev cost (B : Box) := 1+heatCost B.b
abbrev entrance (p : Model) (B : Box) (x : Input) := down p x.2-flat B.b

lemma exponent_pos (h : Setup ip B m E b θ I) : 0 < exponent p B :=
  div_pos (radius_pos ip.rp.fc.fb.hL h.H.hb.1) (by norm_num)

lemma heat_cost_pos (h : Setup ip B m E b θ I) : 0 < cost B :=
  add_pos one_pos (cost_pos h.H.hb.1)

lemma Window.heat (W : Window h) (n : ℕ) (hx : x ∈ ball p B) :
    HeatPoint p n B.b (entrance p B x) (contact p n m x) :=
  heat_point W.zero (input_red h.H n hx)

lemma Window.entrance (W : Window h) (hx : x ∈ ball p B) :
    ‖Analytic.entrance p B x‖ ≤ 1 ∧
    B.b+‖Analytic.entrance p B x‖ ≤ budget ip.rp.fc.fb.gp W.δ := by
  have hy := (down_distance h.hh x.2 B.b).trans hx.2.2
  exact ⟨hy.trans W.one,(add_le_add le_rfl hy).trans W.room⟩

lemma Window.strips (W : Window h) (n : ℕ) (hx : x ∈ ball p B) :
    let z := contact p n m x
    strip (heatRadius p B.b) (budget ip.rp.fc.fb.gp W.δ) z.v ∧
      strip (heatRadius p B.b) (cost B) z.V :=
  (W.heat n hx).strips h.H.hb.1 (W.entrance hx).1 (W.entrance hx).2

lemma Window.speed (W : Window h) (n : ℕ) (hx : x ∈ ball p B) :
    ‖(contact p n m x).V‖ ≤ cost B :=
  (W.strips n hx).2.norm (radius_pos ip.rp.fc.fb.hL h.H.hb.1).le

abbrev residual (ip : IncomingParams p) (B : Box) (m : Family) (n : ℕ) (x : Input) (L : ℝ) :=
  let z := contact p 0 m x
  JetGap ip.rp.fc.fb.hL ip.rp.fc.fb.gp n z.v z.V (meanAt ip 0 z) B.ρ (L*decay (exponent p B) n)

theorem Window.jets (W : Window h) :
    ∃ L > (0:ℝ), ∀ n, ∀ x ∈ ball p B, residual ip B m n x L := by
  have hc := h.H.charts 0
  rw [h.H.graph] at hc
  obtain ⟨L,hL,hu⟩ := fold_jets W.size W.ctx.box.speed hc W.ctx.box.level
    h.H.hρ W.level (radius_pos ip.rp.fc.fb.hL h.H.hb.1) (heat_cost_pos h)
  refine ⟨L,hL,?_⟩
  intro n x hx
  obtain ⟨hf,ha⟩ := Inner.contact_point W.ctx.box.layer h.hh 0 hx
  obtain ⟨hv,hw⟩ := W.strips 0 hx
  exact hu _ hf ha (sample_positive h W.ctx.box.path 0 hx).2 hv hw n

end FoldExit.Analytic
