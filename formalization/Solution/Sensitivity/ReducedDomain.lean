module

public import Solution.Sensitivity.EndpointOperator

@[expose] public section

/-! # A full X neighborhood of stationary slow data at fixed mean -/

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

abbrev graph (ip : IncomingParams p) := buildChart ip.rp.fc 0
abbrev orbit (m : Family) (w : X) := m.red 0 w
abbrev reaction (ip : IncomingParams p) := slow p 0 (graph ip)
abbrev coefficient (ip : IncomingParams p) (z : Contact) :=
  fun t => fderiv ℝ (reaction ip) (z.path t)

structure Domain (ip : IncomingParams p) (B : Box) (m : Family) where
  op : OperatorWindow ip
  M : ℝ
  path : UniformPath ip B.b M
  D : LagBall ip
  J : LagRates
  radius : ℝ
  pos : 0 < radius
  level : B.b ∈ Ioo 0 ip.rp.b_max
  chart : chartOK p 0 (graph ip) B
  eq : m.graph 0 = graph ip
  window : ∀ w, avg w = B.b → ‖w-flat B.b‖ < radius →
    ReducedWindow ip D 0 B.b 1 1 (orbit m w) w ∧
    RootTube ip D 0 B.b (orbit m w) J ∧
    simple p 0 (graph ip) (orbit m w) B (μ p 1/2)

theorem domains (ip : IncomingParams p) (ha : admissible p) (A : OperatorWindow ip) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ {B : Box} {m : Family} {E : ℝ}, B.b = b →
      PassageBox ip B m E → Nonempty (Domain ip B m) := by
  obtain ⟨D,b₁,h₁,_,hl⟩ := exists_lag_scales ip ha
  obtain ⟨b₂,h₂,_,hw⟩ := reduced_window ip D
  filter_upwards [Ioo_mem_nhdsGT h₁,Ioo_mem_nhdsGT h₂] with b hb₁ hb₂ B m E he Q
  subst b
  let B₀ : Box := ⟨B.b,B.ρ,0,0⟩
  have H := Q.layer.window
  have hc := H.charts 0
  rw [H.graph] at hc
  have hh : max B₀.ρ (2*Real.sqrt B₀.b) < ip.rp.fc.A_c := hc.1
  obtain ⟨J,hJ⟩ := hl _ hb₁
  obtain ⟨d,hd,hδ,hv⟩ := hw (B:=B₀) hb₂ H.hρ hh 1 one_pos 1 one_pos
  refine ⟨⟨A,Q.M,Q.path,D,J,d,hd,H.hb,hc,by rw [H.graph],?_⟩⟩
  intro w hm hr
  have hu := hv 0 w hm hr
  have ht := hJ _ hu.red (by linarith only [hu.lo,H.hb.1]) hu.hi hu.small hu.path
    (proj_zero _)
  rw [orbit,H.red]
  exact ⟨hu,ht,simple_buildContact ip.rp (B:=B₀) 0 H.hb H.hρ hh hm (hr.trans_le hδ)⟩

variable {W : Domain ip B m}

structure Member (W : Domain ip B m) (w : X) : Prop where
  mean : avg w = B.b
  small : ‖w-flat B.b‖ < W.radius

lemma Member.window (h : Member W w) : ReducedWindow ip W.D 0 B.b 1 1 (orbit m w) w :=
  (W.window w h.mean h.small).1

lemma Member.tube (h : Member W w) : RootTube ip W.D 0 B.b (orbit m w) W.J :=
  (W.window w h.mean h.small).2.1

lemma Member.simple (h : Member W w) : simple p 0 (graph ip) (orbit m w) B (μ p 1/2) :=
  (W.window w h.mean h.small).2.2

lemma Member.time (h : Member W w) : (orbit m w).T ∈ Ioc (0:ℝ) 1 :=
  ⟨h.window.red.1,by linarith only [h.window.hi,W.level.2,ip.rp.hb_max_V,ip.rp.hV_red_le_half]⟩

lemma Member.near (h : Member W w) : ∀ᶠ y in 𝓝 (0:X), Member W (w+Q y) := by
  have he : Continuous (fun y : X => ‖w+Q y-flat B.b‖) := by
    simp only [← QCLM_eq_Q]
    fun_prop
  have hh : ‖w+Q 0-flat B.b‖ < W.radius := by
    rw [← QCLM_eq_Q,map_zero,add_zero]
    exact h.small
  filter_upwards [he.continuousAt.eventually (gt_mem_nhds hh)] with y hy
  exact ⟨by change avg w+avg (Q y) = _; rw [h.mean,avg_Q,add_zero],hy⟩

end FoldExit.Sensitivity
