module

public import Solution.Correction.ComparisonAssembly

@[expose] public section

/-! # A neighborhood where the shifted fast multiplier is small -/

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

abbrev order (p : Model) := p.h-1
abbrev damping (p : Model) (B : Box) := dissipation p B.b
abbrev around (p : Model) (B : Box) (δ : ℝ) (u v : X) :=
  nearCenter p B.b (order p) u v δ

structure Zone (h : Setup ip B m E b θ I) (δ : ℝ) (u v : X) : Prop where
  range : Range p h.R ip.R_inc 0 u v
  near : around p B δ u v

def fieldBound (p : Model) (B : Box) (δ : ℝ) :=
  δ + max |center p B.b| |B.b|

lemma Zone.fields (hz : Zone h δ u v) : Fields p (order p) u v (fieldBound p B δ) := by
  have hf := sob_add hz.near.fast (sob_flat p _ (center p B.b))
  have hs := sob_add hz.near.slow (sob_flat p _ B.b)
  rw [sub_add_cancel] at hf hs
  exact ⟨hf.mono (add_le_add le_rfl (le_max_left _ _)),
    hs.mono (add_le_add le_rfl (le_max_right _ _))⟩

lemma Zone.mix (hz : Zone h δ u v) (hz' : Zone h δ u' v') (ht : t ∈ Icc (0:ℝ) 1) :
    Zone h δ (Tails.mix u u' t) (Tails.mix v v' t) := by
  have hr := hz.range.mix hz'.range ht
  rw [mix_self] at hr
  exact ⟨hr,mix_near hz.near hz'.near ht⟩

abbrev along (p : Model) (φ : Reaction) (u v w y : X) := chord p φ 0 u v 0 w y

structure Patch (h : Setup ip B m E b θ I) where
  δ : ℝ
  d : ℝ
  radius : 0 < δ
  pos : 0 < d
  time : d ≤ B.b/4
  localData : localOn p B m E d δ
  shift : ∀ {u v u' v' : X}, Zone h δ u v → Zone h δ u' v' →
    controls p (order p) (along p (dx p.f) u v u' v'-flat (-damping p B)) (damping p B/4)

lemma patch_exists (F : Upper.Context h) : Nonempty (Patch h) := by
  have hR := h.W.region
  have h₀ := center_range h.H hR h.hh F.fast.le F.slow.le
  have hp := h.W.slope
  have hc := cost_pos p (order p)
  obtain ⟨δ,hδ,hs⟩ := center_average ip.rp.fc.fb.hL (hR.fast.partial (1,0,0)) h₀ (order p)
    (show 0 < damping p B/4/cost p (order p) from div_pos (by exact div_pos hp (by norm_num)) hc)
  obtain ⟨d,hd,ht,hl⟩ := LocalFlow.common_time h.H h.hh h.smooth F.inside hδ
  refine ⟨⟨δ,d,hδ,hd,ht,hl,?_⟩⟩
  intro u v u' v' hz hz'
  have ht := hs hz.range hz'.range (by rw [abs_zero]; exact hδ.le) hz.near hz'.near
  rw [show -damping p B = dx p.f (center p B.b,B.b,0) by unfold damping dissipation; ring]
  exact (controls.of_sob ht).mono (by field_simp; exact le_rfl)

end FoldExit.Correction
