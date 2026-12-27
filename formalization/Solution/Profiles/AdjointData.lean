module

public import Solution.Profiles.ResolventContinuity

@[expose] public section

/-! # A neighborhood with uniform control of the elliptic equation -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Profiles

set_option autoImplicit false
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming
open FoldExit.Observation FoldExit.Estimate FoldExit.Regularity FoldExit.Smoothing
open FoldExit.ReducedError FoldExit.Tails FoldExit.LocalFlow FoldExit.Leakage FoldExit.Sensitivity FoldExit.Kernel
open FoldExit.Coupling FoldExit.Background FoldExit.Principal FoldExit.Detection

variable {p : Model} {B D : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {W : Sensitivity.Domain ip B m} {hl : 0 < p.L}
  {u v w z : X} {ys : ℕ → Input} {ts ss : ℕ → ℝ}
  {φ ψ : Reaction} {lam : Option ℝ} {fast : Bool} {Z Y : X →L[ℝ] X}


open FoldExit.Dual FoldExit.Stationary FoldExit.Homogeneous FoldExit.Curvature FoldExit.Density
variable {ι : Type} {l : Filter ι} {r : ι → ℝ} {vs : ι → X} {u' v' w' z' : X}

open FoldExit.Boundary FoldExit.ArcTest
variable {q₀ : Plane} {u₀ v₀ : ℝ} {ψ₀ : ℝ → ℝ}


open FoldExit.Convolution

def coefficient (p : Model) (m : Family) (φ : Reaction) (v : X) :=
  react p (dx φ) 0 ((m.graph 0).lower v) v

lemma range_at_rest (h : Setup ip B m E b θ I) (hx : constantFast p B v ∈ ball p B) :
    Range p h.R ip.R_inc 0 ((m.graph 0).lower (down p v)) (down p v) := by
  have hh := Background.data (x:=constantFast p B v) h hx
  exact ⟨h.W.region.cover,by rw [abs_zero]; exact h.W.region.pos.le,hh.stationary,hh.size.le⟩

lemma near_controls (J : Upper.Context h) :
    ∀ᶠ v in nearMean B.b, controls p 0
      (coefficient p m p.f (down p v) - flat (-dissipation p B.b)) (dissipation p B.b/4) := by
  have hl := ip.rp.fc.fb.hL
  have h₀ := center_range h.H h.W.region h.hh J.fast.le J.slow.le
  have hc := cost_pos p 0
  obtain ⟨a,ha,hh⟩ := center_continuity hl (h.W.region.fast.partial (1,0,0)) h₀ 0
    (show 0 < dissipation p B.b/4/cost p 0 from div_pos (div_pos h.W.slope (by norm_num)) hc)
  have hv := Density.down_limit (p:=p) h.hh (show Tendsto id (nearMean B.b) (nearMean B.b) from tendsto_id)
  have hu := (Memory.lower_at_flat J.box.layer).1.tendsto.comp hv
  rw [(Memory.lower_at_flat J.box.layer).2] at hu
  filter_upwards [small_fields (B:=B) hu hv ha,nearby J one_pos] with v hn hx
  have hd := hh (range_at_rest (v:=v) h hx.1) (by rw [abs_zero]; exact ha.le) hn
  rw [show -dissipation p B.b = dx p.f (center p B.b,B.b,0) by unfold dissipation; ring]
  exact (controls.of_sob hd).mono (by field_simp; exact le_rfl)

structure RegularInput (h : Setup ip B m E b θ I) (v : X) : Prop where
  mem : constantFast p B v ∈ ball p B
  small : tiny p B.b b (constantFast p B v)
  root : ContDiffAt ℝ 1 (m.graph 0).lower (down p v)
  density : represented p B m v
  control : controls p 0 (coefficient p m p.f (down p v) - flat (-dissipation p B.b))
    (dissipation p B.b/4)

lemma near_regular (J : Upper.Context h) (hw : B.δ < W.radius) :
    ∀ᶠ v in nearMean B.b, RegularInput h v := by
  have hv := Density.down_limit (p:=p) h.hh (show Tendsto id (nearMean B.b) (nearMean B.b) from tendsto_id)
  have he : ∀ᶠ v in 𝓝 (flat B.b), ContDiffAt ℝ 1 (m.graph 0).lower v :=
    ((root_regular h W).of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)).eventually (by norm_num)
  filter_upwards [nearby J h.near.pos,hv.eventually he,near_represented J hw,near_controls J]
    with v hx hr hd hc
  exact ⟨hx.1,hx.2,hr,hd,hc⟩

lemma RegularInput.equation (hv : RegularInput h v) :
    lap p (propagated ip.rp.fc.fb.hL B m (down p v)) (forcing ip.rp.fc.fb.hL B m (down p v)) :=
  propagated_lap (x:=constantFast p B v) h hv.mem hv.small

end FoldExit.Profiles
