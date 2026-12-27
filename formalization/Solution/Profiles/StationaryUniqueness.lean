module

public import Solution.Profiles.EntranceLimit

public section

/-! # Local uniqueness for the full stationary equation on the attracting branch -/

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

open FoldExit.Convolution FoldExit.Correction

lemma linear_difference (hl : 0 < p.L) (hf : regularOn φ δ)
    (hr : Range p δ C 0 u v) (hr' : Range p δ C 0 u' v)
    (hu : lap p u (-react p φ 0 u v)) (hu' : lap p u' (-react p φ 0 u' v)) :
    Linear p 0 (chord p (dx φ) 0 u v 0 u' v) (u'-u) 0 := by
  refine ⟨proj_zero _,?_⟩
  have hh := lap_subtract hu' hu
  rw [← neg_sub',react_chord hl hf hr hr',sub_self,sub_self,zero_smul,add_zero,
    ← Dual.mul_eq hl _ (0:X),← mulXCLM_apply p hl _ (0:X),map_zero,add_zero] at hh
  rw [proj_zero,add_zero]
  exact hh

lemma local_unique (J : Upper.Context h) :
    ∃ a > (0:ℝ), ∀ {u v u'}, Range p h.R ip.R_inc 0 u v → Range p h.R ip.R_inc 0 u' v →
      nearCenter p B.b 0 u v a → nearCenter p B.b 0 u' v a →
      lap p u (-react p p.f 0 u v) → lap p u' (-react p p.f 0 u' v) → u' = u := by
  have hl := ip.rp.fc.fb.hL
  have hf := h.W.region.fast
  have h₀ := center_range h.H h.W.region h.hh J.fast.le J.slow.le
  have hg := h.W.slope
  have hc := cost_pos p 0
  obtain ⟨a,ha,hh⟩ := center_average hl (hf.partial (1,0,0)) h₀ 0
    (show 0 < dissipation p B.b/4/cost p 0 from div_pos (div_pos hg (by norm_num)) hc)
  refine ⟨a,ha,?_⟩
  intro u v u' hr hr' hn hn' hu hu'
  have hd := hh hr hr' (by rw [abs_zero]; exact ha.le) hn hn'
  have ht := (linear_difference hl hf hr hr' hu hu').inverse hl hg
    (k:=0) (j:=0) (by
      rw [show -dissipation p B.b = dx p.f (center p B.b,B.b,0) by unfold dissipation; ring]
      exact (controls.of_sob hd).mono (by field_simp; exact le_rfl)) (by decide)
  simpa [lower_zero,sub_eq_zero] using ht

lemma center_inside (h : Setup ip B m E b θ I) (W : Sensitivity.Domain ip B m) :
    ‖flat (center p B.b)‖ < ip.R_inc := by
  have he := (root_at_center W).graph
  rw [(homogeneous_lower ip.rp 0 h.H.hb).2.2] at he
  exact he

lemma small_fields {us : ι → X} (hu : Tendsto us l (𝓝 (flat (center p B.b))))
    (hv : Tendsto vs l (𝓝 (flat B.b))) (ha : 0 < a) :
    ∀ᶠ i in l, nearCenter p B.b 0 (us i) (vs i) a := by
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hu).eventually_le_const ha,
    (tendsto_iff_norm_sub_tendsto_zero.mp hv).eventually_le_const ha] with i h₁ h₂
  exact ⟨sob_zero.mpr h₁,sob_zero.mpr h₂⟩

end FoldExit.Profiles
