module

public import Solution.Profiles.LocalEvaluation

@[expose] public section

/-! # Vanishing at an interior point where the fast weight is nonzero -/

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


lemma active_value (hv : RegularInput h v) (hf : regularOn φ h.R) (hg : regularOn ψ h.R)
    (hi : reduces ip.rp.fc.fb.hL B m (down p v) φ ψ)
    (hz : ∀ r ∈ domK p, zeroParam ψ (site p m (down p v) r) = 0)
    (ht : t ∈ Ioo (edge p) (p.L/2)) (he : zeroParam φ (site p m (down p v) t) ≠ 0) :
    stopped ip.rp.fc.fb.hL B m (down p v) t := by
  have hl := ip.rp.fc.fb.hL
  let u := (m.graph 0).lower (down p v)
  let f := fun r => (value p u r,value p (down p v) r,(0:ℝ))
  have hc : Continuous f := (continuous_value hl _).prodMk
    ((continuous_value hl _).prodMk continuous_const)
  have hr := (range_at_rest h hv.mem).inside hl
  have hh : ContinuousAt (φ ∘ f) t := (hf (f t) (hr t)).continuousAt.comp hc.continuousAt
  have hn : ∀ᶠ r in 𝓝 t, φ (f r) ≠ 0 := hh.eventually (eventually_ne_nhds he)
  have hp : ∀ᶠ r in 𝓝 t, value p (propagated hl B m (down p v)) r = 0 := by
    filter_upwards [hn,Ioo_mem_nhds ht.1 ht.2] with r hh hr
    have ha : r ∈ domK p := Ioo_subset_Icc_self hr
    have hb := reduces.pointwise (x:=constantFast p B v) hi h hv.mem hf hg ha
    change ψ (f r) * _ + φ (f r) * value p (propagated hl B m (down p v)) r = 0 at hb
    rw [show ψ (f r) = 0 from hz _ ha,zero_mul,zero_add] at hb
    exact (mul_eq_zero.mp hb).resolve_left hh
  exact ⟨hp.self_of_nhds,(field_deriv hl hv.equation t).unique
    ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hp)⟩

def at_active (hl : 0 < p.L) (B : Box) (m : Family) (φ : Reaction) (t : ℝ) :=
  ∀ᶠ v in nearMean B.b, zeroParam φ (site p m (down p v) t) ≠ 0 → stopped hl B m (down p v) t

lemma stop_at_active (ha : admissible p) (J : Upper.Context h) (hw : B.δ < W.radius)
    (hy : transversal p B.b) (hf : regularOn φ h.R) (hg : regularOn ψ h.R)
    (hi : invisible ip.rp.fc.fb.hL B m φ ψ) (ht : t ∈ Ioo (edge p) (p.L/2)) :
    at_active ip.rp.fc.fb.hL B m φ t := by
  have hz := near_sites J (G:=fun y => zeroParam ψ y = 0) (slow_vanishes ha J hw hy hf hg hi)
  filter_upwards [near_regular J hw,hi,hz] with v hv hr he
  exact active_value hv hf hg hr he ht

end FoldExit.Profiles
