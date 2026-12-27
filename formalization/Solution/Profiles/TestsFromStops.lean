module

public import Solution.Profiles.ObservedTest

@[expose] public section

/-! # Reduction to vanishing of the terminal Cauchy data -/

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


def endData (hl : 0 < p.L) (B : Box) (m : Family) (t : ℝ) :=
  ∀ A ≥ (0:ℝ), ∀ᶠ v in nearMean B.b,
    Smoothing.atInput p 4 (constantFast p B v) A →
    site p m (down p v) t = Entry.point p B.b → stopped hl B m (down p v) t

variable {R : SlowValue p B} (P : Compensation R (primary p j) (secondary p j))


include P in
lemma Compensation.tests (ha : admissible p) (J : Upper.Context h) (hw : B.δ < W.radius)
    (hj : 0 < j) (he : amplitude ip B m R j ≠ 0)
    (hk : ∀ᶠ v in nearMean B.b, ∀ t ∈ domK p,
      -zeroParam (dx p.f) (site p m (down p v) t) / μ p j ∈ Icc (0:ℝ) (1/16))
    (hz : endData ip.rp.fc.fb.hL B m (arc p j stop)) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), Nonempty (Experiment (coupling p B (R.path j)) s) := by
  have hl := ip.rp.fc.fb.hL
  have hx := primary_shape p j
  have hy := secondary_shape hl j
  have hv := P.near hl h.hh hx hy
  obtain ⟨A,hA,hb⟩ := P.bounds hl h.hh hx hy 4
  have hd := hv.eventually ((nearby J h.near.pos).and (hk.and (hz A hA)))
  filter_upwards [P.approx ha J hw hj he,hd.filter_mono nhdsWithin_le_nhds,
    hb.filter_mono nhdsWithin_le_nhds,(P.arc_state J W hj).filter_mono nhdsWithin_le_nhds]
    with s hs hd hb hr
  obtain ⟨⟨h₁,h₂⟩,hk',hz'⟩ := hd
  refine observed (x:=constantFast p B (P.entry s)) h h₁ h₂ hj s _ _ (hz' hb ?_) hs hk' ?_
  · obtain ⟨hu,hw⟩ := hr _ (right_mem_Ioc.mpr stop_pos)
    rw [site,hu,hw,stop,Real.cos_pi_div_two,mul_zero,add_zero,R.base]; rfl
  intro t ht
  obtain ⟨hu,hw⟩ := hr _ ht
  change zeroParam (dx p.g) (site p m (down p (P.entry s)) (arc p j t)) = _
  rw [site,hu,hw]; rfl

lemma conflict (ha : admissible p) (J : Upper.Context h) (hw : B.δ < W.radius)
    (hy : transversal p B.b) (hs : Separate p B d)
    (hz : ∀ᶠ j in atTop, endData ip.rp.fc.fb.hL B m (arc p j stop)) : False := by
  obtain ⟨R⟩ := slow_value J hy
  have hl := ip.rp.fc.fb.hL
  apply Profiles.contradiction J.reg hs hl
  filter_upwards [hz,amplitude_ne J R,small_potential J,eventually_gt_atTop 0] with j hz he hk hj
  obtain ⟨P⟩ := compensate R J (primary_shape p j).2.2 (secondary_shape hl j).2.2
    (primary_mean p hj) (bump_mean hl hj)
  exact ⟨⟨R.path j,R.base j,(R.path_regular j).1,(R.path_regular j).2,P.tests ha J hw hj he hk hz⟩⟩

end FoldExit.Profiles
