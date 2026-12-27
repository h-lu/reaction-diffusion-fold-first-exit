module

public import Solution.ArcTest.AffineCoefficient

@[expose] public section

/-! # Reduction of the separate-germ case to two spatial frequencies -/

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

def coupling (p : Model) (B : Box) (v : ℝ → ℝ) (s : ℝ) :=
  dx p.g (center p B.b + s,v s,0)

structure Curve (p : Model) (B : Box) (j : ℕ) where
  val : ℝ → ℝ
  base : val 0 = B.b
  cont : ∀ᶠ s in 𝓝 (0:ℝ), ContinuousAt val s
  fast : ∀ᶠ s in 𝓝 (0:ℝ), p.f (center p B.b + s,val s,0) = μ p j*s
  tests : ∀ᶠ s in 𝓝[≠] (0:ℝ), Nonempty (Experiment (coupling p B val) s)

lemma center_zero (hr : Entry.RegularPoint p B.b) (hs : Separate p B d) :
    dx p.g (state p B) = 0 := by
  have hz : du (Entry.slow p) (Entry.point p B.b) = 0 := by
    by_contra hn
    have ht := (Entry.du_smooth (Entry.slow_smooth hr.smooth.self_of_nhds)).continuousAt
    apply hs.fast
    filter_upwards [hs.vanishing,ht.eventually (eventually_ne_nhds hn)] with y hy he
    exact (mul_eq_zero.mp hy.2).resolve_right he
  exact (at_zero_dx hr.smooth.self_of_nhds.2).symm.trans hz

lemma Curve.tends (R : Curve p B j) : Tendsto R.val (𝓝 0) (𝓝 B.b) := by
  have ht := R.cont.self_of_nhds.tendsto
  rwa [R.base] at ht

lemma Curve.zero (R : Curve p B j) (hr : Entry.RegularPoint p B.b) (hs : Separate p B d) :
    ∀ᶠ s in 𝓝 (0:ℝ), du (Entry.slow p) (center p B.b+s,R.val s) = 0 := by
  have ht : Tendsto (fun s : ℝ => center p B.b+s) (𝓝 0) (𝓝 (center p B.b)) := by
    simpa only [add_zero] using (show Continuous (fun s : ℝ => center p B.b+s) by fun_prop).tendsto 0
  have hd := (ht.prodMk_nhds R.tends).eventually hr.smooth
  have hc : ∀ᶠ s in 𝓝 (0:ℝ), ContinuousAt (coupling p B R.val) s := by
    filter_upwards [R.cont,hd] with s hv hg
    have hh : ContDiffAt ℝ ∞ (dx p.g) (center p B.b+s,R.val s,0) :=
      (hg.2.fderiv_right (by simp)).clm_apply contDiffAt_const
    exact hh.continuousAt.comp (f:=fun t => (center p B.b+t,R.val t,0))
      ((continuousAt_const.add continuousAt_id).prodMk (hv.prodMk continuousAt_const))
  have h₀ : coupling p B R.val 0 = 0 := by
    rw [coupling,add_zero,R.base]
    exact center_zero hr hs
  filter_upwards [local_zero hc h₀ R.tests,hd] with s hzero hg
  exact (at_zero_dx hg.2).trans hzero

lemma distinct_curves (hr : Entry.RegularPoint p B.b) (hs : Separate p B d)
    (R : Curve p B j) (T : Curve p B k) (hm : μ p j ≠ μ p k) : False := by
  apply hs.coupled
  refine two_curves (hr.smooth.mono fun _ hx => Entry.slow_smooth hx) hs.affine
    R.tends T.tends ?_ (R.zero hr hs) (T.zero hr hs)
  filter_upwards [R.fast.filter_mono nhdsWithin_le_nhds,T.fast.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s hr ht (hs : s ≠ 0)
  intro he
  rw [he,ht] at hr
  exact hm (mul_right_cancel₀ hs hr.symm)

theorem contradiction (hr : Entry.RegularPoint p B.b) (hs : Separate p B d) (hl : 0 < p.L)
    (he : ∀ᶠ j in atTop, Nonempty (Curve p B j)) : False := by
  obtain ⟨j,⟨R⟩⟩ := he.exists
  obtain ⟨k,⟨T⟩,hk⟩ := (he.and ((frequency_limit hl).eventually (eventually_gt_atTop (μ p j)))).exists
  exact distinct_curves hr hs R T hk.ne

end FoldExit.Profiles
