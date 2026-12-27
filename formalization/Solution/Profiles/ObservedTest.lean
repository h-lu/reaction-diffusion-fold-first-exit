module

public import Solution.Profiles.SmallPotential

@[expose] public section

/-! # A scalar experiment from a profile with zero terminal data -/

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


def stopped (hl : 0 < p.L) (B : Box) (m : Family) (v : X) (t : ℝ) :=
  let z := propagated hl B m v
  value p z t = 0 ∧ flux p z t = 0

lemma flux_scale (hl : 0 < p.L) (hu : lap p u v) (a t : ℝ) :
    flux p (a • u) t = a * flux p u t := by
  exact (field_deriv hl (smul_lap hu a) t).unique
    (((field_deriv hl hu t).const_mul a).congr_of_eventuallyEq
      (Eventually.of_forall (value_smul p a u)))

lemma observed (h : Setup ip B m E b θ I) (hx : x ∈ ball p B)
    (hs : tiny p B.b b x) (hj : 0 < j) (s a : ℝ) (F : ℝ → ℝ)
    (hz : stopped ip.rp.fc.fb.hL B m (down p x.2) (arc p j stop))
    (ha : close (fun t => value p (a • gradient p B m (down p x.2)) (arc p j t)))
    (hk : ∀ t ∈ domK p,
      -zeroParam (dx p.f) (site p m (down p x.2) t) / μ p j ∈ Icc (0:ℝ) (1/16))
    (hg : ∀ t ∈ Ioc 0 stop,
      zeroParam (dx p.g) (site p m (down p x.2) (arc p j t)) = F (s*Real.cos t)) :
    Nonempty (Experiment F s) := by
  let v := down p x.2
  have hl := ip.rp.fc.fb.hL
  let z := propagated hl B m v
  let y := (-μ p j * a) • z
  have hd : lap p z (forcing hl B m v) := propagated_lap h hx hs
  have hy := smul_lap hd (-μ p j*a)
  have hu := along hl hy j
  have hv := along_flux hl hy j
  refine ⟨⟨_,fun t => value p y (arc p j t),fun t => flux p y (arc p j t)/wave p j,
    ha,(continuous_value hl _).continuousAt.comp (arc_deriv p j 0).continuousAt,
    fun t _ => (hu t).continuousAt.continuousWithinAt,
    fun t _ => (hv t).continuousAt.continuousWithinAt,?_,?_,?_,fun t _ => hu t,?_⟩⟩
  · have ht := (hv 0).continuousAt.tendsto
    rw [show arc p j 0 = edge p by simp [arc],flux_left,zero_div] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  · unfold y z v
    rw [value_smul,hz.1,mul_zero]
  · unfold y z v
    rw [flux_scale hl hd,hz.2,mul_zero,zero_div]
  intro t ht
  have he := wave_equation h hx hs hj (Ioo_subset_Icc_self ht) a
  dsimp only at he
  rw [hg _ (Ioo_subset_Ioc_self ht)] at he
  exact ⟨_,hk _ (quarter_mem hl hj (Ioo_subset_Icc_self ht)),he⟩

end FoldExit.Profiles
