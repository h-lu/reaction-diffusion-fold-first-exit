module

public import Solution.Profiles.SlowSlope

@[expose] public section

/-! # Local bounds for the substitution on pairs of small spatial fields -/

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

structure Local (p : Model) (φ : Reaction) where
  radius : ℝ
  size : ℝ
  pos : 0 < radius
  small : 0 < size
  cover : embedding p * size ≤ radius
  reg : regularOn φ radius

lemma local_of_near (p : Model) (hs : ∀ᶠ z in 𝓝 (0:State), ContDiffAt ℝ ∞ φ z) :
    Nonempty (Local p φ) := by
  obtain ⟨a,ha,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  have he := embedding_nn p
  have hp : 0 < embedding p+1 := by positivity
  refine ⟨⟨a,a/(embedding p+1),ha,by positivity,?_,fun _ hz => h hz⟩⟩
  rw [← mul_div_assoc,div_le_iff₀ hp]
  linarith only [ha]

lemma origin_center (p : Model) : center p 0 = 0 := by
  have he : roots p 0 = ∅ := by
    ext t
    simp [roots]
  rw [center,he,Real.sInf_empty]

lemma Local.range (L₀ : Local p φ) (hu : ‖u‖ ≤ L₀.size) (hv : ‖v‖ ≤ L₀.size) :
    Range p L₀.radius L₀.size 0 u v :=
  ⟨L₀.cover,by rw [abs_zero]; exact L₀.pos.le,hu,hv⟩

lemma Local.origin (L₀ : Local p φ) : Range p L₀.radius L₀.size 0 (0:X) (0:X) :=
  L₀.range (by rw [norm_zero]; exact L₀.small.le) (by rw [norm_zero]; exact L₀.small.le)

lemma Local.near (L₀ : Local p φ) :
    ∀ᶠ y in 𝓝 (0:Input), Range p L₀.radius L₀.size 0 y.1 y.2 := by
  filter_upwards [Metric.ball_mem_nhds (0:Input) L₀.small] with y hy
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def] at hy
  exact L₀.range (max_lt_iff.mp hy).1.le (max_lt_iff.mp hy).2.le

lemma Local.averages (L₀ : Local p φ) (hl : 0 < p.L)
    (hs : regularOn ψ L₀.radius) (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 ((0:Input),(0:Input)), Sob p 0
      (chord p ψ 0 y.2.1 y.2.2 0 y.1.1 y.1.2-flat (ψ 0)) δ := by
  have h₀ : Range p L₀.radius L₀.size 0 (flat (center p 0)) (flat 0) := by
    rw [origin_center,flat_zero]; exact L₀.origin
  obtain ⟨a,ha,h⟩ := center_average hl hs h₀ 0 hδ
  have ht : ∀ᶠ y in 𝓝 (0:Input), Range p L₀.radius L₀.size 0 y.1 y.2 ∧
      nearCenter p 0 0 y.1 y.2 a := by
    filter_upwards [L₀.near,Metric.ball_mem_nhds (0:Input) ha] with y hy hh
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hh
    refine ⟨hy,?_⟩
    constructor
    · simpa only [origin_center,flat_zero,sub_zero,sob_zero] using hh.1.le
    · simpa only [flat_zero,sub_zero,sob_zero] using hh.2.le
  filter_upwards [(continuous_fst.tendsto ((0:Input),(0:Input))).eventually ht,
    (continuous_snd.tendsto ((0:Input),(0:Input))).eventually ht] with y hu hv
  simpa only [origin_center] using! h hv.1 hu.1 (by rw [abs_zero]; exact ha.le) hv.2 hu.2

end FoldExit.Profiles
