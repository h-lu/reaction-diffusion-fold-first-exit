module

public import Solution.Profiles.ProfileLift

public section

/-! # Mean and first variation in the original entrance coordinates -/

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

variable {R : SlowValue p B} (P : Compensation R x y)

lemma Compensation.low (hl : 0 < p.L) (hh : 1 ≤ p.h) (hx : shape p x) (hy : shape p y) :
    ∀ᶠ s in 𝓝 (0:ℝ), down p (P.entry s) = flat B.b + P.offset s := by
  filter_upwards [P.small hl hx hy (p.h-1) one_pos] with s hs
  rw [entry,down_add hh,down_flat hh,(lift_entry hh hs).1]

lemma Compensation.near (hl : 0 < p.L) (hh : 1 ≤ p.h) (hx : shape p x) (hy : shape p y) :
    Tendsto P.entry (𝓝 0) (nearMean B.b) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr ?_,?_⟩
  · intro ε he
    filter_upwards [P.small hl hx hy (p.h-1) (half_pos he)] with s hs
    rw [entry,dist_eq_norm,add_sub_cancel_left]
    exact (lift_entry hh hs).2.trans_lt (half_lt_self he)
  filter_upwards [P.low hl hh hx hy,P.mean] with s hs hm
  rw [← avg_down hh,hs]
  change avg (flat B.b) + avg (P.offset s) = _
  exact (congrArg₂ (·+·) (avg_flat B.b) hm).trans (add_zero _)

lemma Compensation.scaled (hl : 0 < p.L) (hh : 1 ≤ p.h) (hx : shape p x) (hy : shape p y) :
    Tendsto (fun s : ℝ => s⁻¹ • (down p (P.entry s) - flat B.b)) (𝓝[≠] 0) (𝓝 (lawD R.law x)) := by
  obtain ⟨hd,h₀⟩ := P.law_deriv hl
  have ht := hd.tendsto_slope_zero
  simp only [zero_add,h₀,sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [(P.low hl hh hx hy).filter_mono nhdsWithin_le_nhds] with s hs
  rw [hs,add_sub_cancel_left]

lemma Compensation.bounds (hl : 0 < p.L) (hh : 1 ≤ p.h) (hx : shape p x) (hy : shape p y)
    (k : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ s in 𝓝 (0:ℝ), Smoothing.atInput p k (constantFast p B (P.entry s)) C := by
  refine ⟨max |center p B.b| (|B.b|+1),(abs_nonneg _).trans (le_max_left _ _),?_⟩
  filter_upwards [P.low hl hh hx hy,P.small hl hx hy k one_pos] with s hs hu
  simp only [Smoothing.atInput,constantFast,down_flat hh,hs]
  exact ⟨(sob_flat p k _).mono (le_max_left _ _),
    (sob_add (sob_flat p k _) hu).mono (le_max_right _ _)⟩

lemma Compensation.lap (hx : shape p x) (hy : shape p y) (s : ℝ) :
    FoldExit.lap p (flat (center p B.b) + (P.data s).1) (-(P.data s).2) := by
  have he : FoldExit.lap p (flat (center p B.b)) 0 := by
    intro j
    rw [flat_apply]
    split
    · subst j; simp [μ]
    simp
  simpa only [data,adjusted,section_apply,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_neg,zero_add,neg_add] using
    add_lap he (add_lap (smul_lap hx.2.2 s) (smul_lap hy.2.2 (P.amp s)))

end FoldExit.Profiles
