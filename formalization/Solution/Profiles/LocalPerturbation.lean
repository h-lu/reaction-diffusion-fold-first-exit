module

public import Solution.Profiles.AdjointLimit

@[expose] public section

/-! # Two mean-preserving perturbations of a fixed entrance field -/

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


def slice : Plane →L[ℝ] Params := (ContinuousLinearMap.id ℝ Plane).prod 0

variable (F : Boundary.Frame ip B m a c)


def adjust (v : X) (y : Plane) := v + F.raw (slice y)
def low : Plane →L[ℝ] X := F.slow.comp slice

lemma adjust_zero (v : X) : adjust F v 0 = v := by simp [adjust]

lemma adjust_limit (v : X) : Tendsto (adjust F v) (𝓝 0) (𝓝 v) := by
  have ht := ((F.raw.comp slice).continuous.tendsto 0).const_add v
  rw [map_zero,add_zero] at ht
  exact ht

lemma adjust_down (hh : 1 ≤ p.h) (v : X) (y : Plane) :
    down p (adjust F v y) = down p v + low F y := by
  simp only [adjust,low,Frame.raw,Frame.slow,ContinuousLinearMap.comp_apply,combine_apply,
    down_add hh,down_scale hh]

lemma adjust_stays {G : X → Prop} (hg : ∀ᶠ v in nearMean B.b, G v) :
    ∀ᶠ v in nearMean B.b, ∀ᶠ y in 𝓝 (0:Plane), G (adjust F v y) := by
  have hh := (eventually_nhdsWithin_iff.mp hg).eventually_nhds
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with v hv (hm : avg v = B.b)
  filter_upwards [(adjust_limit F v).eventually hv] with y hy
  apply hy
  change avg v + avg (F.raw (slice y)) = B.b
  rw [hm,← avg_flat B.b]
  exact (F.mean (slice y)).trans (avg_flat _).symm

lemma adjust_bound (hh : 1 ≤ p.h) (hA : 0 ≤ A) :
    ∃ M ≥ (0:ℝ), ∀ v, Smoothing.atInput p 4 (constantFast p B v) A →
      ∀ᶠ y in 𝓝 (0:Plane), Smoothing.atInput p 4 (constantFast p B (adjust F v y)) M := by
  obtain ⟨C,hC⟩ := F.first.bound
  obtain ⟨D,hD⟩ := F.next.bound
  have hb := add_nonneg hC.nn hD.nn
  refine ⟨A+(C+D),add_nonneg hA hb,?_⟩
  intro v hv
  have ht : Continuous (fun y : Plane => |y.1|+|y.2|) := by fun_prop
  filter_upwards [(ht.tendsto 0).eventually_le_const (u:=1) (by simp)] with y hy
  have hc := (sob_smul (hC.drop (show 4 ≤ 6 by decide)) y.1).mono (mul_le_of_le_one_left hC.nn
    (by linarith only [hy,abs_nonneg y.2] : |y.1| ≤ 1))
  have hd := (sob_smul (hD.drop (show 4 ≤ 6 by decide)) y.2).mono (mul_le_of_le_one_left hD.nn
    (by linarith only [hy,abs_nonneg y.1] : |y.2| ≤ 1))
  refine ⟨hv.1.mono (le_add_of_nonneg_right hb),?_⟩
  change Sob p 4 (down p (adjust F v y)) _
  rw [adjust_down F hh]
  have he : low F y = y.1 • down p F.first.raw + y.2 • down p F.next.raw := by
    change _ + (0:ℝ) • down p F.last.raw = _
    rw [zero_smul,add_zero]; rfl
  rw [he]
  exact sob_add hv.2 (sob_add hc hd)

end FoldExit.Profiles
