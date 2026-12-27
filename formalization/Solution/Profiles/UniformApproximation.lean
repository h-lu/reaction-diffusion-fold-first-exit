module

public import Solution.Profiles.NormalizedLimit

public section

/-! # Uniform control of the density and its derivative in the angular parameter -/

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


lemma value_estimate (hl : 0 < p.L) (u v : X) (t : ℝ) :
    |value p u t - value p v t| ≤ embedding p * ‖u-v‖ := by
  rw [← value_subtract hl]; exact value_abs_le hl _ _

lemma graph_close {us : ι → X} (hl : 0 < p.L) (hj : 0 < j)
    (hu : Tendsto us l (𝓝 (cosine p j))) (hv : Tendsto vs l (𝓝 (-μ p j • cosine p j)))
    (hd : ∀ᶠ i in l, lap p (us i) (vs i)) :
    ∀ᶠ i in l, close (fun t => value p (us i) (arc p j t)) := by
  have h₁ := (hu.sub (tendsto_const_nhds (x:=cosine p j))).norm.const_mul (embedding p)
  have h₂ := ((((hv.sub (tendsto_const_nhds (x:=-μ p j • cosine p j))).norm.const_mul (embedding p)).mul_const p.L).div_const (wave p j))
  simp only [sub_self,norm_zero,mul_zero,zero_mul,zero_div] at h₁ h₂
  have hp : (0:ℝ) < 1/128 := by norm_num
  filter_upwards [h₁.eventually_le_const hp,h₂.eventually_le_const hp,hd] with i h₃ h₄ hi t ht
  refine ⟨?_,_,along hl hi j t,?_⟩
  · rw [← cosine_value hl hj]
    exact (value_estimate hl _ _ _).trans h₃
  rw [← sub_neg_eq_add,← cosine_speed hl hj,← sub_div,abs_div,abs_of_pos (wave_pos hl hj)]
  exact (div_le_div_of_nonneg_right
    (flux_estimate hl hi (cosine_lap _ _) (quarter_mem hl hj (Ioc_subset_Icc_self ht)))
    (wave_pos hl hj).le).trans h₄

variable {R : SlowValue p B} (P : Compensation R (primary p j) (secondary p j))


lemma Compensation.approx (ha : admissible p) (J : Upper.Context h) (hw : B.δ < W.radius)
    (hj : 0 < j) (he : amplitude ip B m R j ≠ 0) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), close (fun t =>
      value p (((amplitude ip B m R j)⁻¹*s⁻¹) • gradient p B m (down p (P.entry s))) (arc p j t)) := by
  obtain ⟨hu,hv,hd⟩ := P.normalized ha J hw hj he
  exact graph_close ip.rp.fc.fb.hL hj hu hv hd

end FoldExit.Profiles
