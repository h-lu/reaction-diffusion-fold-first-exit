module

public import Solution.Profiles.Compensator

public section

/-! # The compensation leaves both prescribed coordinates unchanged -/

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


lemma bump_off (hl : 0 < p.L) (hj : 0 < j) (ht : t ∈ Ioc 0 stop) :
    ∀ᶠ a in 𝓝 t, value p (bump p j) (arc p j a) = 0 := by
  have hx : t ∈ Ioo 0 Real.pi := ⟨ht.1,ht.2.trans_lt (by unfold stop; linarith [Real.pi_pos])⟩
  have hp := (cos_range (Ioc_subset_Icc_self ht)).1
  have he := (Real.continuous_cos.tendsto t).eventually
    (lt_mem_nhds (show (-1/2:ℝ) < Real.cos t by linarith))
  filter_upwards [Ioo_mem_nhds hx.1 hx.2,he] with a ha hc
  rw [bump_value hl _ (arc_mem hl hj (Ioo_subset_Icc_self ha)),cosine_value hl hj]
  exact Real.smoothTransition.zero_of_nonpos (by change -1/2 < Real.cos a at hc; linarith)

lemma quiet (hl : 0 < p.L) (hj : 0 < j) (ht : t ∈ Ioc 0 stop) :
    value p (secondary p j).1 (arc p j t) = 0 ∧ value p (secondary p j).2 (arc p j t) = 0 := by
  have he := bump_off hl hj ht
  have hd := (secondary_shape hl j).2.2
  have hv : ∀ᶠ a in 𝓝 t, flux p (secondary p j).1 (arc p j a) / wave p j = 0 := by
    filter_upwards [he.eventually_nhds] with a ha
    exact (along hl hd j a).unique ((hasDerivAt_const a (0:ℝ)).congr_of_eventuallyEq ha)
  have hz := (along_flux hl hd j t).unique
    ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hv)
  have hm : μ p j ≠ 0 := pow_ne_zero 2 (wave_pos hl hj).ne'
  have hn := (div_eq_zero_iff.mp hz).resolve_right hm
  rw [show -(secondary p j).2 = (-1:ℝ) • (secondary p j).2 by simp,value_smul] at hn
  exact ⟨he.self_of_nhds,by simpa using hn⟩

end FoldExit.Profiles
