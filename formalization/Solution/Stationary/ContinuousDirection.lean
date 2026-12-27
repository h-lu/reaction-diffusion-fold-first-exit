module

public import Solution.Stationary.ResponseIntegrand

public section

/-! # Continuity of the complete two-source direction at stationary inputs -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Stationary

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


theorem fixed.integral_limit (hf : fixed p m x) (J : Upper.Context h)
    (hx : x ∈ ball p B) (ht : tiny p B.b b x) (ha : FoldExit.allowed lam)
    (hy : Tendsto ys atTop (𝓝 x)) (hb : ∀ᶠ i in atTop, ys i ∈ ball p B ∧ tiny p B.b b (ys i))
    (Z Y : X →L[ℝ] X) (hφ : regularOn φ h.R) (hψ : regularOn ψ h.R) :
    Tendsto (fun i => ∫ s in Ioi (0:ℝ), integrand ip.rp.fc.fb.hL m lam Z Y φ ψ (ys i) s) atTop
      (𝓝 (∫ s in Ioi (0:ℝ), integrand ip.rp.fc.fb.hL m lam Z Y φ ψ x s)) := by
  obtain ⟨C,hC⟩ := integrand_bound h ha Z Y hφ hψ
  refine tendsto_integral_filter_of_dominated_convergence (fun s => Real.exp (-2*s)*C)
    ?_ ?_ ((integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0) 0).mul_const _) ?_
  · exact hb.mono fun _ hi =>
      (integrand_cont h hi.1 hi.2 ha Z Y hφ hψ).aestronglyMeasurable measurableSet_Ioi
  · exact hb.mono fun _ hi =>
      (ae_restrict_mem measurableSet_Ioi).mono fun _ hs => hC hi.1 hi.2 hs
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have H := hf.tracks J hx ha hs hy (hb.mono fun _ hi => hi.1)
  exact H.converges h hx ht ha hs hy tendsto_const_nhds hb Z Y hφ hψ

theorem fixed.continuous (hf : fixed p m x) (J : Upper.Context h)
    (hr : a ≤ min B.r b) (hd : δ ≤ min B.δ b) (hx : x ∈ ball p ⟨B.b,B.ρ,a,δ⟩)
    (ha : FoldExit.allowed lam) (fast : Bool) (d j : ℕ) :
    ContinuousWithinAt (effective ip.rp.fc.fb.hL m fast d lam j) (ball p ⟨B.b,B.ρ,a,δ⟩) x := by
  apply tendsto_iff_seq_tendsto.mpr
  intro ys hy
  obtain ⟨hy',hb⟩ := tendsto_nhdsWithin_iff.mp hy
  obtain ⟨hm,ht⟩ := Upper.subdata hr hd hx
  exact hf.integral_limit J hm ht (ratio_allowed ha fast d) hy'
    (hb.mono fun _ hi => Upper.subdata hr hd hi) (shape ip.rp.fc.fb.hL j)
    (Sampling.mix ip.rp.fc.fb.hL j) (weight_regular h.W.region h.W.region.fast fast d)
    (weight_regular h.W.region h.W.region.slow fast d)

end FoldExit.Stationary
