module

public import Solution.RegularArc.BandDamping

public section

/-! # Mean convergence to the differential of the lower root -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.RegularArc
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.Tails FoldExit.LocalFlow FoldExit.Dual FoldExit.Recovery
open FoldExit.Transport MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input}
  {i j k n : ℕ} {a t s c C K E b θ ε L A M T D γ σ δ Y R : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {r q : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
variable {H : OperatorWindow ip}
open FoldExit.Span
variable {B₀ : Bounds h a}
variable {α β : ℝ → ℝ}
variable {F₀ W₀ D₀ Z : ℝ} {z₀ : Contact}
variable {d : FactorsX B₀}
open FoldExit.Crossing FoldExit.AiryPole FoldExit.AiryAsymp
variable {τ ρ : ℝ} {e g ξ χ : ℕ → ℝ} {qs : ℕ → Run}
variable {ι : Type} {l : Filter ι} {S : ℝ} {hs : τ < S}
variable {N : ι → ℕ} {uT : ι → ℝ}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m} {y₀ : ℝ × X}
open FoldExit.Phase
variable {hS : S ∈ Ioo τ (contact p 0 m x).T}

theorem regular_mean (P : Travel d x τ ρ A M K e g ξ qs)
    (hS : S ∈ Ioo τ (contact p 0 m x).T) :
    Tendsto (fun i => mismatch ip m x e g ξ qs S i (S/e i)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := regular_fields P hS
  obtain ⟨hv,hh⟩ := reg_point P hS
  let D := lowD ip (sample p m x S)
  have h₀ := P.pre (Ioo_subset_Ico_self hS)
  refine band_damping (Y:=mismatch ip m x e g ξ qs S) (C:=C+‖D‖*C)
    P.fine hS.1 (low_negative hv hh) ?_ ?_
  · filter_upwards [hb,h₀,P.path] with i hi ht he
    have hc : ContinuousOn (regA m x e g ξ qs i) (Icc (τ/e i) (S/e i)) :=
      (scalar_cont he.slab _).mono (Icc_subset_Icc_right (ht.2.trans he.cut.2))
    refine ⟨hc.sub continuousOn_const,?_⟩
    intro t h₁
    have hd := (D.le_opNorm (regV m x e g ξ qs S i)).trans
      (mul_le_mul_of_nonneg_left (hi _ (right_mem_Icc.mpr ht.1)).2.2 (norm_nonneg D))
    rw [Real.norm_eq_abs] at hd
    exact (abs_sub _ _).trans (add_le_add (hi _ h₁).1 hd)
  intro γ hγ
  have hN := band_index hS.1 e (fun i => S/e i)
  have hz := (frozen_rate P hS).abs
  rw [abs_zero] at hz
  filter_upwards [hN.eventually P.path,hN.eventually h₀,hN.eventually P.fine.pos,
    band_range hS.1 e (fun i => S/e i),hz.eventually (gt_mem_nhds hγ)]
    with u hi ht he hu hb
  have hd := (scaled_mean hi he ⟨hu.1,(hu.2.trans ht.2).trans hi.cut.2⟩).1
  exact ⟨_,hd.sub_const _,hb.le⟩

lemma at_regular (P : Travel d x τ ρ A M K e g ξ qs)
    (hS : S ∈ Ioo τ (contact p 0 m x).T) :
    ∀ᶠ i in atTop, S/e i ∈ Icc (τ/e i) (last ip m x e ρ i) :=
  ((P.pre (Ioo_subset_Ico_self hS)).and P.path).mono fun _ hi =>
    ⟨hi.1.1,hi.1.2.trans hi.2.cut.2⟩

lemma regular_normal (P : Travel d x τ ρ A M K e g ξ qs)
    (hS : S ∈ Ioo τ (contact p 0 m x).T) :
    Tendsto (fun i => (g i)⁻¹ • residualX ip (reference m x e i) (qs i) (ξ i) (S/e i))
      atTop (𝓝 0) :=
  (error_limit (N:=id) P hS.1 tendsto_id (fixed_time P.fine S) (at_regular P hS)).2

end FoldExit.RegularArc
