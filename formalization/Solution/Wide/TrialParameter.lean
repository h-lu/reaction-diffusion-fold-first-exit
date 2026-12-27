module

public import Solution.Wide.DelayContinuity

@[expose] public section

/-! # Overlap between the expansion and the small-displacement limit -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Wide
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
open FoldExit.Span FoldExit.Shift FoldExit.Match FoldExit.Sensitivity FoldExit.Relaxation
variable {W : Sensitivity.Domain ip B m} {H : ℕ} {N φ ψ : ℕ → ℕ} {ys : ℕ → Input} {e g ξ μ₀ : ℕ → ℝ}
variable {lam : Option ℝ} {hl : 0 < p.L} {F₀ : ℕ → Input → Exit} {τ E' : ℝ} {A₀ : Airy} {a₀ b₀ : Exit}

def trial (C s : ℝ) := (Real.sqrt (C*s))^3

lemma trial_pos (hC : 0 < C) (hs : 0 < s) : 0 < trial C s :=
  pow_pos (Real.sqrt_pos.mpr (mul_pos hC hs)) _

lemma trial_delay (hC : 0 < C) (hs : 0 < s) :
    η (trial C s)^2 = C*s := by
  have ht : η (trial C s) = Real.sqrt (C*s) :=
    (pow_left_inj₀ (eta_positive (trial_pos hC hs)).le (Real.sqrt_nonneg _)
      (by decide : 3 ≠ 0)).mp (eta_cube (trial_pos hC hs))
  rw [ht,Real.sq_sqrt (mul_pos hC hs).le]

lemma trial_convergence (hC : 0 < C) (hg : Tendsto g atTop (𝓝[>] 0)) :
    Tendsto (trial C ∘ g) atTop (𝓝[>] 0) ∧ ∀ᶠ i in atTop, trial C (g i) ≤ g i := by
  have ht := ((tendsto_nhdsWithin_iff.mp hg).1.const_mul C).sqrt
  rw [mul_zero,Real.sqrt_zero] at ht
  have hp : ∀ᶠ i in atTop, 0 < g i := hg.eventually self_mem_nhdsWithin
  have hu := ht.const_mul C
  rw [mul_zero] at hu
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨?_,hp.mono (fun i hi => trial_pos hC hi)⟩,?_⟩
  · simpa only [trial,Function.comp_def,zero_pow (by decide : 3 ≠ 0)] using ht.pow 3
  filter_upwards [hp,hu.eventually_le_const one_pos] with i hi h
  rw [trial,pow_succ,Real.sq_sqrt (mul_pos hC hi).le,mul_right_comm]
  exact mul_le_of_le_one_left hi.le h

lemma Data.pick (P : Data p B m x ys A₀) (hg : Tendsto g atTop (𝓝[>] 0)) (j : ℕ) :
    ∃ i ≥ j, ∃ ε ∈ Ioc 0 (g i), g i/η ε^2 = 1/((j:ℝ)+1) ∧
      ‖quotient m x ys (fun _ => ε) g i-based p B m x ys g i‖ ≤ 1/((j:ℝ)+1) := by
  have hC : 0 < (j:ℝ)+1 := by positivity
  have hp : ∀ᶠ i in atTop, 0 < g i := hg.eventually self_mem_nhdsWithin
  obtain ⟨ht,hb⟩ := trial_convergence hC hg
  have hu := (P.wide ht hp (hp.mono fun _ hi => (trial_delay hC hi).le)).norm
  rw [norm_zero] at hu
  obtain ⟨i,hi,hg',hb',hu'⟩ := ((eventually_ge_atTop j).and (hp.and
    (hb.and (hu.eventually_le_const (one_div_pos.mpr hC))))).exists
  refine ⟨i,hi,_,⟨trial_pos hC hg',hb'⟩,?_,hu'⟩
  rw [trial_delay hC hg']
  field_simp

end FoldExit.Wide
