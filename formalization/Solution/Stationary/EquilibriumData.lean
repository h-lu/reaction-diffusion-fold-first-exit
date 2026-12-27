module

public import Solution.PositiveIndex.WitnessCriterion

@[expose] public section

/-! # Uniform control around stationary initial pairs -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Stationary
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.LocalFlow FoldExit.Tails FoldExit.Dual FoldExit.Leakage
open FoldExit.Span FoldExit.Shift FoldExit.Sensitivity FoldExit.Injection
open FoldExit.Deep FoldExit.Kick FoldExit.Kernel FoldExit.Convolution MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {W : Sensitivity.Domain ip B m} {r : Run}
  {u v w z u₀ v₀ : X} {U V f g : ℝ → X} {R S : ℝ → ℝ}
  {e l h₁ : ℕ → ℝ} {ys : ℕ → Input} {N : ℕ → ℕ} {fast : Bool}
  {F G : ℕ → ℝ → X} {a₁ b₁ : ℝ → ℝ → X →L[ℝ] X}
  {P₁ P₂ : ℕ → ℝ → X →L[ℝ] X}
variable {D : Trial p ε T w}
  {tr : ∀ i, Trial p (e i) (τ/e i) w}
variable {err : ℕ → ℝ → ℝ}
open FoldExit.Probe
open FoldExit.Separation hiding mass
variable {R₁ : Linearized W (down p x.2)}
variable {hl : 0 < p.L}
open FoldExit.Coupling FoldExit.FirstVariation FoldExit.SmoothInput
variable {φ : Reaction} {lam : Option ℝ} {r₀ : ℝ} {ts : ℕ → ℝ}
variable {φ₀ : ℕ → ℕ}
open FoldExit.Background
variable {ψ : Reaction} {Z : X →L[ℝ] X}
open FoldExit.Principal
open FoldExit.Detection FoldExit.Curvature
variable {a₀ b₀ : ℝ} {s₁ : ℕ → ℝ} {w₁ : ℕ → X} {D₁ : Box} {ι : Type} {l₀ : Filter ι}

def fixed (p : Model) (m : Family) (x : Input) :=
  down p x.1 = rest p m x

lemma translated_close (J : Upper.Context h) (hx : x ∈ ball p B)
    (ha : FoldExit.allowed lam) (hs : 0 ≤ s) (t : ℝ) :
    ‖translated p m x lam s t - rest p m x‖ ≤ ‖down p x.1 - rest p m x‖ := by
  have hh (r : ℝ) (hr : 0 ≤ r) :
      ‖Background.path p m x r - rest p m x‖ ≤ ‖down p x.1 - rest p m x‖ := by
    have he := Memory.frozen_distance J.box.layer hx (data h hx).solution hr
    simp only [proj_zero] at he
    exact he.trans (mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Real.sqrt_nonneg _)) hr)))
  cases lam with
  | none => exact hh _ (le_max_right _ _)
  | some a =>
    rw [translated]
    split
    · rw [sub_self,norm_zero]; exact norm_nonneg _
    exact hh _ (add_nonneg (div_nonneg hs ha) (le_max_right _ _))

lemma fixed.translate (hx : fixed p m x) (J : Upper.Context h) (hb : x ∈ ball p B)
    (ha : FoldExit.allowed lam) (hs : 0 ≤ s) (t : ℝ) :
    translated p m x lam s t = rest p m x := by
  have hh := translated_close J hb ha hs t
  rw [show down p x.1 = rest p m x from hx,sub_self,norm_zero] at hh
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

lemma fixed.limit (hx : fixed p m x) (J : Upper.Context h) (hb : x ∈ ball p B)
    (ha : FoldExit.allowed lam) (hs : 0 ≤ s)
    (hy : Tendsto ys atTop (𝓝 x)) (hm : ∀ᶠ i in atTop, ys i ∈ ball p B) (ts : ℕ → ℝ) :
    Tendsto (fun i => translated p m (ys i) lam s (ts i)) atTop (𝓝 (rest p m x)) := by
  have hu := Sampling.down_limit h.hh hy.fst_nhds
  have hv := Sampling.down_limit h.hh hy.snd_nhds
  have hw : Tendsto (fun i => rest p m (ys i)) atTop (𝓝 (rest p m x)) :=
    (data h hb).regular.tendsto.comp hv
  have hn := (hu.sub hw).norm
  rw [show down p x.1 = rest p m x from hx,sub_self,norm_zero] at hn
  have hd : Tendsto (fun i => translated p m (ys i) lam s (ts i)-rest p m (ys i))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hm.mono fun i hi => translated_close J hi ha hs _) hn
  simpa only [sub_add_cancel,zero_add] using hd.add hw

end FoldExit.Stationary
