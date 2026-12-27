module

public import Solution.Coupling.WaveEntrance

public section

/-! # Vanishing entrance terms in the forced comparison -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Coupling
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
variable {P : Layer p} {layers : ℕ → Layer p} {D : Trial p ε T w}
  {tr : ∀ i, Trial p (e i) (τ/e i) w}
variable {err : ℕ → ℝ → ℝ}
open FoldExit.Probe
open FoldExit.Separation hiding mass
variable {R₁ : Linearized W (down p x.2)}

lemma fast_margin (H : Perturbation h x y ε T fast p.h n j α) (d : ℕ)
    (ha : 0 < α) (hσ : σ = unitChange p fast d p.h n α ε) (D : Trial p ε T w) :
    ε * ‖lower p (depth p d) (fastInit p D x y σ)‖ ≤ 2/(α*q p n) + ε*‖D.ξ 0‖ := by
  have hi := (le_add_of_nonneg_right (show 0 ≤ entrance p (depth p d) x y σ from
    norm_nonneg _)).trans (scaled_input H d ha hσ)
  have hx := Correction.lower_antitone p (Nat.zero_le (depth p d)) (D.ξ 0)
  rw [lower_zero] at hx
  rw [fastInit,map_sub]
  exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) H.param.1.le).trans
    ((mul_add _ _ _).trans_le (add_le_add hi (mul_le_mul_of_nonneg_left hx H.param.1.le)))

lemma initial_terms (ha : 0 < α) (hn : Tendsto N atTop atTop)
    (hv : ∀ᶠ i in atTop, Perturbation h x (ys i) (e i) (τ/e i) fast p.h (N i) j α)
    (hs : h₁ = unitSeq p fast d α N e)
    (hu : Tendsto (fun i => e i * ‖(tr i).ξ 0‖) atTop (𝓝 0)) :
    Tendsto (fun i => e i * ‖lower p (depth p d) (fastInit p (tr i) x (ys i) (h₁ i))‖)
      atTop (𝓝 0) ∧
    Tendsto (fun i => entrance p (depth p d) x (ys i) (h₁ i)) atTop (𝓝 0) := by
  subst h₁
  have hq : Tendsto (fun i => q p (N i)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
      ((Curvature.frequency_limit ip.rp.fc.fb.hL).comp hn)
  have ht := (tendsto_const_nhds (x:=(2:ℝ))).div_atTop (hq.const_mul_atTop ha)
  have ht' := ht.add hu
  rw [zero_add] at ht'
  refine ⟨squeeze_zero' (hv.mono fun _ hi => mul_nonneg hi.param.1.le (norm_nonneg _))
    (hv.mono fun i hi => fast_margin hi d ha rfl (tr i)) ht',
    squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht⟩
  exact hv.mono fun _ hi => (le_add_of_nonneg_left
    (mul_nonneg hi.param.1.le (norm_nonneg _))).trans (scaled_input hi d ha rfl)

end FoldExit.Coupling
