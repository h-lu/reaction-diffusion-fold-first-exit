module

public import Solution.Principal.BothComponents

@[expose] public section

/-! # Composition rules for time errors with vanishing relative integral -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Principal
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

variable {X₁ X₂ : ℕ → ℝ → ℝ}

def Negligible (τ : ℝ) (e h₁ : ℕ → ℝ) (X₁ : ℕ → ℝ → ℝ) :=
  ∃ Y : ℕ → ℝ → ℝ, (∀ᶠ i in atTop, Majorant (τ/e i) (Y i) ∧
    ∀ t ∈ Icc 0 (τ/e i), X₁ i t ≤ Y i t) ∧
    Tendsto (fun i => (h₁ i)⁻¹ * mass (e i) (τ/e i) (Y i)) atTop (𝓝 0)

lemma Negligible.mono (H : Negligible τ e h₁ X₁)
    (hf : ∀ᶠ i in atTop, ∀ t ∈ Icc 0 (τ/e i), X₂ i t ≤ X₁ i t) :
    Negligible τ e h₁ X₂ := by
  obtain ⟨Y,hy,ht⟩ := H
  exact ⟨Y,(hy.and hf).mono fun i hi =>
    ⟨hi.1.1,fun t ht => (hi.2 t ht).trans (hi.1.2 t ht)⟩,ht⟩

lemma Negligible.add (h₁' : Negligible τ e h₁ X₁) (h₂ : Negligible τ e h₁ X₂)
    (ht : ∀ᶠ i in atTop, 0 ≤ τ/e i) :
    Negligible τ e h₁ (fun i t => X₁ i t + X₂ i t) := by
  obtain ⟨Y,hy,ht₁⟩ := h₁'
  obtain ⟨Z,hz,ht₂⟩ := h₂
  have hlim := ht₁.add ht₂
  rw [add_zero] at hlim
  refine ⟨fun i t => Y i t + Z i t,?_,hlim.congr' ?_⟩
  · filter_upwards [hy,hz] with i hi hi'
    exact ⟨hi.1.plus hi'.1,fun t ht => add_le_add (hi.2 t ht) (hi'.2 t ht)⟩
  filter_upwards [hy,hz,ht] with i hi hi' ht'
  rw [mass_add _ ht' hi.1 hi'.1,mul_add]

lemma Negligible.scale (H : Negligible τ e h₁ X₁) (hC : 0 ≤ C) :
    Negligible τ e h₁ (fun i t => C*X₁ i t) := by
  obtain ⟨Y,hy,ht⟩ := H
  have hc := ht.const_mul C
  rw [mul_zero] at hc
  refine ⟨fun i t => C*Y i t,?_,hc.congr' ?_⟩
  · exact hy.mono fun _ hi => ⟨hi.1.left hC,fun t ht =>
      mul_le_mul_of_nonneg_left (hi.2 t ht) hC⟩
  exact Eventually.of_forall fun _ => by dsimp only; rw [mass_left,mul_left_comm]

lemma negligible_estimate (H : Negligible τ e h₁ X₁)
    (he : ∀ᶠ i in atTop, 0 < e i ∧ 0 < h₁ i) (hτ : 0 < τ)
    (hf : ∀ᶠ i in atTop, Majorant (τ/e i) (X₂ i) ∧
      ∀ t ∈ Icc 0 (τ/e i), X₂ i t ≤ (h₁ i)⁻¹ * X₁ i t) :
    Tendsto (fun i => mass (e i) (τ/e i) (X₂ i)) atTop (𝓝 0) := by
  obtain ⟨Y,hy,ht⟩ := H
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [hf,he] with i hi hi'
    exact mass_nn hi'.1.le (div_pos hτ hi'.1).le hi.1
  filter_upwards [hf,he,hy] with i hi hi' hY
  rw [← mass_left]
  have hh := (inv_pos.mpr hi'.2).le
  exact mass_mono hi'.1.le (div_pos hτ hi'.1).le hi.1 (hY.1.left hh)
    fun t ht => (hi.2 t ht).trans (mul_le_mul_of_nonneg_left (hY.2 t ht) hh)

end FoldExit.Principal
