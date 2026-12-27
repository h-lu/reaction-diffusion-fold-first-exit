module

public import Solution.Expansion.SecondColumns

public section

/-! # The second-order remainder estimate after subtracting a prescribed square -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Expansion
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
variable {z₀ : ℝ × ℝ} {u' v' ξ η : X}

lemma weighted_deriv (hu : HasDerivAt U (V t) t) (hv : HasDerivAt V z t) (w : X) :
    HasDerivAt (fun s => U s + (1-s) • V s + (1-s)^2 • w)
      ((1-t) • (z - (2:ℝ) • w)) t := by
  have hh := (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)
  refine ((hu.add (hh.smul hv)).add ((hh.pow 2).smul_const w)).congr_deriv ?_
  simp only [zero_sub,neg_smul,one_smul]
  norm_num
  module

lemma weighted_error {Z : ℝ → X} (hu : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt U (V t) t)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt V (Z t) t)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ‖lower p 2 (Z t - (2:ℝ) • w)‖ ≤ C) :
    ‖lower p 2 (U 1 - U 0 - V 0 - w)‖ ≤ C := by
  let g : ℝ → X := fun s => lower p 2 (U s + (1-s) • V s + (1-s)^2 • w)
  let g' : ℝ → X := fun t => lower p 2 ((1-t) • (Z t - (2:ℝ) • w))
  have hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt g (g' t) (Icc 0 1) t :=
    fun t ht => ((lower p 2).hasFDerivAt.comp_hasDerivAt t
      (weighted_deriv (hu t ht) (hv t ht) w)).hasDerivWithinAt
  have hc : ∀ t ∈ Icc (0:ℝ) 1, ‖g' t‖ ≤ C := by
    intro t ht
    unfold g'
    rw [map_smul,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1)).trans (hb t ht)
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hc
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have he : U 1 - U 0 - V 0 - w = U 1 - (U 0 + V 0 + w) := by abel
  rw [he,map_sub]
  simpa [g] using h

lemma line_deriv (u v : X) (s : ℝ) : HasDerivAt (Tails.mix u v) (v-u) s := by
  have h := (((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id' s)).smul_const u).add
    ((hasDerivAt_id' s).smul_const v)
  simp only [zero_sub,neg_smul,one_smul,neg_add_eq_sub] at h
  exact h

lemma taylor (hl : 0 < p.L) (hf : regularOn φ δ) (hr : Range p δ A ε u v)
    (hr' : Range p δ A ε u' v')
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ‖lower p 2 (quadratic p φ ε
      (Tails.mix u u' t) (Tails.mix v v' t) (u'-u) (v'-v) - (2:ℝ) • w)‖ ≤ C) :
    ‖lower p 2 (nonlinear hl φ ε u v u' v' - w)‖ ≤ C := by
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      Range p δ A ε (Tails.mix u u' t) (Tails.mix v v' t) := by
    simpa only [Tails.mix_self] using hr.mix hr' ht
  let U := fun t => react p φ ε (Tails.mix u u' t) (Tails.mix v v' t)
  let V := fun t => FirstVariation.rate hl φ ε (Tails.mix u u' t) (Tails.mix v v' t) (u'-u) (v'-v)
  have hh := weighted_error (U:=U) (V:=V)
    (fun t ht => rate_curve hl hf (hs t ht) (line_deriv u u' t) (line_deriv v v' t))
    (fun t ht => rate_derivative hl hf (hs t ht) (line_deriv u u' t) (line_deriv v v' t)) hb
  simpa [U,V,Tails.mix,nonlinear] using hh

end FoldExit.Expansion
