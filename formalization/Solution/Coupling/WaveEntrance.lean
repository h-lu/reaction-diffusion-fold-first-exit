module

public import Solution.Coupling.ComparedTrace

@[expose] public section

/-! # The omitted initial directions on the scale of their first effective source -/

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

def depth (p : Model) (d : ℕ) := (p.h+4+2*d)+1

lemma high_input (hl : 0 < p.L) (hh : 1 ≤ p.h) (hn : 0 < n) (ha : 0 < α) :
    ‖lower p (depth p d) (down p (wave p p.h n j α))‖ ≤
      Separation.mass p p.h n α / μ p n^d * (2/(α*q p n)) := by
  have hp := q_pos p n
  have hμ := mu_pos hl hn
  refine (wave_negative hh ha.le (p.h+4+2*d)).trans ?_
  rw [pow_add _ (p.h+4) (2*d),pow_mul,Real.sqrt_mul (by positivity),
    ← pow_mul,mul_comm 2 d,pow_mul,Real.sqrt_sq (by positivity),← div_div]
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right (entrance_ratio (H:=p.h) hl hn ha) (pow_pos hp d).le).trans
    (div_le_div_of_nonneg_left (by have := mass_pos hl hn ha p.h; positivity) (pow_pos hμ _)
      (pow_le_pow_left₀ hμ.le (le_add_of_nonneg_left zero_le_one) _))

lemma high_small (hl : 0 < p.L) (hh : 1 ≤ p.h) (hn : 0 < n) (ha : 0 < α)
    (hm : 1 ≤ μ p n) :
    ‖lower p (depth p d) (down p (wave p p.h n j α))‖ ≤
      Separation.mass p p.h n α * (2/(α*q p n)) :=
  (high_input hl hh hn ha).trans
    (mul_le_mul_of_nonneg_right (div_le_self (mass_pos hl hn ha p.h).le (one_le_pow₀ hm))
      (by have := q_pos p n; positivity))

lemma scaled_input (H : Perturbation h x y ε T fast p.h n j α) (d : ℕ)
    (ha : 0 < α) (hσ : σ = unitChange p fast d p.h n α ε) :
    ε * ‖lower p (depth p d) (σ⁻¹ • initialU p x y)‖ + entrance p (depth p d) x y σ ≤
      2/(α*q p n) := by
  have hl := ip.rp.fc.fb.hL
  have hn : 0 < n := by have := H.large.two; omega
  have H₀ := H.large.full
  have he := H.param.1
  have hσ' : 0 < σ := hσ.symm ▸ change_pos hl hn ha he
  rw [entrance,H.input,(pair_initial h.hh).1,(pair_initial h.hh).2,map_smul,map_smul,
    norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hσ')]
  cases fast
  · simp only [Bool.false_eq_true,ite_false,map_zero,norm_zero,mul_zero,zero_add]
    exact (inv_mul_le_iff₀ hσ').mpr (hσ.symm ▸ high_input hl h.hh hn ha)
  simp only [ite_true,map_zero,norm_zero,mul_zero,add_zero]
  rw [mul_left_comm,inv_mul_le_iff₀ hσ',hσ,unitChange,ite_eq_left rfl,mul_assoc]
  exact mul_le_mul_of_nonneg_left (high_small hl h.hh hn ha H₀) he.le

end FoldExit.Coupling
