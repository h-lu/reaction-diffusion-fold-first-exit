module

public import Solution.Match.MatchedOutput

public section

/-! # Uniform control after subtraction of the delay coefficient -/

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

lemma delay_bound {z : Terms} (ha : Scale ε a) (hC : 0 ≤ C) (hz : z.bound ≤ C)
    (hr : size (a₀-z.approx ε) ≤ C*ε^(17/16:ℝ)) :
    ‖(η ε^2)⁻¹ • (a₀-z.E0)-z.E2‖ ≤ 34*C*a^31 := by
  have hp := ha.pos
  have he := ha.eps
  have h₁ : ε ∈ Ioc (0:ℝ) 1 := ⟨he,ha.parameter.le.trans (pow_le_one₀ hp.le ha.unit)⟩
  have h₂ := hr.trans (mul_le_mul_of_nonneg_left (weight_order h₁).1 hC)
  have h₃ : ε*ell ε ≤ 32*a^95 := by
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ha.log) he.le).trans_eq ?_
    rw [ha.parameter]
    field_simp
  unfold Terms.bound at hz
  have h₄ : size z.Elog ≤ C ∧ size z.E3 ≤ C := by
    have := Estimate.nonneg z.E0
    have := Estimate.nonneg z.E2
    have := Estimate.nonneg z.Elog
    have := Estimate.nonneg z.E3
    constructor <;> linarith
  have hz' : a₀-z.E0-η ε^2 • z.E2 =
      a₀-z.approx ε+((ε*ell ε) • z.Elog+ε • z.E3) := by
    unfold Terms.approx
    abel
  have h₅ : ε ≤ a^95 := ha.parameter.le.trans (ha.order (by decide))
  have h₆ := sq_pos_of_pos (eta_positive he)
  rw [← inv_smul_smul₀ h₆.ne' z.E2,← smul_sub,hz',norm_smul,Real.norm_of_nonneg
    (inv_nonneg.mpr h₆.le),inv_mul_le_iff₀ h₆]
  refine (Estimate.norm_le _).trans ((triangle _ _).trans ((add_le_add
    (h₂.trans (mul_le_mul_of_nonneg_left h₅ hC)) ((triangle _ _).trans
      (add_le_add ((smul_le (log_nonneg h₁) h₃ _).trans
        (mul_le_mul_of_nonneg_left h₄.1 (by positivity)))
        ((smul_le he.le h₅ _).trans (mul_le_mul_of_nonneg_left h₄.2 (by positivity)))))).trans_eq ?_))
  rw [ha.eta]
  ring

end FoldExit.Wide
