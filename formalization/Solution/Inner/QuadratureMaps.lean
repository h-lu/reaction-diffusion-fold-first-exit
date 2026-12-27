module

public import Solution.Inner.BoundedIntegral

@[expose] public section

/-! # Differentiation of the two regularized quadratures -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}
variable {a b s Y : ℝ} {V : X} {A : OperatorWindow ip} {H : SpatialWindow ip}
open FoldExit.AiryPole FoldExit.AiryAsymp
variable {R σ L U P : ℝ} {ψ : X}
variable {T : ℝ}
variable {N : ℝ} {q : ScalarData} {g : Chart}
open MeasureTheory FoldExit.Outgoing
variable {k c l : ℝ} {f : ℝ → ℝ} {G₀ : ℝ → X}

def timeDensity (f : ℝ → ℝ) (k c b : ℝ) :=
  1/f b-1/(k*b^2)+c/(k^2*b)

def slowDensity (f : ℝ → ℝ) (G₀ : ℝ → X) (k : ℝ) (ψ : X) (b : ℝ) :=
  (f b)⁻¹ • G₀ b - (k*b)⁻¹ • ψ

def timeMap (f : ℝ → ℝ) (k c b : ℝ) :=
  -1/(k*b)-c/k^2*Real.log b + accumulated (timeDensity f k c) b

def slowMap (f : ℝ → ℝ) (G₀ : ℝ → X) (k : ℝ) (ψ : X) (b : ℝ) :=
  (Real.log b/k) • ψ + accumulated (slowDensity f G₀ k ψ) b

lemma timeMap_deriv (h : BoundedDensity (timeDensity f k c) d C)
    (hk : 0 < k) (hb : b ∈ Ioc (0:ℝ) d) :
    HasDerivAt (timeMap f k c) (f b)⁻¹ b := by
  have hp := hb.1
  have h₁ := (hasDerivAt_const b (-1:ℝ)).div ((hasDerivAt_id' b).const_mul k)
    (mul_pos hk hp).ne'
  have h₂ := (Real.hasDerivAt_log hp.ne').const_mul (c/k^2)
  refine ((h₁.sub h₂).add (h.deriv hb)).congr_deriv ?_
  unfold timeDensity
  rw [one_div (f b)]
  field_simp
  ring

lemma slowMap_deriv (h : BoundedDensity (slowDensity f G₀ k ψ) d C)
    (hb : b ∈ Ioc (0:ℝ) d) :
    HasDerivAt (slowMap f G₀ k ψ) ((f b)⁻¹ • G₀ b) b := by
  have h₁ := ((Real.hasDerivAt_log hb.1.ne').div_const k).smul_const ψ
  refine (h₁.add (h.deriv hb)).congr_deriv ?_
  unfold slowDensity
  rw [show b⁻¹/k=(k*b)⁻¹ by rw [div_eq_mul_inv,mul_inv,mul_comm]]
  abel

end FoldExit.Inner
