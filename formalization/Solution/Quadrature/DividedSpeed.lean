module

public import Solution.Quadrature.OpenSegment

@[expose] public section

/-! # Cubic remainder and speed divided by the leading powers of displacement -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Quadrature
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}
open FoldExit.Remaining
variable {err : Moment h a → ℝ}
variable {Y Y' : Moment h a → ℕ → X} {g₁ g₂ : Moment h a → ℕ → ℝ}
variable {i : Trial h}
open FoldExit.Resolvent
variable {Q : Selection h f} {F₀ : Upper.Context h}
open FoldExit.FiniteValue
variable {d₀ : RangeData h}
variable {z : Contact} {ι : Type} {D' : Type} [NormedAddCommGroup D']
  {U₁ U₂ : Test d₀ → X}
variable {s₀ : ι → ℝ} {V₁ V₂ Y₁ Y₂ : ι → X} {c₁ c₂ : ι → ℝ} {rank : ι → ℕ}
open FoldExit.ExitData FoldExit.AiryPole
open FoldExit.PoleData
variable {D₁ D₂ : ℝ → ℝ}
variable {J : Bounds d₀}

abbrev quotient (u : Step d₀) (k : ℕ) := rem u.z k u.x/u.x^3
abbrev leading (u : Step d₀) (k : ℕ) := speedAt u.z k u.x/u.x^2

lemma quotient_size (J : Bounds d₀) (u : Step d₀) (hk : u.z.active k) :
    ‖quotient u k‖ ≤ 2*J.N := by
  rw [quotient,Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos u.pos _),div_le_iff₀ (pow_pos u.pos _)]
  exact (J.density u.z k).velocity _ (u.region hk)

lemma quotient_pair (J : Bounds d₀) :
    paired Step.error (fun u : Step d₀ => quotient u u.rank) (fun u => quotient u 0) := by
  obtain ⟨K,hK,hb⟩ := remainder_bound J
  have := one_pos.trans_le J.one
  refine pair_of (by positivity : 0 < 2*J.N) (fun u => ⟨quotient_size J u (Or.inl rfl),
    quotient_size J u (Or.inr rfl)⟩) hK ?_
  intro u
  rw [quotient,quotient,← sub_div,norm_div,Real.norm_of_nonneg (pow_pos u.pos _).le,
    div_le_iff₀ (pow_pos u.pos _)]
  exact hb u.z _ u.inside

lemma leading_eq (u : Step d₀) (k : ℕ) :
    leading u k = curvature u.z k + quotient u k*u.x := by
  have := u.pos
  unfold leading quotient rem
  field_simp
  ring

lemma leading_lower (J : Bounds d₀) (u : Step d₀) (hk : u.z.active k) :
    1/8 ≤ leading u k := by
  rw [leading,le_div_iff₀ (sq_pos_of_pos u.pos),one_div,mul_comm,← div_eq_mul_inv]
  exact (J.density u.z k).lower _ (u.region hk)

lemma leading_pair (J : Bounds d₀) :
    positivePair Step.error (fun u : Step d₀ => leading u u.rank)
      (fun u => leading u 0) :=
  ⟨((step_curvature J).bounds.add ((quotient_pair J).mul (step_length J))).congr
    (fun u => (leading_eq u u.rank).symm) (fun u => (leading_eq u 0).symm),
    1/8,by norm_num,fun u => ⟨leading_lower J u (Or.inl rfl),leading_lower J u (Or.inr rfl)⟩⟩

end FoldExit.Quadrature
