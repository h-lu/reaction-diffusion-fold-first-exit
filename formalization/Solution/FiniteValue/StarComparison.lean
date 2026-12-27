module

public import Solution.FiniteValue.RegularizedValue

public section

/-! # Comparison of the prescribed finite parts in the exit expansion -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.FiniteValue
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
variable {d₀ : RangeData h}

lemma logged_residue (F : Upper.Context h) (d₀ : RangeData h) :
    ∃ C > (0:ℝ), ∀ z : Test d₀,
      ‖Real.log (z.precision^2) • residue z.toTrial z.n -
        Real.log (z.precision^2) • residue z.toTrial 0‖ ≤ C*z.rate := by
  obtain ⟨K,hK,hb⟩ := (residue_comparison F).1
  refine ⟨K*loss p,mul_pos hK (loss_pos p),?_⟩
  intro z
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,mul_assoc]
  have ht : |Real.log (z.precision^2)| ≤ logWeight (z.precision^2) :=
    le_add_of_nonneg_left zero_le_one
  refine (mul_le_mul ht (hb z.toTrial).2.2 (norm_nonneg _) (logWeight_pos _).le).trans ?_
  rw [mul_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (fine_log _ _) hK.le

lemma cutoff_comparison (F : Upper.Context h) (d₀ : RangeData h) (Q : Selection h f) :
    ∃ C > (0:ℝ), ∀ z : Test d₀, ‖approx Q z.toTrial z.n (z.precision^2) -
      approx Q z.toTrial 0 (z.precision^2)‖ ≤ C*z.rate := by
  obtain ⟨A,hA,hb⟩ := path_at_cutoff d₀ Q
  obtain ⟨L,hL,hr⟩ := logged_residue F d₀
  refine ⟨A+L,add_pos hA hL,?_⟩
  intro z
  rw [approx,approx,sub_sub_sub_comm,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hb z) (hr z))

theorem star_pair (F : Upper.Context h) (d₀ : RangeData h) (Q : Selection h f) :
    paired Test.rate (fun z : Test d₀ => star Q z.toTrial z.n) (fun z => star Q z.toTrial 0) := by
  obtain ⟨A,hA,hb⟩ := cutoff_comparison F d₀ Q
  have hp := constant_pos F
  have hl := loss_pos p
  let C := starFactor F.box.layer F.op F.box.M
  refine pair_of (add_pos_of_nonneg_of_pos (abs_nonneg C) one_pos) ?_
    (by positivity : 0 < constant F*loss p + (A+constant F*loss p)) ?_
  · intro z
    have he (k : ℕ) : ‖star Q z.toTrial k‖ ≤ |C|+1 :=
      ((Q.spec k _ z.member).1.star_size F.box.layer F.op h.hh z.member F.box.path).trans
        ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    exact ⟨he z.n,he 0⟩
  intro z
  have h₁ := endpoint_approximation F Q z (Or.inl rfl)
  have h₂ := endpoint_approximation F Q z (Or.inr rfl)
  rw [norm_sub_rev] at h₁
  rw [add_mul,add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hb z) h₂)))

end FoldExit.FiniteValue
