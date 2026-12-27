module

public import Solution.Quadrature.DensityIntegral

public section

/-! # Combining the common interval and the varying ends at the required rate -/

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
variable {W₀ : Type} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  {f₁ f₂ : ℝ → W₀}

lemma fine_weight (p : Model) (n : ℕ) :
    fine p n * logWeight (fine p n) ≤ FiniteValue.loss p * Correction.scale p n := by
  have hm := logWeight_mono (sq_pos_of_pos (fine_pos p n))
    (pow_le_of_le_one (fine_pos p n).le (fine_one p n) (by decide : (2:ℕ) ≠ 0)) (fine_one p n)
  exact (mul_le_mul_of_nonneg_left hm (fine_pos p n).le).trans (fine_log _ _)

lemma integral_pair (J : Bounds d₀) {V : Test d₀ → ℕ → ℝ → W₀} (hC : 0 < C)
    (hv : ∀ z k, BoundedDensity (V z k) (width z k) C)
    (hh : paired Step.error (fun u : Step d₀ => u.x • V u.z u.rank u.x)
      (fun u => u.x • V u.z 0 u.x)) :
    paired Test.rate (fun z : Test d₀ => accumulated (V z z.n) (width z z.n))
      (fun z => accumulated (V z 0) (width z 0)) := by
  obtain ⟨K,hK,hb⟩ := hh
  obtain ⟨L,hL,hl⟩ := (width_pair J).bounds
  have := loss_pos p
  have hm (z : Test d₀) (k) : ‖accumulated (V z k) (width z k)‖ ≤ C :=
    ((hv z k).size (right_mem_Icc.mpr (J.positive z k).le)).trans
      (mul_le_of_le_one_right hC.le (J.extent z k).2)
  refine pair_of hC (fun z => ⟨hm z z.n,hm z 0⟩)
    (by positivity : 0 < C*L + ((C+C+K*FiniteValue.loss p)+C*L)) ?_
  intro z
  have hw : |width z z.n-width z 0| ≤ L*z.rate := (hl z).2.2
  have hj (k) (hk : z.active k) : ‖accumulated (V z k) (width z k)-accumulated (V z k) (common z)‖ ≤
      C*L*z.rate := by
    rw [mul_assoc]
    refine (endpoint_cost (hv z k) ⟨(J.common_pos z).le,common_le z hk⟩).trans
      (mul_le_mul_of_nonneg_left ?_ hC.le)
    have ⟨h₁,h₂⟩ := abs_le.mp hw
    unfold common
    rcases hk with rfl|rfl <;> rcases le_total (width z z.n) (width z 0) with he|he
    all_goals first | rw [min_eq_left he] | rw [min_eq_right he]
    all_goals linarith only [h₁,h₂]
  have hc := common_le z (Or.inl rfl)
  have hd := common_le z (Or.inr rfl)
  have hi : ‖accumulated (V z z.n) (common z)-accumulated (V z 0) (common z)‖ ≤
      (C+C)*z.precision+K*z.precision*logWeight z.precision := by
    rcases le_total z.precision (common z) with he|he
    · exact integral_error (hv z z.n) (hv z 0) (fine_pos p z.n)
        ⟨he,hc.trans (J.extent _ _).2⟩ hc hd (mul_pos hK (fine_pos p z.n)).le
        (fun x hx => (hb ⟨⟨z,x,Ioc_subset_Icc_self hx⟩,hx.1⟩).2.2)
    have ht := (J.common_pos z).le
    refine (norm_sub_le _ _).trans ((add_le_add ((hv z z.n).size ⟨ht,hc⟩)
      ((hv z 0).size ⟨ht,hd⟩)).trans ?_)
    rw [← add_mul]
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ C+C)).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_pos hK (fine_pos _ _)).le (logWeight_pos _).le))
  have hs : (C+C)*z.precision+K*z.precision*logWeight z.precision ≤ (C+C+K*FiniteValue.loss p)*z.rate := by
    rw [add_mul (C+C),mul_assoc K,mul_assoc K]
    exact add_le_add (mul_le_mul_of_nonneg_left (fine_le _ _) (by positivity))
      (mul_le_mul_of_nonneg_left (fine_weight _ _) hK.le)
  have hr := hj 0 (Or.inr rfl)
  rw [norm_sub_rev] at hr
  rw [add_mul,add_mul (C+C+K*FiniteValue.loss p)]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hj z.n (Or.inl rfl))
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hi.trans hs) hr)))

end FoldExit.Quadrature
