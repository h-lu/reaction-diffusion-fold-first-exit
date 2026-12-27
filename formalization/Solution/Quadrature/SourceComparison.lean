module

public import Solution.Quadrature.SourceDerivative

@[expose] public section

/-! # Comparison of source slopes on an interval with a common displacement -/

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

abbrev derivative (z : Test d₀) (k : ℕ) (x : ℝ) :=
  sourceRate ip k (stage z k).v (mean z k+x)

lemma slope_comparison (J : Bounds d₀) :
    SmoothPair p Point.precision (fun u : Point d₀ => derivative u.z u.rank u.x)
      (fun u => derivative u.z 0 u.x) := by
  have hi := point_inputs J
  have hf := point_floor d₀
  have hr := h.W.region
  have hx := reaction_pair hr (hr.slow.partial (1,0,0)) (fast_pair ip.rp.fc hi hf)
    (slow_pair hi) (fun u => face_range hr (u.frame J (Or.inl rfl)))
    (fun u => face_range hr (u.frame J (Or.inr rfl)))
  have hh := mean_zero_pair (hx.product (tangent_pair ip.rp.fc hi hf) ip.rp.fc.fb.hL)
  refine (hh.project hf).congr (fun u => (sourceRate_eq hr (u.frame J (Or.inl rfl))).symm) ?_
  intro u
  exact ((sourceRate_eq hr (u.frame J (Or.inr rfl))).trans (proj_zero _)).symm

lemma divided_difference (J : Bounds d₀) :
    ∃ K > (0:ℝ), ∀ z : Test d₀, ∀ x ∈ Icc 0 (common z),
      ‖slowAt z z.n x-slowAt z 0 x‖ ≤ K*z.precision*x := by
  obtain ⟨K,hK,hb⟩ := (slope_comparison J).pair
  refine ⟨K,hK,?_⟩
  intro z
  have hd (x) (hx : x ∈ Icc 0 (common z)) :=
    (derivative_at J z z.n (Icc_subset_Icc_right (common_le z (Or.inl rfl)) hx)).sub
      (derivative_at J z 0 (Icc_subset_Icc_right (common_le z (Or.inr rfl)) hx))
  have he := vanish_step (j := 0) (v := fun x => derivative z z.n x-derivative z 0 x)
    (mul_pos hK (fine_pos p z.n)).le (by simp [slow_zero]) hd
    (fun x hx => by rw [pow_zero,mul_one]; exact (hb ⟨z,x,hx⟩).2.2)
  simpa only [Pi.sub_apply,Nat.zero_add,pow_one] using he

lemma divided_size (J : Bounds d₀) (u : Step d₀) (hk : u.z.active k) :
    ‖slowAt u.z k u.x‖ ≤ (J.P+J.Q)*u.x := by
  have he := J.density u.z k
  refine (norm_le_norm_sub_add _ (u.x • tangent u.z k)).trans ?_
  rw [norm_smul,Real.norm_of_nonneg u.pos.le,add_mul,mul_comm J.Q]
  exact add_le_add ((he.field _ (u.region hk)).trans
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one u.pos.le (u.one J) (by decide : (2:ℕ) ≠ 0)) J.field.le))
    (mul_le_mul_of_nonneg_left he.slope u.pos.le)

abbrev divided (u : Step d₀) (k : ℕ) := u.x⁻¹ • slowAt u.z k u.x

lemma divided_pair (J : Bounds d₀) :
    paired Step.error (fun u : Step d₀ => divided u u.rank) (fun u => divided u 0) := by
  obtain ⟨K,hK,hb⟩ := divided_difference J
  have he (u : Step d₀) {k : ℕ} (hk : u.z.active k) : ‖divided u k‖ ≤ J.P+J.Q := by
    rw [divided,norm_smul,Real.norm_of_nonneg (inv_pos.mpr u.pos).le,inv_mul_le_iff₀ u.pos,
      mul_comm u.x]
    exact divided_size J u hk
  refine pair_of (add_pos J.field J.slope) (fun u =>
    ⟨he u (Or.inl rfl),he u (Or.inr rfl)⟩) hK ?_
  intro u
  rw [divided,divided,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr u.pos).le,
    inv_mul_le_iff₀ u.pos,mul_comm u.x]
  exact hb u.z _ u.inside

end FoldExit.Quadrature
