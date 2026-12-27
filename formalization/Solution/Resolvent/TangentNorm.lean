module

public import Solution.Resolvent.ScaledLag

public section

/-! # Uniform Sobolev bounds for tangent responses up to the fold -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Resolvent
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

lemma height_floor (s : Moment h a) (hk : s.active k) :
    (s.margin/2)/4 ≤ (buildChart ip.rp.fc k).height (s.slow k) := by
  have he := height_time (h.H.entry k _ s.trial.member _ ⟨half_pos h.H.hE,half_lt_self h.H.hE⟩)
    (Ioo_subset_Icc_self (s.offset hk))
  change ((s.trial.z k).T-s.trial.atRank k s.time)/8 ≤ _ at he
  rw [s.trial.remaining] at he
  exact (show (s.margin/2)/4 = s.margin/8 by ring).trans_le he

lemma inverse_size (s : Moment h a) (hk : s.active k) (w : X) :
    ‖solveLin ip.rp.fc k (s.slow k) w‖ ≤
      (invLinearBound ip.rp.fc+1)*Real.sqrt 2*s.radius⁻¹*‖w‖ := by
  have hr := s.interval
  have hh := (half_le_self hr.1.le).trans hr.2
  refine (solveLin_sqrt ip.rp.fc k (s.root hk).lower (half_pos hr.1) hh (height_floor s hk) w).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [Real.sqrt_div hr.1.le,div_div_eq_mul_div,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)) (inv_nonneg.mpr s.radius_pos.le)

lemma tangent_size (ha : Slice H a) (j : ℕ) :
    ∃ K > (0:ℝ), ∀ (s : Moment h a) {k w C}, s.active k → proj k w = w → Sob p j w C →
      Sob p j (lowerD ip.rp.fc k (s.slow k) w) (K*s.radius⁻¹*C) := by
  induction j with
  | zero =>
    obtain ⟨A,hA,hu⟩ := coefficient_bound ha (h.W.region.fast.partial (0,1,0)) 0
    have := cost_pos p 0
    have := (pole_coefficients ip).1
    refine ⟨(invLinearBound ip.rp.fc+1)*Real.sqrt 2*(cost p 0*A),by positivity,?_⟩
    intro s k w C hk hp hw
    have hz := sob_proj (strong_product (Convolution.controls.of_sob (hu s hk)) ip.rp.fc.fb.hL hw) k
    have hr := s.radius_pos
    rw [tangent_formula s hk hp,sob_zero]
    refine (inverse_size s hk _).trans ?_
    rw [norm_neg]
    exact (mul_le_mul_of_nonneg_left hz.norm (by positivity :
      0 ≤ (invLinearBound ip.rp.fc+1)*Real.sqrt 2*s.radius⁻¹)).trans_eq (by ring)
  | succ j ih =>
    obtain ⟨K,hK,hb⟩ := ih
    obtain ⟨A,hA,hu⟩ := coefficient_bound ha (h.W.region.fast.partial (1,0,0)) j
    obtain ⟨L,hL,hv⟩ := coefficient_bound ha (h.W.region.fast.partial (0,1,0)) (j+1)
    have := cost_pos p j
    have := cost_pos p (j+1)
    refine ⟨K+cost p j*A*K+cost p (j+1)*L,by positivity,?_⟩
    intro s k w C hk hp hw
    have hy := strong_product (Convolution.controls.of_sob (hv s hk)) ip.rp.fc.fb.hL hw
    have he := (s.root hk).linear hp
    have ht := he.gain ip.rp.fc.fb.hL (Convolution.controls.of_sob (hu s hk))
      (hb s hk hp (hw.drop (Nat.le_succ j))) (shifted_of hy) (by omega)
    refine ht.mono ?_
    have h₁ := le_mul_of_one_le_right hy.nn (one_le_inv₀ s.radius_pos |>.mpr s.radius_le)
    linarith only [h₁]

lemma drift_size (ha : Slice H a) (j : ℕ) :
    ∃ K > (0:ℝ), ∀ (s : Moment h a) {k w C}, s.active k → proj k w = w → Sob p j w C →
      Sob p j (slowD ip k (s.slow k) w) (K*s.radius⁻¹*C) := by
  obtain ⟨A,hA,hu⟩ := coefficient_bound ha (h.W.region.slow.partial (1,0,0)) j
  obtain ⟨L,hL,hv⟩ := coefficient_bound ha (h.W.region.slow.partial (0,1,0)) j
  obtain ⟨K,hK,hb⟩ := tangent_size ha j
  have := cost_pos p j
  refine ⟨cost p j*A*K+cost p j*L,by positivity,?_⟩
  intro s k w C hk hp hw
  have hx := strong_product (Convolution.controls.of_sob (hu s hk)) ip.rp.fc.fb.hL (hb s hk hp hw)
  have hy := strong_product (Convolution.controls.of_sob (hv s hk)) ip.rp.fc.fb.hL hw
  rw [drift_row s hk]
  refine (sob_proj (sob_Q (sob_add hx hy)) k).mono ?_
  have h₁ := le_mul_of_one_le_right hy.nn ((one_le_inv₀ s.radius_pos).mpr s.radius_le)
  linarith only [h₁]

end FoldExit.Resolvent
