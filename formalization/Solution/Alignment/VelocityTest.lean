module

public import Solution.Crossing.SwitchFamily

public section

/-! # Estimating a Laplacian by transferring its derivatives to a smooth test vector -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Alignment
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T e σ L D₀ : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
  {r r' : Run} {h : Setup ip B m E b θ I} {H : OperatorWindow ip}
variable {Y : ℝ} {u' v' V W : X}
variable {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ}
variable {P : Transport.Paths h l e σ}
open FoldExit.Transport FoldExit.AiryPole FoldExit.AiryAsymp
variable {G₀ : SpatialWindow ip} {a U D₁ δ ξ τ : ℝ} {q : ScalarData} {g : Chart}
open FoldExit.Crossing
variable {u₀ v₀ f g₀ Z : X} {N₀ R₀ : ℝ}

lemma test_lap (hy : lap p y v) (hw : Sob p 2 w A) :
    |inner ℝ v w| ≤ ‖y‖*A := by
  obtain ⟨u,hu,rfl⟩ := Dual.sob_range hw
  rw [Dual.lower_two]
  have he : inner ℝ v (invQCLM p u) = inner ℝ (invQCLM p v) u := by
    rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
    refine tsum_congr fun j => ?_
    change invQCLM p u j * v j = u j * invQCLM p v j
    rw [invQCLM_apply,invQCLM_apply]
    ring
  rw [he,invQCLM_of_lap hy]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (norm_lapToNeg1_le _ _) hu (norm_nonneg _) (norm_nonneg _))

lemma relative_two (j : Scale e a) (hw : Sob p 8 w M) (h₀ : η e^2/32 ≤ ‖w‖) :
    Sob p 2 w (2*((32*M+1)*‖w‖)*((a^8)⁻¹)^2) := by
  have hm := hw.nn
  have hp := j.pos
  have hd : 1 ≤ (a^8)⁻¹ := one_le_inv₀ (pow_pos hp 8) |>.mpr (pow_le_one₀ hp.le j.unit)
  refine interpolate (le_mul_of_one_le_left (norm_nonneg _) (by linarith only [hm])) (k := 8)
    (hw.mono ?_) hd (by decide)
  rw [inv_pow,← pow_mul,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rw [j.eta,← pow_mul] at h₀
  norm_num at h₀ ⊢
  linarith only [mul_le_mul_of_nonneg_left h₀ hm,norm_nonneg w]

lemma small_test (j : Scale e a) (hy : ‖y‖ ≤ Y*e) (hl : lap p y (w-u))
    (hw : Sob p 8 w M) (h₀ : η e^2/32 ≤ ‖w‖)
    (hs : (2*Y*(32*M+1))*a^16 ≤ 1/128) :
    ‖w‖ ≤ η e^2/128 + ‖u‖ := by
  have hp := j.pos
  have he := eta_positive j.eps
  have hpos := (by positivity : 0 < η e^2/32).trans_le h₀
  have hi := (le_abs_self _).trans (test_lap hl (relative_two j hw h₀))
  have hm := hw.nn
  have hb : Y*e*(2*((32*M+1)*‖w‖)*((a^8)⁻¹)^2) ≤ η e^2/128 * ‖w‖ := by
    rw [j.eta]
    conv_lhs => rw [j.parameter]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hs
      (show 0 ≤ (a^32)^2 * ‖w‖ by positivity)).trans_eq (by ring))
    field_simp
  have hx := hi.trans ((mul_le_mul_of_nonneg_right hy (by positivity)).trans hb)
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at hx
  apply le_of_mul_le_mul_right _ hpos
  linarith only [hx,(le_abs_self _).trans (abs_real_inner_le_norm u w)]

end FoldExit.Alignment
