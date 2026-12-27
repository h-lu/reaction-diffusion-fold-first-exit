module

public import Solution.Alignment.AlignedForces

public section

/-! # Time dilation, orthogonality and diffusion for the two matched trajectories -/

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
variable {o : ℝ → ℝ} {s' t' : ℝ} {m₀ : ℕ}
variable {w₀ F₀ F₁ G₁ G₂ U₁ U₂ V₁ V₂ : X}

lemma lap_nonpos (hl : lap p u w) : inner ℝ w u ≤ 0 := by
  rw [lp.inner_eq_tsum]
  apply tsum_nonpos
  intro j
  change u j * w j ≤ 0
  rw [hl j]
  linarith only [mul_nonneg (mu_nonneg p j) (sq_nonneg (u j))]

lemma fluct_inner (ha : avg u = 0) (v : X) : inner ℝ v u = inner ℝ (Q v) u := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun j => ?_
  change u j * v j = u j * Q v j
  rw [Q_apply]
  by_cases hz : j = 0
  · change u 0 = 0 at ha
    rw [hz,ha,zero_mul,zero_mul]
  simp [hz]

lemma ratio_cancel (hp : 0 < b) (a : ℝ) :
    |1-b⁻¹*a| * b = |a-b| := by
  calc
    _ = |(1-b⁻¹*a)*b| := by rw [abs_mul,abs_of_pos hp]
    _ = |a-b| := by
      rw [sub_mul,one_mul,mul_right_comm b⁻¹,inv_mul_cancel₀ hp.ne',one_mul,abs_sub_comm]

lemma rate_bound (he : 0 < e) (hb : η e^2/16 ≤ avg F₁) (hn : |avg F₀-avg F₁| ≤ A) :
    e*|1-(avg F₁)⁻¹*avg F₀| ≤ 16*η e*A := by
  have hp := eta_positive he
  have hv : 0 < avg F₁ := (by positivity : 0 < η e^2/16).trans_le hb
  have hh := (ratio_cancel hv (avg F₀)).le.trans hn
  have hx := mul_le_mul_of_nonneg_left hb (abs_nonneg (1-(avg F₁)⁻¹*avg F₀))
  linarith only [mul_le_mul_of_nonneg_left (hx.trans hh) hp.le,
    congrArg (fun x => x*|1-(avg F₁)⁻¹*avg F₀|) (eta_cube he)]

lemma fast_energy (ha : avg u = avg u') (h₁ : lap p u (U₁-F₀))
    (h₂ : lap p u' (U₂-F₁)) (hp : 0 < avg F₁) (hu : ‖Q U₂‖ ≤ avg F₁/2)
    (hf : ‖F₀-F₁‖ ≤ μ p 1/4*‖u-u'‖ + A) :
    inner ℝ (U₁-((avg F₁)⁻¹*avg F₀) • U₂) (u-u') ≤
      -(μ p 1/2)*‖u-u'‖^2 + (3/2*A)*‖u-u'‖ := by
  let a := (avg F₁)⁻¹*avg F₀
  have h₀ : avg (u-u') = 0 := sub_eq_zero.mpr ha
  have hd := lap_subtract h₁ h₂
  rw [sub_sub_sub_comm] at hd
  have hl := lap_dissipative h₀ hd
  rw [inner_sub_left] at hl
  have hb : ‖(1-a) • Q U₂‖ ≤ ‖F₀-F₁‖/2 := by
    rw [norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans ?_
    rw [← mul_div_assoc,ratio_cancel hp]
    exact div_le_div_of_nonneg_right (avg_dist F₀ F₁) (by norm_num)
  have hx := ((le_abs_self _).trans (abs_real_inner_le_norm _ (u-u'))).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  rw [real_inner_smul_left,← fluct_inner h₀] at hx
  rw [show U₁-a • U₂ = U₁-U₂+(1-a) • U₂ by rw [sub_smul,one_smul]; abel,
    inner_add_left,real_inner_smul_left]
  linarith only [hl,hx,(le_abs_self _).trans (abs_real_inner_le_norm (F₀-F₁) (u-u')),
    mul_le_mul_of_nonneg_right hf (norm_nonneg (u-u')),
    mul_nonneg (mu_nonneg p 1) (sq_nonneg ‖u-u'‖)]

end FoldExit.Alignment
