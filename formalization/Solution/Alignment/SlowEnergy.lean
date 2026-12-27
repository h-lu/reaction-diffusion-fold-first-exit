module

public import Solution.Alignment.RateCorrection

@[expose] public section

/-! # Slow field comparison including the cost of the changed clock -/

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

def energyCost (L Y : ℝ) := (1+16*Y)*L

lemma slow_energy (he : 0 < e) (hu : e ≤ η e) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (h₁ : lap p v (V₁-G₁)) (h₂ : lap p v' (V₂-G₂)) (hg : ‖G₁-G₂‖ ≤ L*A)
    (hr : e*|1-a| ≤ 16*η e*(L*A)) (hv : ‖V₂‖ ≤ Y) :
    inner ℝ (e • V₁-a • (e • V₂)) (v-v') ≤ energyCost L Y*η e*A*‖v-v'‖ := by
  have ht := lap_subtract h₁ h₂
  rw [sub_sub_sub_comm] at ht
  have hd := lap_nonpos ht
  rw [inner_sub_left,sub_nonpos] at hd
  have hh := (hd.trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))).trans
    (mul_le_mul_of_nonneg_right hg (norm_nonneg (v-v')))
  have hx : ‖(1-a) • (e • V₂)‖ ≤ 16*η e*(L*A)*Y := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos he,
      ← mul_assoc,mul_comm |1-a|]
    exact mul_le_mul hr hv (norm_nonneg V₂) ((mul_nonneg he.le (abs_nonneg _)).trans hr)
  have hb := ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_right hx (norm_nonneg (v-v')))
  rw [show e • V₁-a • (e • V₂) = e • (V₁-V₂)+(1-a) • (e • V₂) by
    rw [smul_sub,sub_smul,one_smul]; abel,inner_add_left,real_inner_smul_left]
  unfold energyCost
  linarith only [hb,mul_le_mul_of_nonneg_left hh he.le,
    mul_le_mul_of_nonneg_right hu (mul_nonneg (mul_nonneg hL hA) (norm_nonneg (v-v')))]

lemma SourcePair.ratio (q : SourcePair p n e σ u v u' v' L)
    (he : 0 < e) (hL : μ p 1/4 ≤ L) (hp : η e^2/16 ≤ avg (F p 0 e u' v')) :
    e*|1-(avg (F p 0 e u' v'))⁻¹*avg (F p n e u v)| ≤
      16*η e*(L*(‖u-u'‖+‖v-v'‖+σ)) := by
  refine rate_bound he hp ((avg_dist _ _).trans (q.fast.trans ?_))
  linarith only [mul_le_mul_of_nonneg_right hL (norm_nonneg (u-u'))]

lemma energy_cost (hL : 1 ≤ L) (hY : 1 ≤ Y) :
    1 ≤ energyCost L Y ∧ 3/2*L ≤ energyCost L Y ∧ 16*L ≤ energyCost L Y := by
  have hl := zero_le_one.trans hL
  unfold energyCost
  have hh := mul_le_mul_of_nonneg_right hY hl
  constructor
  · linarith only [hh,hL]
  constructor <;> linarith only [hh,hL]

end FoldExit.Alignment
