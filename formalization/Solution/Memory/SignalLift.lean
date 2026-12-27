module

public import Solution.Memory.TangentSignal

@[expose] public section

/-! # Value and sign of the quadratic pairing at the fold -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Memory
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Inner FoldExit.AiryPole FoldExit.AiryAsymp MeasureTheory
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {n : ℕ} {g : Chart}
    {z : Contact} {x x' : Input} {u u' : Exit} {v w w' : X} {E : ℝ} {F₀ : PassageBox ip B m E}
variable {a b s t r T d c K L M δ ε : ℝ} {y y' W W' : ℝ → X} {ξ ξ' h i : X}
    {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ} {A : OperatorWindow ip}
variable {fc : FoldChartParams p} {U : ℝ} {j : ℕ}

lemma lift_first (H : LinearFeedback p) (fc : FoldChartParams p) :
    liftV (buildChart fc 0) 0 0 first = (-(μ p 1)⁻¹) • first := by
  ext j
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hj : j = 0
  · subst j
    simp only [first_apply,show (0:ℕ) ≠ 1 by decide,↓reduceIte,mul_zero]
    exact lift_mean fc (by rw [norm_zero]; exact fc.fb.gp.hR_pos) 0 first
  have hp := mu_pos H.length (Nat.pos_of_ne_zero hj)
  apply mul_left_cancel₀ (neg_ne_zero.mpr hp.ne')
  rw [← lift_lap H fc j,first_apply]
  split
  · subst j
    rw [mul_one,neg_mul_neg,mul_inv_cancel₀ hp.ne']
  simp

lemma lift_smul (g : Chart) (a : ℝ) (v : X) (b : ℝ) (h : X) :
    liftV g a v (b • h) = b • liftV g a v h := by
  unfold liftV
  rw [← map_smul,Prod.smul_mk,smul_zero]

lemma avg_mul (hL : 0 < p.L) (v w : X) :
    avg (mulX p v w) = ∑' j : ℕ, coef p w j * coef p v j := by
  have he := mulX_proj_selfAdjoint hL 0 v w (flat 1) (proj_zero _) (proj_zero _)
  rw [proj_zero,proj_zero,mulX_comm p v (flat 1),mulX_flat p hL,one_smul] at he
  rw [← he,tsum_eq_single 0]
  · simp [coef,q_zero,flat_apply,avg]
  intro j hj
  simp [coef,flat_apply,hj]

lemma first_square (H : LinearFeedback p) : avg (mulX p first first) = 1/q p 1 := by
  rw [avg_mul H.length,tsum_eq_single 1]
  · simp only [coef,first_apply,↓reduceIte,← sq,div_pow,one_pow,
      Real.sq_sqrt (q_pos p 1).le]
  intro j hj
  simp [coef,first_apply,hj]

def pairing (H : LinearFeedback p) (g : Chart) (c : ℝ × X) (Y h : X) :=
  avgCLM (mulXCLM p H.length Y (liftV g c.1 c.2 h))

lemma first_pairing (H : LinearFeedback p) (fc : FoldChartParams p) :
    let g := buildChart fc 0
    0 < pairing H g 0 (liftV g 0 0 first) ((μ p 1)⁻¹ • first) := by
  intro g
  have hm : 0 < μ p 1 := mu_pos H.length (by decide)
  have hq := q_pos p 1
  change 0 < avgCLM (mulXCLM p H.length (liftV (buildChart fc 0) 0 0 first)
    (liftV (buildChart fc 0) 0 0 ((μ p 1)⁻¹ • first)))
  simp only [lift_smul,lift_first H,map_smul,smul_apply]
  rw [mulXCLM_apply,show avgCLM (mulX p first first) = 1/q p 1 from
      first_square H]
  simp only [smul_eq_mul,neg_mul,mul_neg,neg_neg]
  positivity

end FoldExit.Memory
