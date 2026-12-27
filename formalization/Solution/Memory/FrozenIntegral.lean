module

public import Solution.Memory.TraceShift

public section

/-! # The leading memory vector and the error after integration on the half-line -/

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

lemma decay_pos (H : LinearFeedback p) (hb : 0 < b) (hc : 2*center p b ≤ -Real.sqrt b) :
    0 < decay p b := sub_pos.mpr (hc.trans_lt
      ((neg_neg_of_pos (Real.sqrt_pos.mpr hb)).trans (mu_pos H.length one_pos)))

lemma linear_integral (hd : 0 < decay p b) (a : ℝ) :
    IntegrableOn (linearTrace p b a) (Ici 0) ∧
      (∫ t in Ici (0:ℝ), linearTrace p b a t) = a • ((decay p b)⁻¹ • first) := by
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-decay p b*t)) (Ici 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) 0).congr_set_ae Ioi_ae_eq_Ici.symm
  refine ⟨hi.smul_const _,?_⟩
  unfold linearTrace
  rw [integral_smul_const, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (neg_neg_of_pos hd),neg_div_neg_eq,mul_zero,Real.exp_zero,
    one_div,smul_comm]

lemma projected_error (p : Model) (b a t : ℝ) (v : X) :
    ‖Q v-linearTrace p b a t‖ ≤ ‖v-linearTrace p b a t‖ := by
  have he : QCLM (linearTrace p b a t) = linearTrace p b a t := by
    rw [linearTrace,map_smul,map_smul,QCLM_eq_Q,first_Q]
  have ht := norm_Q_le (v-linearTrace p b a t)
  rwa [← QCLM_eq_Q,map_sub,he,QCLM_eq_Q] at ht

lemma integrated_error (hb : 0 < b) (ha : 0 < a) (hs : a ≤ b^2) (hK : 0 ≤ K) :
    Real.exp (-(Real.sqrt b/2)*0)/(Real.sqrt b/2)*(2/Real.sqrt b*(K*a^2)) ≤ a*(4*K*b) := by
  have hd := Real.sqrt_pos.mpr hb
  rw [mul_zero,Real.exp_zero]
  field_simp
  rw [Real.sq_sqrt hb.le]
  nlinarith only [mul_le_mul_of_nonneg_left hs hK]

end FoldExit.Memory
