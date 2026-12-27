module

public import Solution.Incoming.UniformResidue

@[expose] public section

/-! # Growth of the first variation with constants independent of the path -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {n : ℕ}
    {v w : X} {b c σ M θ : ℝ} {z : Contact}
    {J : LagRates} {P : ℝ → X} {I : X} {H : ℝ}

def startFactor (A : OperatorWindow ip) (b H : ℝ) := |earlyCost A b H * (b/4)| + H

def growthFactor (A : OperatorWindow ip) (J : LagRates) (b M H : ℝ) :=
  Real.exp (2*A.linear) * (startFactor A b H + (poleFactor A J M + A.Gbound*(5/4)))

def regularFactor (A : OperatorWindow ip) (J : LagRates) (b M H : ℝ) :=
  poleFactor A J M + A.linear * growthFactor A J b M H

def logWeight (d : ℝ) := 1 + |Real.log d|

lemma logWeight_one (d : ℝ) : 1 ≤ logWeight d := le_add_of_nonneg_right (abs_nonneg _)

lemma logWeight_pos (d : ℝ) : 0 < logWeight d := one_pos.trans_le (logWeight_one d)

lemma ReducedWindow.start_bound (h : ReducedWindow ip D n b c σ z w)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) (A : OperatorWindow ip)
    (hb : b ∈ Ioo 0 ip.rp.b_max) (hi : ‖I‖ ≤ H)
    (hm : mild p n 1 0 (Ico 0 z.T) I (variationSource ip n z P) P) :
    ‖P (b/4)‖ ≤ startFactor A b H := by
  have ht : b/4 ∈ Icc (0:ℝ) (b/2) := by constructor <;> linarith only [hb.1]
  have hv := h.early_variation hc A hb hm hi ht
  exact (norm_le_norm_sub_add _ (heat p (b/4) I)).trans (add_le_add
    (hv.trans (le_abs_self _)) ((norm_heat_le _ ht.1 _).trans hi))

lemma UniformPath.regular (u : UniformPath ip b M) (A : OperatorWindow ip)
    (h : ReducedWindow ip D n b c σ z w) (hc : chartOK p n (buildChart ip.rp.fc n) B)
    (tube : RootTube ip D n b z J) (hb : 0 < b) (hT : z.T ≤ 1)
    (hm : mild p n 1 0 (Ico 0 z.T) I (variationSource ip n z P) P)
    (θ : ℝ) (ht : θ ∈ Ico (b/4) z.T) :
    ‖variationSource ip n z P θ + (z.T-θ)⁻¹ • contactResidue p n (buildChart ip.rp.fc n) z‖ ≤
      (poleFactor A J M + A.linear * ‖P θ‖)/Real.sqrt (z.T-θ) := by
  have hθ := (by positivity : 0 < b/4).trans_le ht.1
  have ht' : θ ∈ Ico 0 z.T := ⟨hθ.le,ht.2⟩
  obtain ⟨hon,hv,ha,hh⟩ := tube.path θ ht
  have hs := slow_derivative_sqrt (D := D) hc hon hv ha (sub_pos.mpr ht.2)
    ((sub_le_self _ hθ.le).trans hT) hh (hm.2.2 _ ht').1
    ((h.field _ (Ico_subset_Icc_self ht')).bounds A).joint
  rw [variationSource,add_assoc,add_div,add_comm (poleFactor _ _ _ / _)]
  exact (norm_add_le _ _).trans (add_le_add hs (u.pole A h hc tube hb hT ht))

lemma UniformPath.growth (u : UniformPath ip b M) (A : OperatorWindow ip)
    (h : ReducedWindow ip D n b c σ z w) (hc : chartOK p n (buildChart ip.rp.fc n) B)
    (tube : RootTube ip D n b z J) (hb : b ∈ Ioo 0 ip.rp.b_max) (hT : z.T ≤ 1)
    (hi : ‖I‖ ≤ H) (hm : mild p n 1 0 (Ico 0 z.T) I (variationSource ip n z P) P)
    (ht : θ ∈ Ico (b/4) z.T) :
    ‖P θ‖ ≤ growthFactor A J b M H * logWeight (z.T-θ) := by
  have hs := div_nonneg hb.1.le (by norm_num : (0:ℝ) ≤ 4)
  have hv := variation_growth hm hs ht ((sub_le_self _ hs).trans hT)
    (poleFactor_nonneg A J u.pos) A.linear_pos.le (u.regular A h hc tube hb.1 hT hm)
  exact hv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (h.start_bound hc A hb hi hm) (add_le_add le_rfl (h.residue_size hc A tube.k)))
    (Real.exp_pos _).le) (logWeight_pos _).le)

lemma UniformPath.regular_bound (u : UniformPath ip b M) (A : OperatorWindow ip)
    (h : ReducedWindow ip D n b c σ z w) (hc : chartOK p n (buildChart ip.rp.fc n) B)
    (tube : RootTube ip D n b z J) (hb : b ∈ Ioo 0 ip.rp.b_max) (hT : z.T ≤ 1)
    (hi : ‖I‖ ≤ H) (hm : mild p n 1 0 (Ico 0 z.T) I (variationSource ip n z P) P)
    (θ : ℝ) (ht : θ ∈ Ico (b/4) z.T) :
    ‖variationSource ip n z P θ + (z.T-θ)⁻¹ • contactResidue p n (buildChart ip.rp.fc n) z‖ ≤
      regularFactor A J b M H * logWeight (z.T-θ) / Real.sqrt (z.T-θ) := by
  refine (u.regular A h hc tube hb.1 hT hm θ ht).trans (div_le_div_of_nonneg_right ?_
    (Real.sqrt_nonneg _))
  rw [regularFactor,add_mul,mul_assoc A.linear]
  exact add_le_add (le_mul_of_one_le_right (poleFactor_nonneg A J u.pos) (logWeight_one _))
    (mul_le_mul_of_nonneg_left (u.growth A h hc tube hb hT hi hm ht) A.linear_pos.le)

end FoldExit.Incoming
