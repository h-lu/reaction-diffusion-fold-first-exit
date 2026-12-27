module

public import Solution.Incoming.Approach

@[expose] public section

/-! # Uniform size of the finite part and the regularized variation -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {E M : ℝ}
    {n : ℕ} {x : Input} {y P : ℝ → X} {pStar : X} {θ a : ℝ}
    {L e d : ℝ}

lemma short_weight {F : ℝ} (hd : d ∈ Ioc (0:ℝ) 1) :
    F * Real.sqrt d * logWeight d ≤ |F| * 2 := by
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self _) (sqrt_log_bound hd.1 hd.2)
    (mul_nonneg (Real.sqrt_nonneg _) (logWeight_pos d).le) (abs_nonneg _)

def starFactor (H : LayerBox ip B m E) (A : OperatorWindow ip) (M : ℝ) :=
  |finiteFactor H A M| * 2 +
    (startFactor A B.b (memoryBound ip B.b B.ρ) + logWeight (B.b/2)*(A.Gbound*(5/4)))

theorem FirstCorrection.star_size (h : FirstCorrection ip m n x y P pStar)
    (H : LayerBox ip B m E) (A : OperatorWindow ip) (hh : 1 ≤ p.h)
    (hx : x ∈ ball p B) (u : UniformPath ip B.b M) :
    ‖pStar‖ ≤ starFactor H A M := by
  let z := contact p n m x
  let q := contactResidue p n (m.graph n) z
  have hb := H.window.hb
  have hr := H.window.entry n x hx (E/2) ⟨half_pos H.window.hE,half_lt_self H.window.hE⟩
  have hc := H.window.charts n
  rw [H.window.graph] at hc
  have hi := h.memory_bound H hh hx
  have hd : B.b/2 ≤ z.T - B.b/4 := by linarith only [hr.red.lo]
  have hd' : z.T-B.b/4 ≤ 1 :=
    (sub_le_self _ (by linarith only [hb.1])).trans hr.time
  have h₀ := (half_pos hb.1).trans_le hd
  have h₁ := h.regular_rate H A hh hx u (θ := B.b/4) ⟨le_rfl,sub_pos.mp h₀⟩
  have h₂ := h₁.trans (short_weight ⟨h₀,hd'⟩)
  have h₃ : ‖q‖ ≤ A.Gbound*(5/4) := by
    unfold q
    rw [H.window.graph]
    exact hr.red.residue_size hc A hr.tube.k
  have h₄ : |Real.log (z.T-B.b/4)| ≤ logWeight (B.b/2) :=
    (le_add_of_nonneg_left zero_le_one).trans (logWeight_mono (half_pos hb.1) hd hd')
  refine (norm_le_norm_sub_add pStar (regularized z.T q P (B.b/4))).trans (add_le_add ?_ ?_)
  · rw [norm_sub_rev]
    exact h₂
  unfold regularized
  refine (norm_sub_le _ _).trans (add_le_add (hr.red.start_bound hc A hb hi h.equation) ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul h₄ h₃ (norm_nonneg _) (logWeight_pos _).le

lemma overlap_power {R : ℝ} (he : 0 < e) (hR : 1 ≤ R) (hd : R*η e^2 ≤ d) :
    e * d^(-(3/2:ℝ)) ≤ 1 := by
  obtain ⟨hp,h⟩ := overlap_scale he hR hd
  rw [Real.rpow_neg hp.le,← div_eq_mul_inv,div_le_one (by positivity),
    show (3/2:ℝ) = 1 + 1/2 by norm_num,Real.rpow_add hp,Real.rpow_one,← Real.sqrt_eq_rpow]
  exact (le_mul_of_one_le_left he.le hR).trans h

end FoldExit.Incoming
