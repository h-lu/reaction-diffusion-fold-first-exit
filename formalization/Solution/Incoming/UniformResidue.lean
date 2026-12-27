module

public import Solution.Incoming.ResidueSize

public section

/-! # Spatial bound and heat modulus of the contact residue -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {n : ℕ}
    {v w : X} {b c σ M θ : ℝ} {z : Contact}

lemma OperatorWindow.fast_derivative (A : OperatorWindow ip) (n : ℕ) {u v : X}
    (hu : ‖u‖ < ip.R_inc) (hv : ‖v‖ < ip.R_inc) {y : X} {R : ℝ} (hy : ‖y‖ ≤ R) :
    ‖fderiv ℝ (fun x => F p n 0 x v) u y‖ ≤ A.Fbound * R := by
  have hd := norm_partial_fast (A.fast n) hu hv
  dsimp only [jointFast] at hd
  exact (ContinuousLinearMap.le_opNorm _ y).trans (mul_le_mul hd hy (norm_nonneg _) A.hF.le)

lemma OperatorWindow.slow_derivative (A : OperatorWindow ip) (n : ℕ) {u v : X}
    (hu : ‖u‖ < ip.R_inc) (hv : ‖v‖ < ip.R_inc) {y : X} {R : ℝ} (hy : ‖y‖ ≤ R) :
    ‖fderiv ℝ (fun x => G p n 0 x v) u y‖ ≤ A.Gbound * R := by
  have hd := norm_partial_fast (A.slow n) hu hv
  dsimp only [jointSlow] at hd
  exact (ContinuousLinearMap.le_opNorm _ y).trans (mul_le_mul hd hy (norm_nonneg _) A.hG.le)

lemma RootField.slope_norm (h : RootField ip n v) (A : OperatorWindow ip)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) :
    let g := buildChart ip.rp.fc n
    ‖sourceSlope p n g (g.low v,v)‖ ≤ A.Gbound*(5/4) := by
  intro g
  have hi := (hc.2.2.2.2.2.2 _ h.lower.1 _ h.lower.2.1).1
  have hy : ‖deriv (fun y => g.U y v) (g.low v)‖ ≤ 5/4 :=
    norm_deriv_graphU_a_le' ip.rp.fc.fb.hL ip.rp.fc.fb.gp n _ h.graph_radius
  rw [(sourceSlope_eq ip.rp.fc.fb.hL hi).2]
  exact A.slow_derivative n h.graph h.small hy

lemma ReducedWindow.psi_bound (h : ReducedWindow ip D n b c σ z w)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) (A : OperatorWindow ip) (hV : ‖z.V‖ ≤ M) :
    Real.sqrt (∑' j, q p j * (psi p n (buildChart ip.rp.fc n) z j)^2) ≤ psiSize A M := by
  let fc := ip.rp.fc
  let g := buildChart fc n
  have ht := right_mem_Icc.mpr h.red.1.le
  have hf := h.field _ ht
  have hv := hf.lower
  have hh := h.red.2.2.2.2.2.1
  have heq : g.low z.v = critical g z := hv.2.2.2.2.2.1 hh
  have hu : ‖resting g z‖ < ip.R_inc := by
    rw [resting,← heq]
    exact hf.graph
  have hsp : speed p n g (critical g z) z.v = 0 := by rw [← heq]; exact hv.2.2.1
  have hav : |critical g z| < fc.fb.A₀ := by
    rw [← heq]
    have ha' : |g.low z.v| < fc.A_c := hv.2.1
    linarith only [ha',fc.hA_eq,fc.fb.hA₀_pos]
  have hvv : ‖z.v‖ < fc.fb.V₀ := by
    have hv' : ‖z.v‖ < fc.V_c := hv.1.2.1
    linarith only [hv',fc.hV_eq,fc.fb.hV₀_pos]
  have hφ := (eigen_zero_phi fc n z (B := B) hc.1 hc.2.1 hv.1 hh).2
  rw [zero_smul,zero_sub] at hφ
  have hR : ∀ y : X, ‖y‖ < ip.R_inc → sobolevSize p * ‖y‖ < ip.R_val := by
    intro y hy
    have := mu_pos fc.fb.hL one_pos
    unfold sobolevSize
    exact (mul_le_mul_of_nonneg_left hy.le (by positivity)).trans_lt ip.hR_val_cover
  have hbound := (psi_mem_X2 fc n ip.hM_d1g_nn ip.hM_d1g_1_nn ip.hM_d1g_2_nn hvv hav hsp
    h.red.2.2.2.2.2.2.1 hφ (hR _ hu) (hR _ hf.small)
    ip.hd1g_cd ip.hd1g_0 ip.hd1g_1 ip.hd1g_2).2
  have hy : ‖phi g z‖ ≤ 5/4 := norm_deriv_graphU_a_le' fc.fb.hL fc.fb.gp n _ hf.graph_radius
  have hs := (norm_sub_le z.V (slow p n g z.v)).trans (add_le_add hV
    (slowSize_bound ip n ⟨le_rfl,ip.he_safe_pos.le⟩ hf.graph hf.small))
  have hF : ‖-F p n 0 (resting g z) z.v‖ ≤ fastSize ip := by
    rw [norm_neg,resting,← heq]
    exact hf.fast_size
  have hd : ‖-fderiv ℝ (fun y => F p n 0 y z.v) (resting g z) (phi g z)‖ ≤ A.Fbound*(5/4) := by
    rw [norm_neg]
    exact A.fast_derivative (v := z.v) n hu hf.small hy
  exact Real.sqrt_le_sqrt (hbound.trans (psiPolynomial_mono ip
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _) (norm_nonneg _)
    (add_le_add hF hs) hy hd))

lemma ReducedWindow.heat_residue (h : ReducedWindow ip D n b c σ z w)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) (A : OperatorWindow ip)
    (hV : ‖z.V‖ ≤ M) (hk : 1 ≤ 4*κ p n (buildChart ip.rp.fc n) z)
    {t : ℝ} (ht : 0 ≤ t) :
    let y := contactResidue p n (buildChart ip.rp.fc n) z
    ‖heat p t y - y‖ ≤ Real.sqrt t * psiSize A M := by
  intro y
  have hκ := one_pos.trans_le hk
  unfold y contactResidue
  rw [← heatCLM_eq_heat p _ ht,map_smul,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hκ),heatCLM_eq_heat]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hk)).trans
    ((norm_heat_sub_self_of_X2 (h.psi_summable hc) ht).trans
      (mul_le_mul_of_nonneg_left (h.psi_bound hc A hV) (Real.sqrt_nonneg _)))

lemma ReducedWindow.residue_size (h : ReducedWindow ip D n b c σ z w)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) (A : OperatorWindow ip)
    (hk : 1 ≤ 4*κ p n (buildChart ip.rp.fc n) z) :
    ‖contactResidue p n (buildChart ip.rp.fc n) z‖ ≤ A.Gbound*(5/4) := by
  have ht := right_mem_Icc.mpr h.red.1.le
  have hf := h.field _ ht
  have hκ := one_pos.trans_le hk
  rw [contactResidue,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hκ),
    ← h.contact_slope hc]
  refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hk)).trans ?_
  exact hf.slope_norm A hc

end FoldExit.Incoming
