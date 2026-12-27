module

public import Solution.Inner.HistoryRegular

@[expose] public section

/-! # Differentiable histories at the two weights used for each order -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {hL : 0 < p.L} {gp : GraphParams p} {n k : ℕ}
    {x y : ℝ × X} {α β B C : ℝ}

def weight (gp : GraphParams p) (k : ℕ) := (nlWeight k:ℝ)*gp.η₀

def tier (gp : GraphParams p) (k : ℕ) := ((k+1:ℕ):ℝ)*weight gp k

lemma base_le (gp : GraphParams p) (k : ℕ) : gp.η₀ ≤ weight gp k :=
  le_mul_of_one_le_left gp.hη₀_pos.le (by exact_mod_cast nlWeight_pos k)

lemma weight_pos (gp : GraphParams p) (k : ℕ) : 0 < weight gp k :=
  gp.hη₀_pos.trans_le (base_le gp k)

lemma weight_le (gp : GraphParams p) (k : ℕ) : weight gp k ≤ tier gp k :=
  le_mul_of_one_le_left (weight_pos gp k).le (by exact_mod_cast (Nat.succ_pos k))

lemma tier_step (gp : GraphParams p) (k : ℕ) : tier gp k ≤ weight gp (k+1) := by
  have h : (k+1)*nlWeight k ≤ nlWeight (k+1) := by
    rw [nlWeight]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold tier weight
  rw [← mul_assoc,← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) gp.hη₀_pos.le

def trajectory (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ) (α : ℝ)
    (q : ℝ × X) := histFix p hL gp n q α

/-- The weighted fixed point theorem is used here before evaluation at zero. -/
lemma trajectory_smooth (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ) (hk : k ≤ 5)
    (ha : α ∈ Icc (weight gp k) gp.ηmax) :
    ContDiffOn ℝ k (trajectory hL gp n α) (histSet gp) := by
  let K : ∀ η, Hist X →L[ℝ] Hist (ℝ × X) := fun η =>
    if h : η ∈ Icc gp.η₀ gp.ηmax then
      lpOp p hL η (lt_of_lt_of_le gp.hη₀_pos h.1)
        (by linarith [h.2, gp.hηmax_eq, mu_pos hL one_pos])
    else 0
  let L₀ : (ℝ × X) → ∀ η, Hist (ℝ × X) := fun q η =>
    if h : η ∈ Icc gp.η₀ gp.ηmax then
      lpInit p hL η (lt_of_lt_of_le gp.hη₀_pos h.1) n q
    else 0
  exact contDiffOn_nonlinear_scale_fix k (isOpen_univ.prod Metric.isOpen_ball)
    (convex_univ.prod (convex_ball 0 gp.R_g)) (scale_down (histNonlin_smooth gp n) hk)
    (by have := gp.hC₁_pos; have := gp.hR_pos; positivity)
    (fun z q hq => histNonlin_fderiv_z_le gp n z (by simpa [Metric.mem_ball, dist_zero_right] using hq.2))
    gp.hη₀_pos.le gp.hη₀_pos le_rfl K
    (fun η hη => by
      simp only [K, hη, ↓reduceDIte]
      exact (mul_le_mul_of_nonneg_right (lp_norm_K_le hL gp hη)
        (by have := gp.hC₁_pos; have := gp.hR_pos; positivity)).trans gp.hK_small)
    (fun α β h hα hβ => by simp only [K, hα, hβ, ↓reduceDIte]; exact lpOp_compat hL h _ _ _ _)
    L₀
    (fun q _ α β h hα hβ => by simp only [L₀, hα, hβ, ↓reduceDIte]; exact lpInit_compat hL h _ _ n q)
    (fun η hη => by
      simp only [L₀, hη, ↓reduceDIte]
      exact ((lpInit p hL η (lt_of_lt_of_le gp.hη₀_pos hη.1) n).contDiff).contDiffOn)
    (histFix p hL gp n)
    (fun q hq η hη => by
      simp only [K, L₀, hη, ↓reduceDIte]
      exact histFix_eq hL gp n (by simpa [Metric.mem_ball, dist_zero_right] using hq.2) hη)
    α ha

lemma trajectory_at (hL : 0 < p.L) (n : ℕ) (hk : k ≤ 5)
    (ha : α ∈ Icc (weight gp k) gp.ηmax) (hx : x ∈ histSet gp) :
    ContDiffAt ℝ k (trajectory hL gp n α) x :=
  (trajectory_smooth hL gp n hk ha).contDiffAt ((hist_open gp).mem_nhds hx)

lemma change_weight (hL : 0 < p.L) (n : ℕ) (ha : α ∈ Icc gp.η₀ gp.ηmax)
    (hab : α ≤ β) (hb : β ≤ gp.ηmax) (hx : x ∈ histSet gp) (t : Iic (0:ℝ)) :
    fieldAt α (trajectory hL gp n α) t =ᶠ[𝓝 x] fieldAt β (trajectory hL gp n β) t := by
  filter_upwards [(hist_open gp).mem_nhds hx] with q hq
  unfold fieldAt trajectory
  rw [← histFix_compat hL gp n (hist_mem.mp hq) hab ha ⟨ha.1.trans hab,hb⟩,
    histEmbed_apply,smul_smul,← Real.exp_add,show -β*t.val+(β-α)*t.val = -α*t.val by ring]

end FoldExit.Inner
