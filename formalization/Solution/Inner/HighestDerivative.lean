module

public import Solution.Inner.WeightedBound

@[expose] public section

/-! # Absorption of the highest derivative in the contraction inequality -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {x : E} {f : E → F} {g : F → G} {B C : ℝ}

lemma absorb_top {M L A D U V : ℝ} (hM : 0 ≤ M) (hU : 0 ≤ U)
    (hs : M*L ≤ 1/2) (hg : V ≤ L*U + D) (hf : U ≤ A + M*V) :
    U ≤ 2*(A+M*D) := by
  linarith only [hf,mul_le_mul_of_nonneg_left hg hM,mul_le_mul_of_nonneg_right hs hU]

lemma derivative_of_fixed {M L A D : ℝ} {w : E → F} {r : E → G}
    (K : G →L[ℝ] F) (J : E →L[ℝ] F) (hk : 0 < k) (hx : ContDiffAt ℝ k r x)
    (he : w =ᶠ[𝓝 x] (⇑J) + K ∘ r)
    (hK : ‖K‖ ≤ M) (hJ : ‖J‖ ≤ A) (hs : M*L ≤ 1/2)
    (hg : ‖iteratedFDeriv ℝ k r x‖ ≤ L*‖iteratedFDeriv ℝ k w x‖ + D) :
    ‖iteratedFDeriv ℝ k w x‖ ≤ 2*(A + M*D) := by
  refine absorb_top ((norm_nonneg _).trans hK) (norm_nonneg _) hs hg ?_
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_add_apply
    J.contDiff.contDiffAt (K.contDiff.contDiffAt.comp x hx)]
  exact (norm_add_le _ _).trans (add_le_add ((clm_bound J hk x).trans hJ)
    ((K.norm_iteratedFDeriv_comp_left hx le_rfl).trans
      (mul_le_mul_of_nonneg_right hK (norm_nonneg _))))

variable {p : Model} {hL : 0 < p.L} {gp : GraphParams p} {n : ℕ}
    {q z : ℝ × X} {α β : ℝ}

def initCost (gp : GraphParams p) := max (1 + gp.η₀⁻¹) (μ p 1)⁻¹

def integralCost (gp : GraphParams p) := max gp.η₀⁻¹ (μ p 1 - gp.ηmax)⁻¹

lemma lpInitial_bound (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ)
    (hb : gp.η₀ ≤ β) : ‖lpInit p hL β (gp.hη₀_pos.trans_le hb) n‖ ≤ initCost gp := by
  have hp := gp.hη₀_pos.trans_le hb
  have h := mu_pos hL one_pos
  refine le_trans (b := max (1 + β⁻¹) (μ p 1)⁻¹) ?_
    (max_le_max (add_le_add le_rfl (inv_anti₀ gp.hη₀_pos hb)) le_rfl)
  unfold lpInit
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

def newBound (gp : GraphParams p) (k : ℕ) (C B : ℝ) :=
  2*(initCost gp + integralCost gp * lowerCost k C B)

lemma trajectory_bound (hL : 0 < p.L) (n : ℕ) (hk : k ∈ Ioc 0 5)
    (hx : q ∈ histSet gp) (hβ : β ∈ Icc (tier gp k) gp.ηmax)
    (hc : 0 ≤ C) (ho : HistoryJets gp C) (hb : 1 ≤ B)
    (hi : ∀ j : ℕ, 0 < j → j < k →
      ‖iteratedFDeriv ℝ j (trajectory hL gp n (weight gp k)) q‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (trajectory hL gp n β) q‖ ≤ newBound gp k C B := by
  have h := (base_le gp k).trans ((weight_le gp k).trans hβ.1)
  have hp := gp.hη₀_pos.trans_le h
  have hμ : β < μ p 1 := by linarith only [hβ.2,gp.hηmax_eq,mu_pos hL one_pos]
  refine derivative_of_fixed (lpOp p hL β hp hμ) (lpInit p hL β hp n) hk.1
    (source_smooth hL n hk.2 hx hβ) ?_ (lp_norm_K_le hL gp ⟨h,hβ.2⟩)
    (lpInitial_bound hL gp n h) gp.hK_small (weighted_bound hL n hk hx hβ hc ho hb hi)
  filter_upwards [(hist_open gp).mem_nhds hx] with y hy
  exact weighted_eq hL n hy hβ

end FoldExit.Inner
