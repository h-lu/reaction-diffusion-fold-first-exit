module

public import Solution.ReducedError.StaticRegularity

public section

/-! # Transfer a projected fast equilibrium to a different stationary equation -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.ReducedError
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner hiding amplitude
variable {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
  {J : LagRates} {q₀ E : ℝ} {x : Input} {r : Run} {z : Contact} {m : Family}
open FoldExit.Smoothing
variable {l : ℕ} {b β θ : ℝ}
variable {φ : Reaction} {w' y' : X} {e' : ℝ}
variable {U : Set Input} {δ : ℝ}
open FoldExit.Tails
variable {γ α c d₀ : ℝ} {r' : Run}
open FoldExit.LocalFlow
variable {v₀ u₀ z₀ w₀ : X}
open FoldExit.Dual
variable {F G H U₁ V₁ F₁ G₁ : ℝ → ℝ} {σ τ η₀ : ℝ}
open FoldExit.Convolution
variable {P : ℝ × ℝ → Prop} {B₁ B₂ A₁ A₂ : ℝ}
variable {i₁ i₂ : Kind}
variable {I : Branch}
open FoldExit.Leakage
open FoldExit.Recovery
variable {z' : Contact} {g₀ : Chart}
variable {gp : GraphParams p} {fc : FoldChartParams p} {n' : ℕ} {a' : ℝ}

lemma fixed_lip (hL : 0 < p.L) (gp : GraphParams p) (n : ℕ) (hw : ‖w‖ ≤ gp.R_g)
    (hw' : ‖w'‖ ≤ gp.R_g) (hy : ‖y‖ < gp.R_g) :
    ‖FoldExit.F p n 0 w y - FoldExit.F p n 0 w' y‖ ≤ μ p 1/4 * ‖w-w'‖ := by
  have hv := mem_ball_zero_iff.mpr hy
  have hd (x : X) : DifferentiableAt ℝ (fun u => cutoffNonlin p gp.R_g n (u,y)) x :=
    DifferentiableAt.comp (g:=cutoffNonlin p gp.R_g n) (f:=fun u => (u,y)) x
      (((gp.hcut_smooth n).contDiffOn_one.differentiableOn one_ne_zero (x,y)
        ⟨trivial,hv⟩).differentiableAt
        ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨trivial,hv⟩))
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)).differentiableAt
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hd x)
    (fun x _ => gp.hcut_Du n x y hy) (mem_univ w') (mem_univ w)
  rw [gp.hcut_eq n w y hw hy,gp.hcut_eq n w' y hw' hy,add_sub_add_right_eq_sub] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [gp.hDu_small,mu_pos hL one_pos])
    (norm_nonneg _))

lemma fixed_gap (hL : 0 < p.L) (gp : GraphParams p)
    (hw : ‖w‖ ≤ gp.R_g) (hw' : ‖w'‖ ≤ gp.R_g) (hy' : ‖y'‖ < gp.R_g)
    (h : w = flat a + invLapQ p hL (FoldExit.F p n 0 w y))
    (h' : w' = flat a' + invLapQ p hL (FoldExit.F p n' 0 w' y'))
    (hd : ‖FoldExit.F p n 0 w y - FoldExit.F p n' 0 w y'‖ ≤ δ) :
    ‖w-w'‖ ≤ 2*(|a-a'|+(μ p 1)⁻¹*δ) := by
  have hμ := mu_pos hL one_pos
  have hf := (norm_sub_le_norm_sub_add_norm_sub (FoldExit.F p n 0 w y)
    (FoldExit.F p n' 0 w y') (FoldExit.F p n' 0 w' y')).trans
      (add_le_add hd (fixed_lip hL gp n' hw hw' hy'))
  let B := FoldExit.F p n 0 w y - FoldExit.F p n' 0 w' y'
  have heq : w-w' = flat (a-a') + invLapQ p hL B := by
    unfold B
    rw [map_sub,← flatCLM_apply,map_sub,flatCLM_apply,flatCLM_apply]
    rw [sub_add_sub_comm,← h,← h']
  have hb : ‖w-w'‖ ≤ |a-a'|+(μ p 1)⁻¹*(δ+μ p 1/4*‖w-w'‖) := by
    refine (congrArg norm heq).trans_le ((norm_add_le _ _).trans ?_)
    rw [Spectral.norm_flat]
    exact add_le_add le_rfl (((invLapQ p hL).le_opNorm B).trans
      (mul_le_mul (norm_invLapQ_le hL) hf (norm_nonneg B) (by positivity)))
  rw [mul_add,← mul_assoc,← mul_div_assoc,inv_mul_cancel₀ hμ.ne'] at hb
  linarith only [hb,norm_nonneg (w-w')]

end FoldExit.ReducedError
