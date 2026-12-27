module

public import Solution.SmoothGraph.ChartVariations

public section

/-! # Sobolev estimates for both reactions differentiated in the fast field -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.CoeffError
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.Recovery
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t : ℝ} {x : Input} {w y v u : X} {z z' : Contact}

lemma derivative_product (hL : 0 < p.L) {φ : Reaction} (hφ : regularOn φ R)
    (h : Range p R C 0 w y) (v : X) :
    bundle (analysis p fun x => φ (value p w x,value p y x,0) * value p v x) =
      specMul p (react p φ 0 w y) v := by
  let U := specMul p (react p φ 0 w y) v
  have he : (analysis p fun x => φ (value p w x,value p y x,0) * value p v x) = (U : ℕ → ℝ) := by
    funext j
    unfold U
    rw [← analysis_mul_eq_specMul hL]
    unfold analysis
    congr 1
    congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith only [hL])] at hx
    dsimp only
    rw [react_value hL hφ h hx]
  rw [he]
  ext j
  exact bundle_apply_of_mem U.property j

lemma linear_reactions (hR : Region ip R) (j : ℕ) (ha : 0 ≤ A) :
    ∃ L > (0:ℝ), ∀ n, ∀ {w y v : X} {K : ℝ}, safe p 0 w y →
      Range p R ip.R_inc 0 w y → Fields p j w y A → Sob p j v K →
      Fields p j (fderiv ℝ (fun u => F p n 0 u y) w v)
        (fderiv ℝ (fun u => G p n 0 u y) w v) (L*K) := by
  have hL := ip.rp.fc.fb.hL
  obtain ⟨a,ha',hf⟩ := tame_reaction hL (hR.fast.partial (1,0,0)) j ip.hR_inc_pos.le hR.cover
  obtain ⟨b,hb,hg⟩ := tame_reaction hL (hR.slow.partial (1,0,0)) j ip.hR_inc_pos.le hR.cover
  have hp := prodCost_nn p j
  refine ⟨1+2*prodCost p j*(max a b*(1+A)),by positivity,?_⟩
  intro n w y v K hs h hu hv
  rw [fderiv_F_u hL n hs,fderiv_G_u hL n hs]
  change Fields p j
    (proj n (bundle (analysis p fun x => dx p.f (value p w x,value p y x,0)*value p v x)))
    (proj n (Q (bundle (analysis p fun x => dx p.g (value p w x,value p y x,0)*value p v x)))) _
  rw [derivative_product hL (hR.fast.partial _) h,derivative_product hL (hR.slow.partial _) h]
  have hm := hv.nn
  have h₁ := hf h.small h.fast h.slow hu.fast hu.slow
  have h₂ := hg h.small h.fast h.slow hu.fast hu.slow
  refine ⟨(sob_proj (sob_product hL h₁ hv) n).mono ?_,
    (sob_proj (sob_Q (sob_product hL h₂ hv)) n).mono ?_⟩
  · apply mul_le_mul_of_nonneg_right _ hm
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    gcongr
    exact le_max_left _ _
  · apply mul_le_mul_of_nonneg_right _ hm
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    gcongr
    exact le_max_right _ _

end FoldExit.CoeffError
