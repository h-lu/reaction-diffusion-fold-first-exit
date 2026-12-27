module

public import Solution.Analytic.ArcJets
public import Solution.Inner.FoldGap

public section

/-! # The speed signs on the side opposite to the slow motion -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Analytic
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
variable {p : Model} {n k j l : ℕ} {r t s a b c R M A C L K : ℝ} {u v w y : X}
variable {g : Chart} {gp : GraphParams p} {fc : FoldChartParams p} {B : Box}
  {α β D Y : ℝ} {f d : ℝ → X} {o : ℝ → ℝ}
variable {hL : 0 < p.L}
variable {δ m : ℝ}
open FoldExit.Inner FoldExit.SmoothGraph
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {F₀ : ℕ → ℝ × X → H} {x y' : ℝ × X} {z : Contact} {ε ρ : ℝ}

lemma slow_step (h : ∀ y ∈ histSet gp,
    JetBound 4 (extended hL gp n) y C) (hy : (a,v) ∈ histSet gp)
    (hy' : (a,v+s • (-w)) ∈ histSet gp) (hw : ‖w‖ ≤ D)
    : |extended hL gp n (a,v+s • (-w))-extended hL gp n (a,v)+s*fderiv ℝ (extended hL gp n) (a,v) (0,w)| ≤
      C*D^2*s^2 := by
  have hd : ‖-((0:ℝ),w)‖ ≤ D := by simpa [Prod.norm_def] using hw
  have hi : (a,v)+s • (-((0:ℝ),w)) = (a,v+s • (-w)) := by ext <;> simp
  have ht := directional_error h (by decide : 2 ≤ 4) (zero_le_one.trans (h _ hy).one)
    hy (hi.symm ▸ hy') hd
  rw [hi,map_neg,Real.norm_eq_abs,smul_eq_mul,mul_neg,sub_neg_eq_add] at ht
  exact ht

lemma left_sign (h : ∀ y ∈ histSet gp, JetBound 4 (extended hL gp 0) y C)
    (hx : (a,v) ∈ Inner.domain gp) (hy : (a,v+s • (-w)) ∈ Inner.domain gp)
    (hw : ‖w‖ ≤ D) (hs : 0 ≤ s) (hc : C*D^2*s ≤ 3/8)
    (hz : velocity hL gp 0 v a = 0)
    (hv : 3/8 ≤ fderiv ℝ (extended hL gp 0) (a,v) (0,w)) :
    velocity hL gp 0 (v+s • (-w)) a ≤ 0 := by
  have hb := slow_step h (domain_hist hx) (domain_hist hy) hw
  have e₁ : extended hL gp 0 (a,v) = 0 := (extended_eq hL 0 hx).eq_of_nhds.trans hz
  have e₂ : velocity hL gp 0 (v+s • (-w)) a = extended hL gp 0 (a,v+s • (-w)) :=
    (extended_eq hL 0 hy).eq_of_nhds.symm
  rw [e₂]
  rw [e₁] at hb
  linarith only [(abs_le.mp hb).2,mul_le_mul_of_nonneg_left (hc.trans hv) hs]

lemma right_sign (h : ∀ y ∈ histSet gp, JetBound 4 (extended hL gp 0) y C)
    (hx : (a,v) ∈ Inner.domain gp) (hy : (a,v+s • (-w)) ∈ Inner.domain gp)
    (hw : ‖w‖ ≤ D) (hs : 0 ≤ s) (hc : C*(s*D) ≤ velocity hL gp 0 v a) :
    0 ≤ velocity hL gp 0 (v+s • (-w)) a := by
  have hv : Convex ℝ (histSet gp) := convex_univ.prod (convex_ball 0 _)
  have hb := JetBound.lipschitz hv h (by decide) (domain_hist hy) (domain_hist hx)
  have hd : ‖((a,v) : ℝ × X) - (a,v+s • (-w))‖ ≤ s*D := by
    rw [norm_sub_rev,Prod.norm_def]
    simpa [norm_smul,abs_of_nonneg hs] using And.intro
      (mul_nonneg hs ((norm_nonneg _).trans hw)) (mul_le_mul_of_nonneg_left hw hs)
  rw [(extended_eq hL 0 hx).eq_of_nhds,(extended_eq hL 0 hy).eq_of_nhds,Real.norm_eq_abs] at hb
  have ht : velocity hL gp 0 v a - velocity hL gp 0 (v+s • (-w)) a ≤ _ :=
    (le_abs_self _).trans (hb.trans
      (mul_le_mul_of_nonneg_left hd (zero_le_one.trans (h _ (domain_hist hy)).one)))
  linarith only [ht,hc]

end FoldExit.Analytic
