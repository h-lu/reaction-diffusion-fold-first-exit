module

public import Solution.Incoming.FirstVariation
public import Solution.Incoming.VariationGlobal

public section

/-! # Projected coefficients of the first variation -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {n : ℕ} {g : Chart} {B : Box} {ip : IncomingParams p}
  {D : LagBall ip} {b c σ : ℝ} {z : Contact} {w : X}

lemma proj_G (p : Model) (n : ℕ) (e : ℝ) (u v : X) :
    proj n (G p n e u v) = G p n e u v := by
  rw [G,← projCLM_eq_proj,map_add,projCLM_eq_proj,projCLM_eq_proj,proj_flat,proj_idem]

lemma proj_memory {u : ℝ → X}
    (hi : IntegrableOn (fun t => G p n 0 (u t) w - slow p n g w) (Ici 0)) :
    let I := ∫ t in Ici (0:ℝ), G p n 0 (u t) w - slow p n g w
    proj n I = I := by
  dsimp only
  rw [← projCLM_eq_proj,← ContinuousLinearMap.integral_comp_comm (projCLM n) hi]
  refine integral_congr_ae (Eventually.of_forall ?_)
  intro t
  dsimp only
  rw [map_sub,projCLM_eq_proj,projCLM_eq_proj,slow,proj_G,proj_G]

lemma slow_twice (hL : 0 < p.L) (hc : chartOK p n g B)
    (hon : onLower p n g w) (hp : 0 < g.height w) : ContDiffAt ℝ 2 (slow p n g) w := by
  have hinv := (hc.2.2.2.2.2.2 w hon.1 _ hon.2.1).1
  have hU : ContDiffAt ℝ 5 (fun x : ℝ × X => g.U x.1 x.2) (g.low w,w) := hinv.2.2.2.2.1
  have hd : ContDiffAt ℝ 2 g.lower w :=
    ContDiffAt.comp (f := fun y : X => (g.low y,y)) w (hU.of_le (by norm_num))
      (((hon.2.2.2.2.2.2 hp).2.1).prodMk contDiffAt_id)
  have hG := (contDiffAt_G hL n hinv.2.2.2.1).of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)
  exact ContDiffAt.comp (f := fun x : X => ((0:ℝ),g.lower x,x)) w hG
    ((contDiffAt_const (c := (0:ℝ))).prodMk (hd.prodMk contDiffAt_id))

lemma proj_slow_deriv (hL : 0 < p.L) (hc : chartOK p n g B)
    (hon : onLower p n g w) (hp : 0 < g.height w) (x : X) :
    proj n (fderiv ℝ (slow p n g) w x) = fderiv ℝ (slow p n g) w x := by
  have hd := ((slow_twice hL hc hon hp).differentiableAt (by norm_num)).hasFDerivAt
  have heq : projCLM n ∘ slow p n g = slow p n g := by
    ext y j
    simp only [Function.comp_apply,projCLM_eq_proj,slow,proj_G]
  have hd' := (projCLM n).hasFDerivAt.comp w hd
  rw [heq] at hd'
  rw [← projCLM_eq_proj]
  exact congrArg (fun L : X →L[ℝ] X => L x) (hd'.unique hd)

lemma proj_incomingK (fc : FoldChartParams p) (n : ℕ)
    (hs : safe p 0 ((buildChart fc n).lower w) w) :
    proj n (incomingK fc n w) = incomingK fc n w := by
  unfold incomingK
  dsimp only
  rw [← projCLM_eq_proj,map_add,projCLM_eq_proj,projCLM_eq_proj,
    fderiv_G_u fc.fb.hL n hs,G₁,deriv_G_e fc.fb.hL n hs,proj_idem,proj_idem]

lemma ReducedWindow.variation (h : ReducedWindow ip D n b c σ z w)
    (hc : chartOK p n (buildChart ip.rp.fc n) B)
    (hK : ContinuousOn (fun t => incomingK ip.rp.fc n (z.path t)) (Ico 0 z.T))
    {I : X} (hI : proj n I = I) :
    let g := buildChart ip.rp.fc n
    ∃ P : ℝ → X, mild p n 1 0 (Ico 0 z.T) I
      (fun t => fderiv ℝ (slow p n g) (z.path t) (P t) + incomingK ip.rp.fc n (z.path t)) P := by
  intro g
  have hA : ContinuousOn (fun t => fderiv ℝ (slow p n g) (z.path t)) (Ico 0 z.T) := by
    intro t ht
    have hon := h.red.2.2.1 t (Ico_subset_Icc_self ht)
    have hd := slow_twice ip.rp.fc.fb.hL hc hon (h.red.2.2.2.2.1 t ht)
    have hcd := (hd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousAt
    exact hcd.comp_continuousWithinAt ((h.red.2.1.2.1.mono Ico_subset_Icc_self) t ht)
  refine variation_open p n h.red.1 hI hA hK ?_
  intro t ht y
  have hon := h.red.2.2.1 t (Ico_subset_Icc_self ht)
  have hs := (hc.2.2.2.2.2.2 _ hon.1 _ hon.2.1).1.2.2.2.1
  rw [← projCLM_eq_proj,map_add,projCLM_eq_proj,projCLM_eq_proj,
    proj_slow_deriv ip.rp.fc.fb.hL hc hon (h.red.2.2.2.2.1 t ht),
    proj_incomingK ip.rp.fc n hs]

end FoldExit.Incoming
