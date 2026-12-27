module

public import Solution.SmoothGraph.EndpointValue

public section

/-! # Uniform composition bounds throughout the support of the cutoff -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.SmoothGraph
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails MeasureTheory
variable {p : Model} {k i j n N l : ℕ} {d s t T C L A K M R e a η : ℝ}
    {w y v : X} {gp : GraphParams p}
open scoped BoundedContinuousFunction

lemma stretch_eq (p : Model) (w y : X) :
    react p (stretch p) 0 w ((4:ℝ) • y) = react p p.f 0 w y := by
  unfold react pointwise
  congr 2
  funext x
  simp only [stretch,value_smul]
  ring_nf

lemma cutoff_spatial (hL : 0 < p.L) (gp : GraphParams p) (k : ℕ) (A : ℝ) (ha : 0 ≤ A) :
    ∃ M ≥ (1:ℝ), ∀ {w v : X}, ‖v‖ ≤ gp.R_g/2 → Sob p k v A →
      (‖w‖ ≤ 2*gp.R_g → Sob p k w A) →
      ∀ n, Sob p k (cutoffNonlin p gp.R_g n (w,v)) M := by
  obtain ⟨M,hM,h⟩ := composition_scale hL (stretch_regular hL gp) k (4*A)
  refine ⟨M+A,by linarith only [ha,hM],?_⟩
  intro w v hv hv' hw n
  have hr := gp.hR_pos
  by_cases hh : 2 * gp.R_g ≤ ‖w‖
  · simp only [cutoffNonlin,cutoffX_eq_zero_of_ge hr hh,zero_smul]
    exact of_lift (by intro N; rw [map_zero,norm_zero]; linarith only [ha,hM])
  have hw' := hw (le_of_not_ge hh)
  have he : ∀ N, inDomain (value p (proj N w)) (value p (proj N ((4:ℝ) • v)))
      0 (‖endEval p hL‖ * (2 * gp.R_g)) := by
    intro N x
    rw [domain,Metric.mem_closedBall,dist_zero_right,arg,Prod.norm_def,Prod.norm_def,
      Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_zero]
    have h₁ := fun (u : X) (hu : ‖u‖ ≤ 2*gp.R_g) => (end_bound hL (proj N u) x).trans
      (mul_le_mul_of_nonneg_left ((norm_proj_le _ _).trans hu) (norm_nonneg _))
    refine max_le (h₁ w (le_of_not_ge hh)) (max_le (h₁ _ ?_) (by positivity))
    rw [norm_smul,Real.norm_of_nonneg (show (0:ℝ) ≤ 4 by norm_num)]
    linarith only [hv]
  have h₁ : Sob p k w (4*A*1^k) := hw'.mono (by rw [one_pow,mul_one]; linarith only [ha])
  have h₂ : Sob p k ((4:ℝ) • v) (4*A*1^k) := by
    simpa using sob_smul hv' 4
  have h₃ := h he le_rfl (hw'.norm.trans (by linarith only [ha]))
    (by simpa using h₂.norm) h₁ h₂
  rw [stretch_eq,one_pow,mul_one] at h₃
  have hs := (gp.hsafe w v (by linarith only [hh,hr]) (by linarith only [hv,hr])).1
  simp only [cutoffNonlin,rawNonlin_eq_F0_add hL hs,F,proj_zero]
  exact (sob_smul (sob_proj (sob_add h₃ hv') n) _).mono
    (mul_le_of_le_one_left (by linarith only [ha,hM]) (by
      rw [abs_of_nonneg (cutoffX_nonneg _ _)]
      exact cutoffX_le_one _ _))

end FoldExit.SmoothGraph
