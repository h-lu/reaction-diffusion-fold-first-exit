module

public import Solution.Sampling.CoolingPath

public section

/-! # Moving times for a varying slow background -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Sampling
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation MeasureTheory
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family}
  {w w' v v' u u' y ξ η : X} {g : Chart} {z z' : Contact}
  {T S t s c b σ r δ d K L A C M E a ε : ℝ} {n j k : ℕ}
  {f f' U V Z : ℝ → X} {G : ℝ → X →L[ℝ] X} {D : LagBall ip}
  {ι : Type} {l : Filter ι}
open FoldExit.Sensitivity FoldExit.Correction
variable {W : Domain ip B m}
open FoldExit.Tails
open FoldExit.Homogeneous
variable {φ : Reaction} {h : State} {Y Z₁ Z₂ : ℝ → X}
variable {θ : ℝ} {I : Leakage.Branch} {H : Setup ip B m E b θ I}
open FoldExit.Curvature
variable {lam : Option ℝ} {x : Input}
variable {ws : ι → X} {τ : ι → ℝ}

lemma Cooling.stability (h : Cooling ip B g a w) (h' : Cooling ip B g a w')
    (hs : 0 ≤ s) (hst : s ≤ T) :
    ‖chilled p g a w s - chilled p g a w' s‖ ≤
      Real.exp (ip.L_F_e*T) * (T*(ip.L_F_e*‖w-w'‖)) := by
  have hl := one_pos.trans_le ip.hL_F_e_ge
  have hm := h.path.1
  have hm' := h'.path.1
  simp only [proj_zero] at hm hm'
  refine mild_stability (hs.trans hst) hl (mul_nonneg hl.le (norm_nonneg _))
    (mild_mono hm Icc_subset_Ici_self) (mild_mono hm' Icc_subset_Ici_self)
    ?_ s ⟨hs,hst⟩
  intro r hr
  refine (ip.hF_lip 0 0 ⟨le_rfl,ip.he_safe_pos.le⟩ _ _ _ _
    (h.bound r hr.1) h.size (h'.bound r hr.1) h'.size).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_left (norm_nonneg _))
    (le_add_of_nonneg_right (norm_nonneg _))) hl.le

lemma Cooling.finite_limit (h : Cooling ip B g a w)
    (hi : ∀ᶠ i in l, Cooling ip B g a (ws i)) (hw : Tendsto ws l (𝓝 w))
    (hs : ∀ᶠ i in l, 0 ≤ τ i) (ht : 0 ≤ t) (hτ : Tendsto τ l (𝓝 t)) :
    Tendsto (fun i => chilled p g a (ws i) (τ i)) l (𝓝 (chilled p g a w t)) := by
  have hc := (h.continuous t ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hτ,hs⟩)
  have he : Tendsto (fun i => Real.exp (ip.L_F_e*(t+1))*((t+1)*(ip.L_F_e*‖ws i-w‖))) l (𝓝 0) := by
    have hn : Tendsto (fun i => ‖ws i-w‖) l (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hw
    simpa using ((hn.const_mul ip.L_F_e).const_mul (t+1)).const_mul (Real.exp (ip.L_F_e*(t+1)))
  have hd : Tendsto (fun i => chilled p g a (ws i) (τ i) - chilled p g a w (τ i)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
    filter_upwards [hi,hs,hτ.eventually_le_const (show t < t+1 by linarith)] with i hi' hs' ht'
    exact hi'.stability h hs' ht'
  simpa [Function.comp_def] using hd.add hc

lemma Cooling.infinite_limit (h : Cooling ip B g a w)
    (hi : ∀ᶠ i in l, Cooling ip B g a (ws i)) (hw : Tendsto ws l (𝓝 w))
    (hb : 0 < B.b) (hτ : Tendsto τ l atTop) :
    Tendsto (fun i => chilled p g a (ws i) (τ i)) l (𝓝 (g.lower w)) := by
  have he := (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos (Real.sqrt_pos.mpr hb))).mpr hτ
  have hd : Tendsto (fun i => chilled p g a (ws i) (τ i)-g.lower (ws i)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hr : Tendsto (fun i => Real.exp (-Real.sqrt B.b*τ i)*(B.ρ/4)) l (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp he).mul_const (B.ρ/4)
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((hi.and (hτ.eventually (eventually_ge_atTop 0))).mono fun _ hi' =>
        hi'.1.rate _ hi'.2) hr
  simpa [Function.comp_def] using hd.add (h.regular.tendsto.comp hw)

end FoldExit.Sampling
