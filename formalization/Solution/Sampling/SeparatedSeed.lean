module

public import Solution.Sampling.ResponseProfile

public section

/-! # A polynomial starting point within an arbitrary tolerance -/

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

open FoldExit.Separation

lemma direction_limit (hl : 0 < p.L) (a b : ℝ) (h : ContinuousAt g.lower (flat b)) :
    Tendsto (fun t => contrast hl g a (along b (axis 1) t)) (𝓝[≠] 0)
      (𝓝 (contrast hl g a (flat b))) := by
  have hc : Continuous (along b (axis 1)) := by
    unfold Curvature.along
    simp only [← QCLM_eq_Q]
    fun_prop
  have ht := hc.tendsto 0
  rw [Curvature.along_zero] at ht
  exact (contrast_continuous hl a h).tendsto.comp (ht.mono_left nhdsWithin_le_nhds)

lemma flat_distance (a b : ℝ) : ‖flat a-flat b‖ = |a-b| := by
  rw [show flat a-flat b = flat (a-b) from (map_sub Spectral.flatCLM a b).symm,
    Spectral.norm_flat]

theorem separated_seed (ha : admissible p) (hp : p.H = 0) (J : Upper.Context H)
    (hr : B.δ < W.radius) (hne : a ≠ center p B.b) (ha' : |a-center p B.b| < B.r) (hδ : 0 < δ) :
    ∃ v : X, finiteInput (flat a,v) ∧ interiorData p B (flat a,v) ∧
      ‖v-flat B.b‖ < δ ∧ separated ha.1 B m a v := by
  obtain ⟨hc,he⟩ := Memory.lower_at_flat J.box.layer
  have hl := distinct_ray ha H hr J.fast.le J.slow one_pos
    (quadratic_weight ha.1 hp ip B m one_pos).ne'
    (direction_limit ha.1 a B.b hc) (contrast_flat ha.1 he hne)
  have hv : ∀ᶠ t in 𝓝[≠] (0:ℝ), ‖t • elevated p 1‖ < min B.δ δ :=
    ((ray_limit (elevated p 1)).norm.eventually (gt_mem_nhds (by
      rw [norm_zero]; exact lt_min J.slow hδ))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,ht'⟩ := (hl.and hv).exists
  let v := flat B.b+t • elevated p 1
  have hs : ‖v-flat B.b‖ < min B.δ δ := by
    rw [show v-flat B.b = t • elevated p 1 by unfold v; abel]
    exact ht'
  have hv : ∀ k, v k = flat B.b k + t*(q p 1 ^ (((p.h:ℝ)-1)/2)*axis 1 k) := fun k => rfl
  refine ⟨v,⟨2,?_⟩,⟨?_,?_,(lt_min_iff.mp hs).1⟩,(lt_min_iff.mp hs).2,?_⟩
  · intro k hk
    simp [flat_apply,hv,axis_apply,show k ≠ 0 by omega,show k ≠ 1 by omega]
  · change v 0 = B.b
    simp [hv,flat_apply,axis_apply]
  · exact (flat_distance _ _).trans_lt ha'
  have hd : down p v = along B.b (axis 1) t := entry_down H.hh one_pos B.b t
  rw [separated,hd]
  exact ht

end FoldExit.Sampling
