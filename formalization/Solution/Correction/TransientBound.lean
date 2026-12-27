module

public import Solution.Correction.TransientWeight

public section

/-! # Uniform absorption over negative norms and finite positive lifts -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Correction
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}

lemma lifted_decay {ι : Type} (H : ι → X →L[ℝ] X)
    (hp : ∀ i, ∀ w : X, proj n w = w → proj n (H i w) = H i w)
    (hq : ∀ i, ∀ t ≥ (0:ℝ), ∀ w, H i (heat p t w) = heat p t (H i w))
    (hγ : 0 < γ) (ha : 0 ≤ A) (hc : 0 ≤ C) (hm : mild p n 1 0 (Icc 0 T) w V U)
    (hv : ContinuousOn V (Icc 0 T)) (hw : ∀ i, ‖H i w‖ ≤ C)
    (hu : ∃ M ≥ (0:ℝ), ∀ t ∈ Icc 0 T, ∀ i, ‖H i (U t)‖ ≤ M)
    (he : ∀ t ∈ Icc 0 T, ∀ D ≥ (0:ℝ), (∀ i, ‖H i (U t)‖ ≤ fall γ t*D) →
      ∀ i, ‖H i (V t-(-γ) • U t)‖ ≤ fall γ t*(A+γ/4*D)) :
    ∀ t ∈ Icc 0 T, ∀ i, ‖H i (U t)‖ ≤ fall γ t*(2*(C+2/γ*A)) := by
  apply half_improvement (P := fun D => ∀ t ∈ Icc 0 T, ∀ i, ‖H i (U t)‖ ≤ fall γ t*D)
  · obtain ⟨M,hM,h⟩ := hu
    have ht := fall_pos γ T
    refine ⟨M/fall γ T,by positivity,fun t hs i => (h t hs i).trans ?_⟩
    exact le_trans (by field_simp; exact le_rfl : M ≤ fall γ T*(M/fall γ T))
      (mul_le_mul_of_nonneg_right (fall_mono hγ hs.2) (by positivity))
  · positivity
  · intro D hd hh t ht i
    have hi := map_mild (H := H i) zero_le_one hm (hp i) (hq i)
    refine (shifted_decay hγ (show 0 ≤ A+γ/4*D by positivity) hi
      ((H i).continuous.comp_continuousOn hv) ?_ ht).trans ?_
    · intro s hs
      simpa only [map_sub,map_smul] using he s hs _ hd (hh s hs) i
    refine mul_le_mul_of_nonneg_left ?_ (fall_pos γ t).le
    rw [mul_add (2/γ),← mul_assoc _ (γ/4),show 2/γ*(γ/4) = 1/2 by field_simp; norm_num]
    linarith only [hw i]
  intro D hh t ht i
  by_contra! hn
  have hf := fall_pos γ t
  obtain ⟨d,h₁,h₂⟩ := hh _ (div_pos (sub_pos.mpr hn) hf)
  have h₃ := mul_lt_mul_of_pos_left h₂ hf
  rw [mul_add,mul_div_cancel₀ _ hf.ne'] at h₃
  linarith only [h₃,h₁ t ht i]

lemma strong_decay (hγ : 0 < γ) (hm : mild p n 1 0 (Icc 0 T) w V U)
    (hv : ContinuousOn V (Icc 0 T)) (hw : Sob p k w C)
    (hu : ∀ t ∈ Icc 0 T, Sob p k (U t) C)
    (he : ∀ t ∈ Icc 0 T, ∀ D, Sob p k (U t) D → Sob p k (V t-(-γ) • U t) (γ/4*D))
    (ht : t ∈ Icc 0 T) : Sob p k (U t) (fall γ t*(2*C)) := by
  have hh := lifted_decay (fun i => lift p i k)
    (n := n) (fun i y hy => by rw [← lift_proj,hy])
    (fun i _ ht => lift_heat p i k ht) hγ (le_refl (0:ℝ)) hw.nn hm hv (lift_bound hw)
    ⟨C,hw.nn,fun t ht => lift_bound (hu t ht)⟩
  simp only [mul_zero,add_zero,zero_add] at hh
  apply of_lift
  refine hh ?_ t ht
  intro s hs D _ hd i
  have hz := lift_bound (he _ hs _ (of_lift hd)) i
  exact hz.trans_eq (by ring)

end FoldExit.Correction
