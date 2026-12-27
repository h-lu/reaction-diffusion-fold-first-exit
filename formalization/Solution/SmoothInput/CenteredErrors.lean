module

public import Solution.SmoothInput.CornerLimits

@[expose] public section

/-! # Centering at the reduced profile along every relative rate -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.SmoothInput
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Sensitivity FoldExit.Sampling FoldExit.Separation
variable {W : Domain ip B m} {J : Upper.Context h} {lam : Option ℝ} {hl : 0 < p.L}
  {z z' : ℕ → X} {uₙ : ℕ → X} {T M E' σ : ℝ} {R : ℕ → X → ℝ → Exit}
variable {U : Set X} {F : ℕ → X → ℝ → Exit}

def centered (hl : 0 < p.L) (B : Box) (m : Family) (a : ℝ) (n : ℕ) (v : X) (t : ℝ) :=
  normalized p n m (flat a,v) t - profile hl B m a v (some (t*μ p n))

lemma fixed_profile (hl : 0 < p.L) (h : Setup ip B m E b θ I) (hr : B.δ < W.radius)
    (hv : (flat a,v) ∈ ball p B) (ht : ∀ᶠ i in atTop, 0 < e i)
    (hs : approaches e lam) (ha : allowed lam) :
    Tendsto (fun i => profile hl B m a v (some (e i))) atTop (𝓝 (profile hl B m a v lam)) :=
  profile_limit hl h hr hv (Eventually.of_forall fun _ => hv) tendsto_const_nhds ht hs ha

lemma fixed_rank_profile (hl : 0 < p.L) (h : Setup ip B m E b θ I) (hr : B.δ < W.radius)
    (hv : (flat a,v) ∈ ball p B) (hn : 0 < n) :
    Tendsto (fun t => profile hl B m a v (some (t*μ p n))) (𝓝[>] 0)
      (𝓝 (profile hl B m a v (some 0))) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro u hu
  obtain ⟨ht,hp⟩ := tendsto_nhdsWithin_iff.mp hu
  have hd : Tendsto (fun i => u i*μ p n) atTop (𝓝 0) := by simpa using ht.mul_const (μ p n)
  exact fixed_profile hl h hr hv (hp.mono fun _ hi => mul_pos hi (mu_pos hl hn)) hd le_rfl

lemma fixed_e_profile (hl : 0 < p.L) (h : Setup ip B m E b θ I) (hr : B.δ < W.radius)
    (hv : (flat a,v) ∈ ball p B) (ht : 0 < t) (hn : Tendsto N atTop atTop) :
    Tendsto (fun i => profile hl B m a v (some (t*μ p (N i)))) atTop
      (𝓝 (profile hl B m a v none)) :=
  fixed_profile hl h hr hv ((hn.eventually (eventually_gt_atTop 0)).mono fun _ hi =>
    mul_pos ht (mu_pos hl hi))
    ((tendsto_const_mul_atTop_of_pos ht).mpr ((Curvature.frequency_limit hl).comp hn)) trivial

variable {A : Airy} {D : ℕ → Input → Exit}

lemma fixed_rank_limit (hex : expansion p B m A D E') (he : 0 < E')
    (hv : (flat a,v) ∈ ball p B) (n : ℕ) :
    Tendsto (normalized p n m (flat a,v)) (𝓝[>] 0) (𝓝 (reducedRatio p n B m (down p v))) :=
  ((actual_limit hex he hv 0).sub (actual_limit hex he hv n)).const_smul (energy p n v)⁻¹

lemma centered_zero (hl : 0 < p.L) (h : Setup ip B m E b θ I) (hr : B.δ < W.radius)
    (hv : (flat a,v) ∈ ball p B) (hex : expansion p B m A D E') (he : 0 < E')
    (hn : 0 < n) :
    Tendsto (centered hl B m a n v) (𝓝[>] 0)
      (𝓝 (reducedRatio p n B m (down p v) - profile hl B m a v (some 0))) :=
  (fixed_rank_limit hex he hv n).sub (fixed_rank_profile hl h hr hv hn)

end FoldExit.SmoothInput
