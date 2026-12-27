module

public import Solution.SmoothInput.PairReference

@[expose] public section

/-! # Sequential tests for the two-mode variation at zero and positive parameter -/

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
variable {A : Airy} {D : ℕ → Input → Exit} {Y : ℝ} {r₁ r₂ : Run}
variable {H₀ : ℕ} {P : ℝ → Exit}

structure ResponseLaw (hl : 0 < p.L) (B : Box) (m : Family) (a E : ℝ)
    (H : ℕ) (v : X) (P : ℝ → Exit) : Prop where
  zero : ∀ (N : ℕ → ℕ) (e : ℕ → ℝ), Tendsto N atTop atTop → Tendsto e atTop (𝓝[>] 0) →
    ∀ lam, allowed lam → approaches (fun i => e i*μ p (N i)) lam →
    Tendsto (fun i => added p m a H (N i) v (e i)) atTop (𝓝 (profile hl B m a v lam))
  positive : ∀ t ∈ Ioc 0 E, ∀ (N : ℕ → ℕ) (e : ℕ → ℝ), Tendsto N atTop atTop →
    (∀ᶠ i in atTop, e i ∈ Ioo 0 E) → Tendsto e atTop (𝓝 t) →
    Tendsto (fun i => added p m a H (N i) v (e i)) atTop (𝓝 (P t))

def limitError (hl : 0 < p.L) (B : Box) (m : Family) (a : ℝ) (v : X) (P : ℝ → Exit) (t : ℝ) :=
  if t = 0 then 0 else P t - profile hl B m a v none

lemma positive_rates (hl : 0 < p.L) (hn : Tendsto N atTop atTop)
    (he : Tendsto e atTop (𝓝[>] 0)) :
    ∀ᶠ i in atTop, 0 < e i * μ p (N i) := by
  filter_upwards [(tendsto_nhdsWithin_iff.mp he).2,hn.eventually (eventually_gt_atTop 0)]
    with i hi hN
  exact mul_pos hi (mu_pos hl hN)

lemma ResponseLaw.corner (A : ResponseLaw hl B m a E' H v P)
    (h : Setup ip B m E b θ I) (hr : B.δ < W.radius) (hv : (flat a,v) ∈ ball p B) :
    atCorner (fun n => reference hl B m a H n v) := by
  rw [corner_iff]
  intro N e hn he
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  have hp := positive_rates hl (hn.comp hφ) (he.comp hφ)
  obtain ⟨ψ,hψ,lam,ha,hlam⟩ := extended_subsequence (hp.mono fun _ hi => hi.le)
  have ht := A.zero _ _ ((hn.comp hφ).comp hψ) ((he.comp hφ).comp hψ) lam ha hlam
  have hs := fixed_profile hl h hr hv (hψ.eventually hp) hlam ha
  refine ⟨ψ,?_⟩
  have hy := ht.sub hs
  rw [sub_self] at hy
  exact hy

lemma ResponseLaw.along (A : ResponseLaw hl B m a E' H v P)
    (h : Setup ip B m E b θ I) (hr : B.δ < W.radius) (hv : (flat a,v) ∈ ball p B)
    (ht : t ∈ Icc 0 E') (hn : Tendsto N atTop atTop) (hi : ∀ᶠ i in atTop, e i ∈ Ioo 0 E')
    (he : Tendsto e atTop (𝓝 t)) :
    Tendsto (fun i => reference hl B m a H (N i) v (e i)) atTop
      (𝓝 (limitError hl B m a v P t)) := by
  unfold limitError
  split
  · subst t
    exact corner_iff.mp (A.corner h hr hv) N e hn
      (tendsto_nhdsWithin_iff.mpr ⟨he,hi.mono fun _ h' => h'.1⟩)
  next ht' =>
    have hp := lt_of_le_of_ne ht.1 (Ne.symm ht')
    have ht₁ : Tendsto (fun i => e i * μ p (N i)) atTop atTop :=
      he.pos_mul_atTop hp ((Curvature.frequency_limit hl).comp hn)
    have ht₂ := ht₁.eventually (eventually_gt_atTop 0)
    exact (A.positive t ⟨hp,ht.2⟩ N e hn hi he).sub (fixed_profile hl h hr hv ht₂ ht₁ trivial)

end FoldExit.SmoothInput
