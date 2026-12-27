module

public import Solution.Sampling.SamplingLimit

@[expose] public section

/-! # Simultaneous nonvanishing in a time and a slow component -/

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

def distinct (j : ℕ) (u : Exit) : Prop := u.1 ≠ 0 ∧ u.2.1 j ≠ 0

lemma distinct_persists {u : ι → Exit} {u₀ : Exit} (h : distinct j u₀)
    (ht : Tendsto u l (𝓝 u₀)) : ∀ᶠ i in l, distinct j (u i) := by
  have ht' : Tendsto (fun i => (u i).2.1 j) l (𝓝 (u₀.2.1 j)) :=
    ((coordCLM j).continuous.tendsto _).comp ht.snd_nhds.fst_nhds
  exact (ht.fst_nhds.eventually (eventually_ne_nhds h.1)).and
    (ht'.eventually (eventually_ne_nhds h.2))

lemma distinct_ray (ha : admissible p) (H : Setup ip B m E b θ I)
    (hr : B.δ < W.radius) (hr' : 0 ≤ B.r) (hd : 0 < B.δ) (hj : 0 < j)
    (hκ : weightAt ip B m j ≠ 0) (hv : Tendsto Y (𝓝[≠] 0) (𝓝 y)) (hy : y j ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), distinct j (derivative B m (along B.b (axis j) t) (Y t)) := by
  have h₁ := axis_slope_limit ha H hr hj hr' hd hv
  have h₂ := response_ray H hr hj hr' hd hv
  have h₃ : Tendsto (fun t => (derivative B m (along B.b (axis j) t) (Y t)).2.1 j)
      (𝓝[≠] (0:ℝ)) (𝓝 ((derivative B m (flat B.b) y).2.1 j)) :=
    ((coordCLM j).continuous.tendsto _).comp h₂.snd_nhds.fst_nhds
  rw [central_response ha W y hj] at h₃
  have ht : -(2*weightAt ip B m j)*y j/q p j ≠ 0 :=
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hκ)) hy) (q_pos _ _).ne'
  have hs := mul_ne_zero (gain_pos ip B m j).ne' hy
  filter_upwards [h₁.eventually (eventually_ne_nhds ht),h₃.eventually (eventually_ne_nhds hs)]
    with t ht' hs'
  exact ⟨right_ne_zero_of_mul ht',hs'⟩

def contrast (hl : 0 < p.L) (g : Chart) (a : ℝ) (w : X) :=
  mix hl 1 (g.lower w) - mix hl 1 (flat a)

lemma contrast_continuous (hl : 0 < p.L) (a : ℝ) (h : ContinuousAt g.lower w) :
    ContinuousAt (contrast hl g a) w :=
  (((mix hl 1).continuous.continuousAt).comp h).sub continuousAt_const

lemma contrast_flat (hl : 0 < p.L) (he : g.lower (flat b) = flat (center p b))
    (ha : a ≠ center p b) : contrast hl g a (flat b) 1 ≠ 0 := by
  rw [contrast,he,mix_flat hl one_pos,mix_flat hl one_pos,← sub_smul,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,axis_apply,ite_eq_left rfl,mul_one,← sub_mul]
  exact mul_ne_zero (sub_ne_zero.mpr ha.symm) (factor_pos _ _).ne'

end FoldExit.Sampling
