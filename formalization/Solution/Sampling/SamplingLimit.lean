module

public import Solution.Sampling.SampleFormula

public section

/-! # Dominated convergence for the signed exit response -/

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

variable {uₙ : ℕ → X} {rₙ : ℕ → ℝ}

lemma Cooling.sample_limit (h : Cooling ip B g a w)
    (hi : ∀ᶠ i in atTop, Cooling ip B g a (uₙ i)) (hw : Tendsto uₙ atTop (𝓝 w))
    (hb : 0 < B.b) (ht : ∀ᶠ i in atTop, 0 < rₙ i) (hr : approaches rₙ lam)
    (hl : allowed lam) :
    Tendsto (fun i => sample g (uₙ i) a (chilled p g a (uₙ i)) (some (rₙ i))) atTop
      (𝓝 (sample g w a (chilled p g a w) lam)) := by
  rw [sample_formula]
  have ht' : Tendsto (fun i =>
      ∫ s in Ici (0:ℝ), Real.exp (-2*s) • chilled p g a (uₙ i) (s/rₙ i)) atTop
      (𝓝 (∫ s in Ici (0:ℝ), Real.exp (-2*s) • observed p g w a lam s)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => Real.exp (-2*x)*ip.R_inc) ?_ ?_ (exp_envelope _) ?_
    · filter_upwards [ht,hi] with i ht' hi'
      exact (hi'.integrable ht').aestronglyMeasurable
    · filter_upwards [ht,hi] with i ht' hi'
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      exact hi'.bound_on ht' hs
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact tendsto_const_nhds.smul (h.observed_limit hi hw hb ht hr hl hs)
  refine (ht'.const_smul (2:ℕ)).congr' ?_
  filter_upwards [ht] with i ht'
  simp only [sample,ht'.ne',ite_false]

theorem Cooling.signal_limit (h : Cooling ip B g a w) (hp : 0 < p.L)
    (hi : ∀ᶠ i in atTop, Cooling ip B g a (uₙ i)) (hw : Tendsto uₙ atTop (𝓝 w))
    (hb : 0 < B.b) (ht : ∀ᶠ i in atTop, 0 < rₙ i) (hr : approaches rₙ lam)
    (hl : allowed lam) :
    Tendsto (fun i => signal hp g a (uₙ i) (some (rₙ i))) atTop
      (𝓝 (signal hp g a w lam)) :=
  ((mix hp 1).continuous.tendsto _).comp (h.sample_limit hi hw hb ht hr hl)

end FoldExit.Sampling
