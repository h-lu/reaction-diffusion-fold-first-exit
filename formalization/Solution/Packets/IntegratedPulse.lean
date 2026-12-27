module

public import Solution.Packets.WeakMixing

public section

/-! # Integration with a moving background, including both endpoint samples -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Packets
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
open FoldExit.SmoothInput
variable {D₁ : Box} {τ : ℕ → ℝ}
open FoldExit.Homogeneous FoldExit.Dual
variable {A D L : ℝ} {f f' : ℝ → X} {ι : Type} {l₀ : Filter ι}
open MeasureTheory
variable {G : Chart} {V : ℕ → ℝ → X} {F : ℝ → X}

lemma weighted_continuous (hl : 0 < p.L) (n j : ℕ) (hf : ContinuousOn F (Ici 0)) :
    ContinuousOn (fun s => weighted p n j s (F s)) (Ici 0) := by
  have hsq := square_continuous hl n j
  simp only [weighted,← QCLM_eq_Q,← mulXCLM_apply p hl]
  fun_prop

lemma integrated_limit (hl : 0 < p.L) (hj : 0 < j) (hn : Tendsto N atTop atTop)
    (hv : ∀ᶠ i in atTop, ContinuousOn (V i) (Ici 0) ∧ ∀ s ≥ 0, ‖V i s‖ ≤ A)
    (ht : ∀ s > 0, Tendsto (fun i => V i s) atTop (𝓝 (F s)))
    (hi : IntegrableOn (fun s => Real.exp (-2*s) • F s) (Ici 0)) :
    Tendsto (fun i => (2:ℕ) • ∫ s in Ici (0:ℝ), weighted p (N i) j s (V i s)) atTop
      (𝓝 (lower p 2 (mix hl j ((2:ℕ) • ∫ s in Ici (0:ℝ), Real.exp (-2*s) • F s)))) := by
  let L := (lower p 2).comp (mix hl j)
  have hlim : Tendsto (fun i => ∫ s in Ici (0:ℝ), weighted p (N i) j s (V i s)) atTop
      (𝓝 (∫ s in Ici (0:ℝ), L (Real.exp (-2*s) • F s))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => Real.exp (-2*s)*(4*cost p 0*A)) ?_ ?_ (exp_envelope _) ?_
    · exact hv.mono fun i h => (weighted_continuous hl _ _ h.1).aestronglyMeasurable measurableSet_Ici
    · filter_upwards [hv,hn.eventually (eventually_gt_atTop 0)] with i h hN
      exact (ae_restrict_mem measurableSet_Ici).mono fun s hs =>
        weighted_bound hl hN hj hs (h.2 s hs)
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs => weighted_limit hl hj hn (ht s hs) s
  rw [L.integral_comp_comm hi] at hlim
  rw [map_nsmul,map_nsmul]
  exact hlim.const_smul (2:ℕ)

lemma observed_integrable (hc : Cooling ip B G a w) (ha : allowed lam) :
    IntegrableOn (fun s => Real.exp (-2*s) • observed p G w a lam s) (Ici 0) := by
  have hi : IntegrableOn (fun s : ℝ => Real.exp (-2*s)) (Ici 0) := by
    simpa using exp_envelope 1
  cases lam with
  | none => exact hi.smul_const _
  | some t =>
    change 0 ≤ t at ha
    by_cases ht : t = 0
    · simp only [observed,ht,ite_true]
      exact hi.smul_const _
    simpa only [observed,ht,ite_false] using hc.integrable (lt_of_le_of_ne ha (Ne.symm ht))

lemma sample_pulse (hl : 0 < p.L) (hc : Cooling ip B G a w) (ha : allowed lam)
    (hn : Tendsto N atTop atTop)
    (hv : ∀ᶠ i in atTop, ContinuousOn (V i) (Ici 0) ∧ ∀ s ≥ 0, ‖V i s‖ ≤ A)
    (ht : ∀ s > 0, Tendsto (fun i => V i s) atTop (𝓝 (observed p G w a lam s))) :
    Tendsto (fun i => (2:ℕ) • ∫ s in Ici (0:ℝ), weighted p (N i) 1 s (V i s)) atTop
      (𝓝 (lower p 2 (Sampling.signal hl G a w lam))) := by
  rw [Sampling.signal,sample_formula]
  exact integrated_limit hl one_pos hn hv ht (observed_integrable hc ha)

end FoldExit.Packets
