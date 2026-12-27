module

public import Solution.Packets.IntegratedPulse

public section

/-! # Strong convergence from a lowered limit and uniform spatial bounds -/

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

lemma lower_self (p : Model) (k : ℕ) (u v : X) :
    inner ℝ (lower p k u) v = inner ℝ u (lower p k v) := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun j => ?_
  change v j * lower p k u j = lower p k v j * u j
  rw [lower_apply,lower_apply]; ring

lemma norm_sq_le_lower (hu : Sob p k u C) : ‖u‖^2 ≤ ‖lower p k u‖*C := by
  obtain ⟨v,hv,rfl⟩ := sob_range hu
  rw [← real_inner_self_eq_norm_sq,← lower_self p k]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))

lemma recover_strong (hc : 0 < C) (hu : ∀ᶠ i in atTop, Sob p k (uₙ i) C)
    (ht : Tendsto (fun i => lower p k (uₙ i)) atTop (𝓝 (lower p k u))) :
    Tendsto uₙ atTop (𝓝 u) := by
  have hq : CauchySeq uₙ := by
    rw [Metric.cauchySeq_iff]
    intro δ hd
    obtain ⟨m,hm⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (δ^2 / (C+C)) (by positivity)
    obtain ⟨l,hl⟩ := eventually_atTop.1 hu
    refine ⟨max m l,fun i hi j hj => ?_⟩
    have he := (lt_div_iff₀ (by positivity : 0 < C+C)).mp
      (hm i (le_trans (le_max_left _ _) hi) j (le_trans (le_max_left _ _) hj))
    rw [dist_eq_norm,← map_sub] at he
    have hs := norm_sq_le_lower (sob_sub (hl i (le_trans (le_max_right _ _) hi))
      (hl j (le_trans (le_max_right _ _) hj)))
    rw [dist_eq_norm]
    nlinarith only [hd,hs.trans_lt he]
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hq
  have he := tendsto_nhds_unique (((lower p k).continuous.tendsto _).comp hw) ht
  have he' : w = u := by
    ext j
    have hx := congrArg (fun x : X => x j) he
    rw [lower_apply,lower_apply] at hx
    exact (div_left_inj₀ (Real.sqrt_pos.mpr (pow_pos (q_pos p j) k)).ne').mp hx
  exact he' ▸ hw

end FoldExit.Packets
