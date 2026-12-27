module

public import Solution.Wide.ReducedDiagonal

public section

/-! # Relative diffusion rate under a small upper bound on the parameter -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Wide
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.Tails FoldExit.LocalFlow FoldExit.Dual FoldExit.Recovery
open FoldExit.Transport MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input}
  {i j k n : ℕ} {a t s c C K E b θ ε L A M T D γ σ δ Y R : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {r q : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
open FoldExit.Span FoldExit.Shift FoldExit.Match FoldExit.Sensitivity FoldExit.Relaxation
variable {W : Sensitivity.Domain ip B m} {H : ℕ} {N φ ψ : ℕ → ℕ} {ys : ℕ → Input} {e g ξ μ₀ : ℕ → ℝ}
variable {lam : Option ℝ} {hl : 0 < p.L} {F₀ : ℕ → Input → Exit} {τ E' : ℝ} {A₀ : Airy} {a₀ b₀ : Exit}

lemma rates_subseq (hr : approaches g lam) (hφ : Tendsto φ atTop atTop) :
    approaches (g ∘ φ) lam := by
  cases lam <;> exact Tendsto.comp hr hφ

lemma rate_zero (hr : approaches g lam) (hz : Tendsto g atTop (𝓝 0)) : lam = some 0 := by
  cases lam with
  | some x => exact congrArg some (tendsto_nhds_unique hr hz)
  | none =>
    have ht : Tendsto g atTop atTop := hr
    obtain ⟨i,hi,hi'⟩ := ((ht.eventually (eventually_ge_atTop 1)).and
      (hz.eventually (gt_mem_nhds one_pos))).exists
    exact (hi'.not_ge hi).elim

lemma squeeze_rate (he : Tendsto e atTop (𝓝[>] 0)) (hm : ∀ᶠ i in atTop, 0 ≤ μ₀ i)
    (hg : Tendsto (fun i => g i*μ₀ i) atTop (𝓝 0)) (hb : ∀ᶠ i in atTop, e i ≤ C*g i) :
    Tendsto (fun i => e i*μ₀ i) atTop (𝓝 0) := by
  have hu := hg.const_mul C
  rw [mul_zero] at hu
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [he.eventually self_mem_nhdsWithin,hm] with i hi hm'
    exact mul_nonneg (show 0 < e i from hi).le hm'
  filter_upwards [hb,hm] with i hi hm'
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hi hm'

lemma self_fine (hg : Tendsto g atTop (𝓝[>] 0)) : Fine g g := by
  have hp : ∀ᶠ i in atTop, 0 < g i := hg.eventually self_mem_nhdsWithin
  refine ⟨hg,hp,(eta_at_zero.comp hg).congr' ?_⟩
  filter_upwards [hp] with i hi
  exact (eq_div_iff (sq_pos_of_pos (eta_positive hi)).ne').mpr
    (by rw [Function.comp_apply,← pow_succ',eta_cube hi])

lemma coarser (he : Tendsto e atTop (𝓝[>] 0)) (hg : ∀ᶠ i in atTop, 0 < g i)
    (hr : ¬ Tendsto (fun i => g i/η (e i)^2) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∃ C, ∀ᶠ i in atTop,
      η (e (φ i))^2 ≤ C*g (φ i) ∧ e (φ i) ≤ C*g (φ i) := by
  obtain ⟨c,hc,φ,hφ,hb⟩ := Separation.positive_subsequence
    (hg.mono (fun _ hi => div_nonneg hi.le (sq_nonneg _))) hr
  refine ⟨φ,hφ,c⁻¹,?_⟩
  filter_upwards [(he.comp hφ).eventually (Ioo_mem_nhdsGT zero_lt_one)] with i hi
  have ht := (le_div_iff₀ (sq_pos_of_pos (eta_positive hi.1))).mp (hb i)
  have hu := (le_inv_mul_iff₀ hc).mpr ht
  exact ⟨hu,(weight_order ⟨hi.1,hi.2.le⟩).2.trans hu⟩

end FoldExit.Wide
