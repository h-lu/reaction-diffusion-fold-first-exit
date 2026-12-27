module

public import Solution.Accuracy.TimeContinuous

public section

/-! # Uniform accuracy relative to an arbitrary vanishing tolerance -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Accuracy
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
variable {p : Model} {B : Box} {m : Family} {o : Obs} {d i j k n : ℕ}
    {C c E ε s t : ℝ} {a b e τ : ℕ → ℝ} {N : ℕ → ℕ}
    {f g : ℕ → Input → ℝ} {K : Set Input} {x : Input}

lemma ratio_zero (hτ : Tendsto τ atTop (𝓝[>] 0)) (ha : ∀ᶠ i in atTop, 0 ≤ a i) :
    Tendsto (fun i => a i/τ i) atTop (𝓝 0) ↔
      ∀ c > (0:ℝ), ∀ᶠ i in atTop, a i ≤ c * τ i := by
  have hp : ∀ᶠ i in atTop, 0 < τ i := hτ.eventually self_mem_nhdsWithin
  constructor
  · intro h c hc
    filter_upwards [hp,h.eventually_le_const hc] with i hi h'
    exact (div_le_iff₀ hi).mp h'
  intro h
  rw [Metric.tendsto_nhds]
  intro c hc
  filter_upwards [hp,ha,h _ (half_pos hc)] with i hi h' hu
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg h' hi.le)]
  exact ((div_le_iff₀ hi).mpr hu).trans_lt (half_lt_self hc)

lemma uniform_ratio (hτ : Tendsto τ atTop (𝓝[>] 0)) (ha : ∀ᶠ i in atTop, 0 ≤ a i)
    (hc : 0 < c) (hC : 0 < C) (h : ∀ᶠ i in atTop, twoSided p B c C (a i) (f i)) :
    uniform (ball p B) f τ ↔ Tendsto (fun i => a i/τ i) atTop (𝓝 0) := by
  rw [ratio_zero hτ ha]
  constructor
  · intro hu b hb
    filter_upwards [hu _ (mul_pos hc hb),h] with i hi hh
    obtain ⟨x,hx,ht⟩ := hh.2
    exact le_of_mul_le_mul_left ((ht.trans (hi x hx)).trans_eq (mul_assoc _ _ _)) hc
  intro hu b hb
  filter_upwards [hu _ (div_pos hb hC),h] with i hi hh x hx
  exact (hh.1 x hx).trans ((mul_le_mul_of_nonneg_left hi hC.le).trans_eq
    (by rw [← mul_assoc,mul_div_cancel₀ _ hC.ne']))

lemma capped_le (p : Model) (n d : ℕ) (ε : ℝ) (o : Obs) :
    scale p n d ε true o ≤ scale p n d ε false o := by
  cases o <;> simp [scale]

lemma uncap (h : scale p n d ε true o < 1) :
    scale p n d ε true o = scale p n d ε false o := by
  have hu (j : ℕ) (hj : tail p n j + min 1 (resolution p n d ε/ε) < 1) :
      min 1 (resolution p n d ε/ε) = resolution p n d ε/ε := by
    apply min_eq_right
    by_contra! ht
    rw [min_eq_left ht.le] at hj
    linarith only [hj,tail_pos p n j]
  cases o
  · rfl
  · rfl
  · rfl
  · exact congrArg (tail p n 0 + ·) (hu 0 h)
  exact congrArg (tail p n 1 + ·) (hu 1 h)

lemma capped_ratio (p : Model) (d : ℕ) (N : ℕ → ℕ) (o : Obs)
    (he : Tendsto e atTop (𝓝[>] 0)) (hτ : Tendsto τ atTop (𝓝[>] 0)) :
    Tendsto (fun i => scale p (N i) d (e i) true o/τ i) atTop (𝓝 0) ↔
    Tendsto (fun i => scale p (N i) d (e i) false o/τ i) atTop (𝓝 0) := by
  have hp : ∀ᶠ i in atTop, 0 < e i := he.eventually self_mem_nhdsWithin
  have hv (cap : Bool) := hp.mono fun i hi => (scale_pos p (N i) d hi cap o).le
  constructor
  · intro h
    have hu := (ratio_zero hτ (hv true)).mp h 1 zero_lt_one
    refine h.congr' ?_
    filter_upwards [hu,hτ.eventually (Ioo_mem_nhdsGT zero_lt_one)] with i hi ht
    rw [one_mul] at hi
    rw [uncap (hi.trans_lt ht.2)]
  rw [ratio_zero hτ (hv false),ratio_zero hτ (hv true)]
  exact fun h c hc => (h c hc).mono fun _ hi => (capped_le _ _ _ _ _).trans hi

end FoldExit.Accuracy
