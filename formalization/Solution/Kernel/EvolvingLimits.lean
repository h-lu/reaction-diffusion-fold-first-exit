module

public import Solution.Kernel.CompactPotentials

@[expose] public section

/-! # Joint convergence in the input, the evolving coefficients and the time -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Kernel
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Recovery MeasureTheory
variable {p : Model} {s t T a b c d L γ ε τ K C M r z : ℝ} {u v w : X}
  {U V W f g : ℝ → X} {A B D : ℝ → X →L[ℝ] X}
  {i j k : ℕ} {x y e h : ℕ → ℝ} {ξ η : ℕ → X} {α β : ℕ → ℝ → X →L[ℝ] X}

lemma Stable.limit (hA : Stable γ A) (hα : ∀ᶠ i in atTop, Stable γ (α i))
    (h : LocalLimit α A) (p : Model) (hu : Tendsto ξ atTop (𝓝 u))
    (ht : Tendsto x atTop (𝓝 t)) :
    Tendsto (fun i => evolution p (α i) (ξ i) (x i)) atTop (𝓝 (evolution p A u t)) := by
  have hy := (evolution_cont p hA.cont u).continuousAt.tendsto.comp ht
  have hd : Tendsto (fun i => evolution p (α i) (ξ i) (x i)-evolution p A u (x i))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    let T := max t 0 + 1
    have hp : 0 < T := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    have hx : Tendsto (fun i => max (x i) 0) atTop (𝓝 (max t 0)) := ht.max tendsto_const_nhds
    have hk : Tendsto (fun c : ℝ => 2/γ*(c*‖u‖)) (𝓝[>] 0) (𝓝 0) := by
      have hz : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [id_eq,zero_mul,mul_zero] using (hz.mul_const ‖u‖).const_mul (2/γ)
    obtain ⟨c,hc,hc'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and (hk.eventually
      (gt_mem_nhds (half_pos hδ)))).exists
    filter_upwards [hx.eventually_le_const (lt_add_one _),hα,h T hp c hc,
      (tendsto_iff_norm_sub_tendsto_zero.mp hu).eventually (gt_mem_nhds (half_pos hδ))]
      with i hi ha hd' hu'
    rw [dist_zero_right,← evolution_nonneg p (α i),← evolution_nonneg p A]
    exact (ha.compare hA p _ _ (le_max_right (x i) 0) hc.le
      (fun _ hs => hd' _ ⟨hs.1,hs.2.trans hi⟩)).trans_lt
        ((add_lt_add hu' hc').trans_eq (add_halves _))
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using hd.add hy

def applyAt (p : Model) (A : ℝ → X →L[ℝ] X) (s t : ℝ) (u : X) :=
  evolution p (fun r => A (s+r)) u (t-s)

lemma Stable.continuous_applyAt (ha : Stable γ A) (p : Model)
    {Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y]
    {s t : Y → ℝ} {u : Y → X} (hs : Continuous s) (ht : Continuous t) (hu : Continuous u) :
    Continuous (fun y => applyAt p A (s y) (t y) (u y)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  apply tendsto_iff_seq_tendsto.mpr
  intro z hz
  exact (ha.shift (s y)).limit (Eventually.of_forall (fun i => ha.shift (s (z i))))
    (translate_limit ha.cont ((hs.tendsto _).comp hz)) p ((hu.tendsto _).comp hz)
    (((ht.sub hs).tendsto _).comp hz)

end FoldExit.Kernel
