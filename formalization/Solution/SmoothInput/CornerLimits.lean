module

public import Solution.SmoothInput.SelectedRanks

@[expose] public section

/-! # Passing through either order of limits at a vanishing corner -/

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

variable {A : ℕ → ℝ → Exit} {D : ℕ → Exit} {f : ℝ → Exit}

def atCorner (A : ℕ → ℝ → Exit) :=
  Tendsto (fun x : ℕ × ℝ => A x.1 x.2) (atTop ×ˢ 𝓝[>] (0:ℝ)) (𝓝 0)

lemma corner_iff : atCorner A ↔ ∀ (N : ℕ → ℕ) (e : ℕ → ℝ),
    Tendsto N atTop atTop → Tendsto e atTop (𝓝[>] 0) →
    Tendsto (fun i => A (N i) (e i)) atTop (𝓝 0) := by
  constructor
  · intro ht N e hn he
    exact ht.comp (hn.prodMk he)
  intro ht
  apply tendsto_iff_seq_tendsto.mpr
  intro u hu
  exact ht _ _ hu.fst hu.snd

lemma atCorner.bound (hA : atCorner A) (hd : 0 < δ) :
    ∃ i : ℕ, ∃ s > (0:ℝ), ∀ n ≥ i, ∀ t ∈ Ioo 0 s, ‖A n t‖ ≤ δ := by
  unfold atCorner at hA
  have ho : ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝[>] (0:ℝ), ‖A z.1 z.2‖ ≤ δ :=
    hA.norm.eventually_le_const (by rwa [norm_zero])
  obtain ⟨P,hp,Q,hq,he⟩ := mem_prod_iff.mp ho
  obtain ⟨i,hi⟩ := mem_atTop_sets.mp hp
  obtain ⟨s,hs,hs'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hq
  exact ⟨i,s,hs,fun _ hn _ ht => he (a:=(_, _)) ⟨hi _ hn,hs' ht⟩⟩

lemma atCorner.first_parameter (hA : atCorner A)
    (hd : ∀ n, Tendsto (A n) (𝓝[>] 0) (𝓝 (D n))) : Tendsto D atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨i,s,hs,hb⟩ := hA.bound (half_pos hδ)
  filter_upwards [eventually_ge_atTop i] with n hn
  rw [dist_zero_right]
  exact (le_of_tendsto (hd n).norm ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hs)).mono
    (hb n hn))).trans_lt (half_lt_self hδ)

lemma atCorner.first_rank (hA : atCorner A) (he : 0 < E)
    (hf : ∀ t ∈ Ioo 0 E, Tendsto (fun n => A n t) atTop (𝓝 (f t))) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨i,s,hs,hb⟩ := hA.bound (half_pos hδ)
  filter_upwards [Ioo_mem_nhdsGT he,Ioo_mem_nhdsGT hs] with t ht ht'
  rw [dist_zero_right]
  exact (le_of_tendsto (hf t ht).norm ((eventually_ge_atTop i).mono
    (fun _ hn => hb _ hn t ht'))).trans_lt (half_lt_self hδ)

lemma Selected.corner (hs : Selected p E F R v N φ e) (he : 0 < E)
    (hr : atCorner (fun n => R n v)) : atCorner (fun k => F (N k) v) := by
  rw [corner_iff] at hr ⊢
  intro M r hm ht
  refine (hr _ _ (hs.reference.comp hm) ht).congr_dist ?_
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (hs.tolerance.comp hm)
  exact (ht.eventually (eventually_mem_set.mpr (Ioo_mem_nhdsGT he))).mono
    fun i hi => (hs.accuracy (M i)).symm _ hi

lemma Selected.positive (hs : Selected p E F R v N φ e)
    (ht : t ∈ Ioo 0 E) {y₀ : Exit} (hr : Tendsto (fun n => R n v t) atTop (𝓝 y₀)) :
    Tendsto (fun k => F (N k) v t) atTop (𝓝 y₀) := by
  refine (hr.comp hs.reference).congr_dist ?_
  exact squeeze_zero (fun _ => dist_nonneg) (fun k => (hs.accuracy k).symm _ ht) hs.tolerance

end FoldExit.SmoothInput
