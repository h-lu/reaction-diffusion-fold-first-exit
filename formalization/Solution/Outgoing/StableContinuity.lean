module

public import Solution.Outgoing.StableDependence

@[expose] public section

/-! # Continuity of the terminal field as the starting time varies -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Outgoing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming

variable {p : Model} {n : ℕ} {A : ℝ → X →L[ℝ] X} {s t T C : ℝ} {u v : X}
    {y z f : ℝ → X}
    {Y : ℝ → ℝ → X}

def startChange (p : Model) (f : ℝ → X) (s t : ℝ) :=
  |t-s| * (μ p 1/2*‖f s‖) + ‖heat p |t-s| (f s)-f t‖

lemma startChange_nonneg (p : Model) (f : ℝ → X) (s t : ℝ) : 0 ≤ startChange p f s t := by
  have := mu_nonneg p 1
  unfold startChange
  positivity

lemma startChange_at (p : Model) {g h : ℝ → ℝ}
    (hf : ContinuousOn f (Iic 0)) (hg : ContinuousOn g (Iic 0)) (hh : ContinuousOn h (Iic 0))
    (hg' : MapsTo g (Iic 0) (Iic 0)) (hh' : MapsTo h (Iic 0) (Iic 0)) :
    ContinuousOn (fun t => startChange p f (g t) (h t)) (Iic 0) := by
  have hd := (hh.sub hg).abs
  have hc := hf.comp hg hg'
  have hu := continuousOn_heat_apply_pair p hd (fun _ _ => abs_nonneg _) hc
  exact (hd.mul (continuousOn_const.mul hc.norm)).add (hu.sub (hf.comp hh hh')).norm

lemma StableFlow.start_change (h : StableFlow p n A)
    (hy : ∀ r ≤ 0, mild p n 1 r (Icc r 0) (f r) (fun x => A x (Y r x)) (Y r))
    (hf : ∀ r ≤ 0, avg (f r) = 0) (hst : s ≤ t) (ht : t ≤ 0) :
    ‖Y s 0-Y t 0‖ ≤ startChange p f s t := by
  have hs := hst.trans ht
  unfold startChange
  rw [abs_of_nonneg (sub_nonneg.mpr hst)]
  exact (h.compare ht (hy _ hs) (hy _ ht) (hf _ hs) (hf _ ht) hst).trans
    ((norm_sub_le_norm_sub_add_norm_sub _ (heat p (t-s) (f s)) _).trans
      (add_le_add (h.short (hy _ hs) (hf _ hs) ⟨hst,ht⟩) le_rfl))

lemma StableFlow.terminal_continuous (h : StableFlow p n A)
    (hy : ∀ r ≤ 0, mild p n 1 r (Icc r 0) (f r) (fun x => A x (Y r x)) (Y r))
    (hf : ∀ r ≤ 0, avg (f r) = 0) (hc : ContinuousOn f (Iic 0)) :
    ContinuousOn (fun t => Y t 0) (Iic 0) := by
  intro t ht
  have h₁ := startChange_at (g := id) (h := fun _ => t) p hc continuousOn_id
    continuousOn_const (fun _ hx => hx) (fun _ _ => ht)
  have h₂ := startChange_at (g := fun _ => t) (h := id) p hc continuousOn_const
    continuousOn_id (fun _ _ => ht) (fun _ hx => hx)
  have hl : Tendsto (fun s => startChange p f s t + startChange p f t s)
      (𝓝[Set.Iic (0:ℝ)] t) (𝓝 0) := by
    have h₃ : ContinuousOn (fun s => startChange p f s t + startChange p f t s) (Iic 0) :=
      h₁.add h₂
    simpa only [startChange,sub_self,abs_zero,zero_mul,heat_zero,norm_zero,add_zero]
      using (h₃ t ht).tendsto
  rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hl
  filter_upwards [self_mem_nhdsWithin] with s hs
  rcases le_total s t with hst|hst
  · exact (h.start_change hy hf hst ht).trans (le_add_of_nonneg_right (startChange_nonneg ..))
  rw [norm_sub_rev]
  exact (h.start_change hy hf hst hs).trans (le_add_of_nonneg_left (startChange_nonneg ..))

end FoldExit.Outgoing
