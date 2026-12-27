module

public import Solution.Incoming.VaryingInverse
public import Solution.Incoming.VariationData
public import Solution.Incoming.FiniteResidue

public section

/-! # Construction of the first slow correction up to reduced contact -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {n : ℕ} {B : Box}
  {b c σ : ℝ} {z : Contact} {w : X}

lemma ReducedWindow.source_continuous (h : ReducedWindow ip D n b c σ z w)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) :
    ContinuousOn (fun t => incomingK ip.rp.fc n (z.path t)) (Ico 0 z.T) := by
  let g := buildChart ip.rp.fc n
  have hv := h.red.2.1.2.1.mono Ico_subset_Icc_self
  have hon := fun t (ht : t ∈ Ico 0 z.T) => h.red.2.2.1 t (Ico_subset_Icc_self ht)
  have hh := h.red.2.2.2.2.1
  have hU : ContinuousOn (fun t => g.lower (z.path t)) (Ico 0 z.T) := fun t ht =>
    (lower_continuous hc (hon t ht) (hh t ht)).comp_continuousWithinAt (hv t ht)
  have hvb := fun t (ht : t ∈ Ico 0 z.T) =>
    (h.path t (Ico_subset_Icc_self ht)).1.trans_le D.hinc
  have hub : ∀ t ∈ Ico 0 z.T, ‖g.lower (z.path t)‖ < ip.R_inc := fun t ht =>
    D.graph n ((h.path _ (Ico_subset_Icc_self ht)).2.trans (half_lt_self D.hR))
      (h.path _ (Ico_subset_Icc_self ht)).1
  have hs := fun t (ht : t ∈ Ico 0 z.T) => ip.hsafe_ball 0 ⟨le_rfl,ip.he_safe_pos.le⟩
    _ _ (hub t ht) (hvb t ht)
  obtain ⟨hF₁,hFu⟩ := partial_reaction_continuous hU hv (F p n)
    fun t ht => contDiffAt_F ip.rp.fc.fb.hL n (hs t ht)
  obtain ⟨hG₁,hGu⟩ := partial_reaction_continuous hU hv (G p n)
    fun t ht => contDiffAt_G ip.rp.fc.fb.hL n (hs t ht)
  have hd : ContinuousOn (fun t => reducedDrift ip.rp.fc n (z.path t)) (Ico 0 z.T) :=
    ((lapToNeg1 p).continuous.comp_continuousOn hv).add
      ((invQCLM p).continuous.comp_continuousOn (h.slow_continuous.mono Ico_subset_Icc_self))
  have hr : ContinuousOn (fun t => duNeg1 ip.rp.fc n (z.path t)
      (reducedDrift ip.rp.fc n (z.path t))) (Ico 0 z.T) := by
    intro t ht
    obtain ⟨T,htT,hT⟩ := exists_between ht.2
    have hsub : Icc 0 T ⊆ Ico 0 z.T := fun _ h => ⟨h.1,h.2.trans_lt hT⟩
    have hd' := continuousOn_duNeg1_src ip n (hv.mono hsub) (hd.mono hsub)
      (fun r hr => ⟨hon _ (hsub hr),hh _ (hsub hr)⟩)
      (fun r hr => hub _ (hsub hr)) (fun r hr => hvb _ (hsub hr))
    apply (hd' t ⟨ht.1,htT.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds htT)] with s hs hs'
    exact ⟨hs.1,le_of_lt hs'⟩
  have hR := solveLin_continuous ip.rp.fc n hv (hr.sub hF₁) hon hh hFu
  exact (hGu.clm_apply hR).add hG₁

theorem ReducedWindow.variation_exists (h : ReducedWindow ip D n b c σ z w)
    (hc : chartOK p n (buildChart ip.rp.fc n) B)
    {I : X} (hi : proj n I = I) :
    let g := buildChart ip.rp.fc n
    let K := fun t => incomingK ip.rp.fc n (z.path t)
    (∀ t ∈ Ioo 0 z.T, ∃ V R, FoldExit.incomingAt p n g (z.path t) V R (K t)) ∧
    ∃ P : ℝ → X, mild p n 1 0 (Ico 0 z.T) I
      (fun t => fderiv ℝ (slow p n g) (z.path t) (P t) + K t) P :=
  ⟨fun _ ht => h.incomingAt ht,h.variation hc (h.source_continuous hc) hi⟩

end FoldExit.Incoming
