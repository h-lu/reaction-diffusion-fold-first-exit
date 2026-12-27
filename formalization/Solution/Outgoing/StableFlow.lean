module

public import Solution.Incoming.VariationFlow

@[expose] public section

/-! # Evolution along a time-dependent transverse linearization -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Outgoing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming

variable {p : Model} {n : ℕ} {A : ℝ → X →L[ℝ] X} {s t T C : ℝ} {u v : X}
    {y z f : ℝ → X}

structure StableFlow (p : Model) (n : ℕ) (A : ℝ → X →L[ℝ] X) : Prop where
  gap : 0 < μ p 1
  continuous : ContinuousOn A (Iic 0)
  projected : ∀ t ≤ 0, ∀ u, proj n (A t u) = A t u
  mean : ∀ t ≤ 0, ∀ u, avg (A t u) = 0
  bound : ∀ t ≤ 0, ‖A t‖ ≤ μ p 1/2

lemma StableFlow.evolve (h : StableFlow p n A) (hs : s ≤ 0)
    (hp : proj n u = u) :
    ∃ y, mild p n 1 s (Icc s 0) u (fun t => A t (y t)) y := by
  let L := fun t => A (s+t)
  have hc : ContinuousOn L (Icc 0 (-s)) :=
    h.continuous.comp (continuousOn_const.add continuousOn_id)
      (fun x hx => show s+x ≤ 0 by linarith only [hx.2])
  obtain ⟨P,hm⟩ := variation_compact p n (neg_nonneg.mpr hs) hp hc
    (continuousOn_const (c := (0:X))) (by
      intro x hx w
      rw [add_zero]
      exact h.projected _ (by linarith only [hx.2]) w)
  simp only [add_zero] at hm
  let y := fun t => P (t-s)
  have hy : ContinuousOn y (Icc s 0) :=
    hm.2.1.comp (continuousOn_id.sub continuousOn_const)
      (fun t ht => ⟨sub_nonneg.mpr ht.1,by linarith only [ht.2]⟩)
  have hy₀ : y s = u := by simpa only [y,sub_self] using hm.1
  refine ⟨y,?_⟩
  rw [← hy₀]
  refine mild_of_hasDerivAt_lap hs hy
    ((h.continuous.mono Icc_subset_Iic_self).clm_apply hy) ?_ ?_
  · exact fun t ht => (hm.2.2 (t-s) ⟨sub_nonneg.mpr ht.1,by linarith only [ht.2]⟩).1
  intro t ht j
  have hd := hasDerivAt_coord_mild hm (hc.clm_apply hm.2.1)
    (show t-s ∈ Ioo 0 (-s) from ⟨sub_pos.mpr ht.1,by linarith only [ht.2]⟩) j
  have he := hd.comp t ((hasDerivAt_id' t).sub_const s)
  simp only [L,mul_one,
    show s+(t-s) = t by ring] at he
  exact he

lemma StableFlow.average (h : StableFlow p n A) (h₀ : avg u = 0)
    (hm : mild p n 1 s (Icc s 0) u (fun t => A t (y t)) y)
    (ht : t ∈ Icc s 0) : avg (y t) = 0 := by
  rw [avg_mild zero_le_one ht.1 ht hm,h₀,zero_add]
  refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans
    intervalIntegral.integral_zero
  intro x hx
  rw [uIcc_of_le ht.1] at hx
  exact h.mean x (hx.2.trans ht.2) _

end FoldExit.Outgoing
