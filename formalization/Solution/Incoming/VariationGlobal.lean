module

public import Solution.Incoming.VariationFlow
public import Solution.Incoming.MildLimit

public section

/-! # Consistency and existence up to, but excluding, the contact -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE

variable {p : Model} {n : ℕ} {T : ℝ} {u : X} {A : ℝ → X →L[ℝ] X} {b : ℝ → X}

lemma variation_unique (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T)) {P R : ℝ → X}
    (hP : mild p n 1 0 (Icc 0 T) u (fun t => A t (P t) + b t) P)
    (hR : mild p n 1 0 (Icc 0 T) u (fun t => A t (R t) + b t) R) : EqOn P R (Icc 0 T) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hL : 0 < max M 1 := one_pos.trans_le (le_max_right _ _)
  have h := mild_stability hT hL (le_refl (0:ℝ)) hP hR fun s hs => by
    rw [add_sub_add_right_eq_sub,zero_add,← map_sub]
    exact (A s).le_of_opNorm_le ((hM s hs).trans (le_max_left _ _)) _
  intro t ht
  apply sub_eq_zero.mp
  simpa using h t ht

theorem variation_open (p : Model) (n : ℕ) (hT : 0 < T)
    (hu : proj n u = u) (hA : ContinuousOn A (Ico 0 T)) (hb : ContinuousOn b (Ico 0 T))
    (hp : ∀ t ∈ Ico 0 T, ∀ y, proj n (A t y + b t) = A t y + b t) :
    ∃ P : ℝ → X, mild p n 1 0 (Ico 0 T) u (fun t => A t (P t) + b t) P := by
  have hsub : ∀ {t}, t ∈ Ico 0 T → Icc 0 t ⊆ Ico 0 T :=
    fun {_} ht _ hs => ⟨hs.1,hs.2.trans_lt ht.2⟩
  have hx : ∀ t, ∃ Y : ℝ → X, t ∈ Ico 0 T →
      mild p n 1 0 (Icc 0 t) u (fun s => A s (Y s) + b s) Y := by
    intro t
    by_cases ht : t ∈ Ico 0 T
    · obtain ⟨Y,hY⟩ := variation_compact p n ht.1 hu (hA.mono (hsub ht)) (hb.mono (hsub ht))
        fun s hs => hp s (hsub ht hs)
      exact ⟨Y,fun _ => hY⟩
    exact ⟨0,fun ht' => (ht ht').elim⟩
  choose Y hY using hx
  let P := fun t => Y t t
  have hagree : ∀ t ∈ Ico 0 T, EqOn P (Y t) (Icc 0 t) := by
    intro t ht s hs
    exact variation_unique hs.1 (hA.mono (hsub (hsub ht hs)))
      (hY s (hsub ht hs)) (mild_mono (hY t ht) (Icc_subset_Icc_right hs.2))
      (right_mem_Icc.mpr hs.1)
  refine ⟨P,(hY 0 (left_mem_Ico.mpr hT)).1,?_,?_⟩
  · intro t ht
    obtain ⟨r,htr,hrT⟩ := exists_between ht.2
    have hr : r ∈ Ico 0 T := ⟨ht.1.trans htr.le,hrT⟩
    have hc := (hY r hr).2.1.congr (hagree r hr)
    have hm : Icc 0 r ∈ 𝓝[Ico 0 T] t := by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds htr)] with s hs hs'
      exact ⟨hs.1,le_of_lt hs'⟩
    exact (hc t ⟨ht.1,htr.le⟩).mono_of_mem_nhdsWithin hm
  intro t ht
  have ht' := right_mem_Icc.mpr ht.1
  obtain ⟨hp',hi,heq⟩ := (hY t ht).2.2 t ht'
  have he : ∀ s ∈ Ioc 0 t, heat p (1*(t-s)) (A s (Y t s) + b s) =
      heat p (1*(t-s)) (A s (P s) + b s) := by
    intro s hs
    rw [hagree t ht (Ioc_subset_Icc_self hs)]
  refine ⟨hp',?_,?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at hi ⊢
    exact hi.congr_fun he measurableSet_Ioc
  · refine heq.trans (congrArg (fun y : X => heat p (1*(t-0)) u + y) ?_)
    exact intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => by
      rw [uIoc_of_le ht.1] at hs
      exact he s hs)

end FoldExit.Incoming
