module

public import Solution.Positive.PositiveLaw

public section

/-! # Translation of closed mild intervals and differences with unequal data -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Span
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
  {u v w z u₀ v₀ u' v' : X} {U V f g : ℝ → X}

lemma translate_closed (hD : 0 ≤ D) (hd : 0 ≤ s+δ) (ht : s ≤ t)
    (hm : mild p 0 D 0 (Icc 0 (t+δ)) w V U) :
    mild p 0 D s (Icc s t) (U (s+δ)) (fun y => V (y+δ)) (fun y => U (y+δ)) := by
  have h₂ := mild_restrict_right hD hd (add_le_add_left ht δ) hm
  have he : MapsTo (fun y => y+δ) (Icc s t) (Icc (s+δ) (t+δ)) :=
    fun _ hy => ⟨add_le_add_left hy.1 _,add_le_add_left hy.2 _⟩
  refine ⟨rfl,h₂.2.1.comp (continuousOn_id.add continuousOn_const) he,?_⟩
  intro y hy
  obtain ⟨hp,hi,hu⟩ := h₂.2.2 _ (he hy)
  let k := fun x => heat p (D*(y+δ-x)) (V x)
  have hk : IntervalIntegrable (fun x => k (x+δ)) volume s y :=
    (IntervalIntegrable.comp_add_right_iff (f := k) (a := s) (b := y) (c := δ) (by finiteness)).mpr hi
  have hf := intervalIntegral.integral_comp_add_right (a := s) (b := y) k δ
  change U (y+δ) = heat p (D*(y+δ-(s+δ))) (U (s+δ)) + ∫ x in s+δ..y+δ, k x at hu
  rw [← hf] at hu
  simp only [k,add_sub_add_right_eq_sub] at hk hu
  exact ⟨hp,hk,hu⟩

lemma mild_difference (hd : 0 ≤ D) (hu : mild p 0 D s (Icc s T) u₀ f U)
    (hv : mild p 0 D s (Icc s T) v₀ g V) :
    mild p 0 D s (Icc s T) (u₀-v₀) (fun r => f r-g r) (fun r => U r-V r) := by
  refine ⟨by simp [hu.1,hv.1],hu.2.1.sub hv.2.1,fun t ht => ?_⟩
  obtain ⟨_,hiu,hequ⟩ := hu.2.2 t ht
  obtain ⟨_,hiv,heqv⟩ := hv.2.2 t ht
  have hh : ∀ r ∈ uIcc s t,
      heat p (D*(t-r)) (f r) - heat p (D*(t-r)) (g r) =
        heat p (D*(t-r)) (f r-g r) := by
    intro r hr
    rw [uIcc_of_le ht.1] at hr
    simp only [← heatCLM_eq_heat p _ (mul_nonneg hd (sub_nonneg.mpr hr.2)),map_sub]
  refine ⟨proj_zero _,(hiu.sub hiv).congr (fun r hr => hh r (uIoc_subset_uIcc hr)),?_⟩
  change U t - V t = _
  rw [← intervalIntegral.integral_congr hh,intervalIntegral.integral_sub hiu hiv,hequ,heqv,
    add_sub_add_comm]
  simp only [← heatCLM_eq_heat p _ (mul_nonneg hd (sub_nonneg.mpr ht.1)),map_sub]

lemma bounded_gain (hl : Gain L) (hd : 0 < D) (ht : t ∈ Icc s T) (hm : 0 ≤ M)
    (h : mild p 0 D s (Icc s T) w f U) (hf : ContinuousOn f (Icc s T))
    (hb : ∀ x ∈ Icc s T, Sob p k (f x) (D*M)) (hw : Sob p (k+1) w A)
    (hu : ∀ x ∈ Icc s T, Sob p k (U x) C) :
    Sob p (k+1) (U t) (A + L*(2*C + 3*M)) := by
  have hL := hl.1
  have hC := (hu t ht).nn
  have ha := hw.nn
  have hsub : Icc s t ⊆ Icc s T := Icc_subset_Icc_right ht.2
  have hh := mild_mono h hsub
  by_cases hs : D*(t-s) ≤ 1
  · have h' := hl.from_initial hd ht.1 hs hm hh (hf.mono hsub)
      (fun x hx => hb x (hsub hx)) hw
    exact h'.mono (add_le_add_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) hL.le) _)
  let a := t-1/D
  have ha₀ : s ≤ a := le_sub_comm.mpr ((div_le_iff₀' hd).mpr (not_le.mp hs).le)
  have hat : a < t := sub_lt_self t (by positivity)
  have he : D*(t-a) = 1 := by unfold a; rw [sub_sub_cancel,mul_div_cancel₀ _ hd.ne']
  have hi : Icc a t ⊆ Icc s T := Icc_subset_Icc ha₀ ht.2
  have h' := hl.2 hd hat he.le hm (mild_restrict_right hd.le ha₀ hat.le hh)
    (hf.mono hi) (fun x hx => hb x (hi hx)) (hu a (hi (left_mem_Icc.mpr hat.le)))
  rw [he,diffusionFactor,Real.one_rpow,show (1:ℝ)+1=2 by norm_num] at h'
  exact h'.mono (le_add_of_nonneg_left ha)

end FoldExit.Span
