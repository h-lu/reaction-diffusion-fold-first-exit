module

public import Solution.Inner.WeightedModes
public import Solution.Incoming.StripHelpers

@[expose] public section

/-! # An exact differentiated heat comparison against a prescribed trial curve -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {n : ℕ} {s t a b x D B M : ℝ} {v V w q : X}
    {f g u P : ℝ → X} {c h : ℝ → ℝ}

def transported (p : Model) (u : ℝ → X) (v : X) (t x : ℝ) :=
  heat p (t-x) (u x-v)

lemma transport_deriv (hm : mild p n 1 s (Icc s t) w f u)
    (hc : ContinuousOn f (Icc s t)) (hl : lap p v V) (hx : x ∈ Ioo s t) (j : ℕ) :
    HasDerivAt (fun r => transported p u v t r j) (heat p (t-x) (V+f x) j) x := by
  have hd := (hasDerivAt_coord_mild hm hc hx j).sub_const (v j)
  have he := (((hasDerivAt_id' x).const_sub t).const_mul (-μ p j)).exp
  have h₁ := he.mul hd
  refine HasDerivAt.congr_of_eventuallyEq (h₁.congr_deriv ?_) ?_
  · rw [heat_apply p _ (sub_nonneg.mpr hx.2.le)]
    simp only [lp.coeFn_add,Pi.add_apply,hl j]
    ring
  filter_upwards [gt_mem_nhds hx.2] with y hy
  rw [transported,heat_apply p _ (sub_nonneg.mpr hy.le)]
  rfl

lemma transport_estimate (hst : s ≤ t) (hm : mild p n 1 s (Icc s t) w f u)
    (hc : ContinuousOn f (Icc s t)) (hl : lap p v V)
    (hP : ContinuousOn P (Icc s t)) (hh : ContinuousOn h (Icc s t))
    (hd : ∀ x ∈ Ioo s t, ∃ (y : X) (a : ℝ), HasDerivAt P y x ∧ HasDerivAt h a x ∧
      ‖heat p (t-x) (V+f x) - y‖ ≤ a) :
    ‖u t-v-P t‖ ≤ ‖u s-v-P s‖ + ‖heat p (t-s) (P s)-P s‖ + (h t-h s) := by
  let F := fun r => transported p u v t r-P r
  have ht : ContinuousOn (transported p u v t) (Icc s t) :=
    continuousOn_heat_apply_pair p (continuousOn_const.sub continuousOn_id)
      (fun _ hx => sub_nonneg.mpr hx.2) (hm.2.1.sub continuousOn_const)
  have hb : ‖F t-F s‖ ≤ h t-h s := by
    refine weighted_modes hst (fun j => (coordCLM j).continuous.comp_continuousOn
      (ht.sub hP)) hh ?_
    intro x hx
    obtain ⟨y,a,hy,ha,hb⟩ := hd x hx
    exact ⟨heat p (t-x) (V+f x) - y,a,fun j => (transport_deriv hm hc hl hx j).sub
      ((coordCLM j).hasFDerivAt.comp_hasDerivAt x hy),ha,hb⟩
  have hf : u t-v-P t = F t := by simp [F,transported,heat_zero]
  have he : F s = heat p (t-s) (u s-v-P s)+(heat p (t-s) (P s)-P s) := by
    unfold F transported
    simp only [← heatCLM_eq_heat p (t-s) (sub_nonneg.mpr hst),map_sub]
    abel
  rw [hf,add_comm (_ + _) (h t - h s)]
  refine (norm_le_norm_sub_add _ (F s)).trans (add_le_add hb ?_)
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (norm_heat_le p (sub_nonneg.mpr hst) _) le_rfl)

end FoldExit.Inner
