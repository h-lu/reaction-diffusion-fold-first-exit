module

public import Solution.Sensitivity.ReducedGenerator

@[expose] public section

/-! # Lipschitz dependence up to the earlier of two contact times -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Sensitivity
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation MeasureTheory
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family}
  {w w' v v' u u' y ξ η : X} {g : Chart} {z z' : Contact}
  {T S t s c b σ r δ d K L A C M E a ε : ℝ} {n j k : ℕ}
  {f f' U V Z : ℝ → X} {G : ℝ → X →L[ℝ] X} {D : LagBall ip}
  {ι : Type} {l : Filter ι}
variable {W : Domain ip B m}

def common (m : Family) (u v : X) := min (orbit m u).T (orbit m v).T
def stabilityCost (ip : IncomingParams p) := ip.L_G_e * (rootCost ip+1)

lemma stability_pos (ip : IncomingParams p) : 0 < stabilityCost ip :=
  mul_pos (one_pos.trans_le ip.hL_G_e_ge) (add_pos (rootCost_pos ip) one_pos)

lemma common_time (hu : Member W u) (hv : Member W v) : common m u v ∈ Ioc (0:ℝ) 1 :=
  ⟨lt_min hu.time.1 hv.time.1,(min_le_left _ _).trans hu.time.2⟩

lemma Member.root (hu : Member W u) (ht : t ∈ Ico 0 S) (hs : S ≤ (orbit m u).T) :
    Root ip 0 ((orbit m u).path t) (S-t) := by
  have hx : t ∈ Ico 0 (orbit m u).T := ⟨ht.1,ht.2.trans_le hs⟩
  have ha := Ico_subset_Icc_self hx
  exact ⟨hu.red.2.2.1 _ ha,red_equilibrium hu.window ha,
    (div_le_div_of_nonneg_right (sub_le_sub hs le_rfl) (by norm_num)).trans (hu.height hx)⟩

lemma field_cost (hu : Member W u) (hv : Member W v) (ht : t ∈ Ico 0 (common m u v)) :
    ‖reaction ip ((orbit m u).path t)-reaction ip ((orbit m v).path t)‖ ≤
      weight (stabilityCost ip) (common m u v) t * ‖(orbit m u).path t-(orbit m v).path t‖ := by
  have hx := hu.root ht (min_le_left _ _)
  have hy := hv.root ht (min_le_right _ _)
  have hd := sub_pos.mpr ht.2
  have ht' := (sub_le_self _ ht.1).trans (common_time hu hv).2
  have he : avg ((orbit m u).path t) = avg ((orbit m v).path t) := by
    rw [reduced_avg hu.red ⟨ht.1,ht.2.le.trans (min_le_left _ _)⟩,
      reduced_avg hv.red ⟨ht.1,ht.2.le.trans (min_le_right _ _)⟩,hu.mean,hv.mean]
  have h₀ := hx.fields hy ht' (δ:=0) (by simp [defect]) (by simp [defect]) he
  rw [zero_add] at h₀
  have hp := ip.hG_lip 0 0 ⟨le_rfl,ip.he_safe_pos.le⟩ _ _ _ _
    hx.equil.fast hx.equil.slow hy.equil.fast hy.equil.slow
  refine hp.trans ?_
  rw [weight,stabilityCost,mul_assoc ip.L_G_e,mul_assoc ip.L_G_e]
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (zero_le_one.trans ip.hL_G_e_ge)
  · rw [mul_right_comm,← div_eq_mul_inv,le_div_iff₀' (Real.sqrt_pos.mpr hd)]
    exact h₀.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _))
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (rootCost_pos ip).le) ((one_le_inv₀ (Real.sqrt_pos.mpr hd)).mpr
      (Real.sqrt_le_one.mpr ht')))

lemma common_control (hu : Member W u) (hv : Member W v) :
    Controlled p (common m u v) (stabilityCost ip) (u-v)
      (fun t => reaction ip ((orbit m u).path t)-reaction ip ((orbit m v).path t))
      (fun t => (orbit m u).path t-(orbit m v).path t) := by
  refine ⟨common_time hu hv,(stability_pos ip).le,?_,fun _ ht => field_cost hu hv ht⟩
  exact mild_mono (Incoming.mild_sub
    (mild_mono hu.equation (Icc_subset_Icc_right (min_le_left _ _)))
    (mild_mono hv.equation (Icc_subset_Icc_right (min_le_right _ _)))) Ico_subset_Icc_self

end FoldExit.Sensitivity
