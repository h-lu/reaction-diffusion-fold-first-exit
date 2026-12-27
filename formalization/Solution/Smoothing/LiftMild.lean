module

public import Solution.Smoothing.SobAlgebra
public import Solution.PDE.Uniqueness

public section

/-! # The finite multiplier commutes with mild evolution -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Smoothing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}

lemma lifted_mild (hd : 0 ≤ d) (h : mild p n d s (Icc s T) w f u) (N k : ℕ) :
    mild p n d s (Icc s T) (lift p N k w) (fun x => lift p N k (f x))
      (fun x => lift p N k (u x)) := by
  let H := lift p N k
  refine ⟨congrArg H h.1,H.continuous.comp_continuousOn h.2.1,?_⟩
  intro t ht
  obtain ⟨hp,hi,he⟩ := h.2.2 t ht
  let b := fun x => heat p (d*(t-x)) (f x)
  have hi' : IntervalIntegrable (fun x => H (b x)) volume s t :=
    ⟨H.integrable_comp hi.1,H.integrable_comp hi.2⟩
  have he' (x : ℝ) (hx : x ∈ Icc s t) : H (b x) = heat p (d*(t-x)) (H (f x)) :=
    lift_heat _ _ _ (mul_nonneg hd (sub_nonneg.mpr hx.2)) _
  refine ⟨by rw [← lift_proj,hp],?_,?_⟩
  · apply hi'.congr
    intro x hx
    rw [uIoc_of_le ht.1] at hx
    exact he' _ (Ioc_subset_Icc_self hx)
  dsimp only
  rw [he,map_add,lift_heat _ _ _ (mul_nonneg hd (sub_nonneg.mpr ht.1)),
    ← (lift p N k).intervalIntegral_comp_comm hi]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  exact he'

lemma heat_only (hd : 0 ≤ d) (hp : proj n w = w) (s T : ℝ) :
    mild p n d s (Icc s T) w (fun _ => 0) (fun x => heat p (d*(x-s)) w) := by
  have hc : ContinuousOn (fun x => heat p (d*(x-s)) w) (Icc s T) :=
    (continuousOn_heat p w).comp (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
      (fun x hx => mul_nonneg hd (sub_nonneg.mpr hx.1))
  refine ⟨by simp only [sub_self,mul_zero,heat_zero],hc,?_⟩
  intro t ht
  have hs := mul_nonneg hd (sub_nonneg.mpr ht.1)
  have hz (x : ℝ) : heat p x 0 = 0 := by
    exact (show heat p x 0 = heat p 0 0 by simp [heat]).trans (heat_zero p 0)
  simp only [← heat_proj_comm _ _ hs,hp,hz,intervalIntegral.integral_zero,add_zero,
    and_true,true_and]
  exact intervalIntegrable_const

lemma forced_mild (hd : 0 ≤ d) (hs : s ≤ T) (h : mild p n d s (Icc s T) w f u) :
    mild p n d s (Icc s T) 0 f (fun x => u x - heat p (d*(x-s)) w) := by
  have hp := (h.2.2 _ (left_mem_Icc.mpr hs)).1
  rw [h.1] at hp
  simpa only [sub_zero] using FoldExit.PDE.mild_sub (I := Icc s T) hd (fun _ hx => hx.1) h (heat_only hd hp s T)

end FoldExit.Smoothing
