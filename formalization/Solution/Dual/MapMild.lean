module

public import Solution.Dual.OperatorCost

public section

/-! # Mild evolution after projection or lowering the index -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Dual
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner
variable {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
  {J : LagRates} {q₀ E : ℝ} {x : Input} {r : Run} {z : Contact} {m : Family}
open FoldExit.Smoothing
variable {l : ℕ} {b β θ : ℝ}
variable {φ : Reaction} {w' y' : X} {e' : ℝ}
variable {U : Set Input} {δ : ℝ}
open FoldExit.Tails
variable {γ α c d₀ : ℝ} {r' : Run}
open FoldExit.LocalFlow
variable {v₀ u₀ z₀ w₀ : X}

lemma map_mild {H : X →L[ℝ] X} (hd : 0 ≤ d) (h : mild p n d s (Icc s T) w f u)
    (hp : ∀ y, proj n y = y → proj N (H y) = H y)
    (hc : ∀ t ≥ 0, ∀ y, H (heat p t y) = heat p t (H y)) :
    mild p N d s (Icc s T) (H w) (fun r => H (f r)) (fun r => H (u r)) := by
  refine ⟨congrArg H h.1,H.continuous.comp_continuousOn h.2.1,?_⟩
  intro t ht
  obtain ⟨hy,hi,he⟩ := h.2.2 t ht
  let b := fun x => heat p (d*(t-x)) (f x)
  have hi' : IntervalIntegrable (fun x => H (b x)) volume s t :=
    ⟨H.integrable_comp hi.1,H.integrable_comp hi.2⟩
  have he' (x : ℝ) (hx : x ∈ Icc s t) : H (b x) = heat p (d*(t-x)) (H (f x)) :=
    hc _ (mul_nonneg hd (sub_nonneg.mpr hx.2)) _
  refine ⟨hp _ hy,?_,?_⟩
  · apply hi'.congr
    intro x hx
    rw [uIoc_of_le ht.1] at hx
    exact he' _ (Ioc_subset_Icc_self hx)
  dsimp only
  rw [he,map_add,hc _ (mul_nonneg hd (sub_nonneg.mpr ht.1)),← H.intervalIntegral_comp_comm hi]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  exact he'

lemma lower_mild (hd : 0 ≤ d) (h : mild p n d s (Icc s T) w f u) (j : ℕ) :
    mild p n d s (Icc s T) (lower p j w) (fun r => lower p j (f r))
      (fun r => lower p j (u r)) :=
  map_mild hd h (fun y hy => by rw [← lower_proj,hy]) (fun _ ht => lower_heat _ _ ht)

lemma projected_mild (hd : 0 ≤ d) (h : mild p n d s (Icc s T) w f u) (N : ℕ) :
    mild p N d s (Icc s T) (proj N w) (fun r => proj N (f r)) (fun r => proj N (u r)) := by
  have hp := map_mild (H:=projCLM N) (N:=N) hd h
    (fun y _ => by rw [projCLM_eq_proj,proj_idem])
    (fun t ht y => by rw [projCLM_eq_proj,projCLM_eq_proj,heat_proj_comm _ _ ht])
  simpa only [projCLM_eq_proj] using hp

lemma lower_gain (h : Gain L) (hd : 0 < d) (ht : s < t) (hd' : d*(t-s) ≤ 1) (hm : 0 ≤ M)
    (hu : mild p n d s (Icc s t) w f u) (hf : ContinuousOn f (Icc s t))
    (hb : ∀ x ∈ Icc s t, ‖lower p (j+1) (f x)‖ ≤ d*M) (hw : ‖lower p (j+1) w‖ ≤ A) :
    ‖lower p j (u t)‖ ≤ L*(diffusionFactor (d*(t-s))*A + 3*M) := by
  have hh := h.2 (k:=0) hd ht hd' hm (lower_mild hd.le hu (j+1))
    ((lower p (j+1)).continuous.comp_continuousOn hf)
    (fun x hx => sob_zero.mpr (hb x hx)) (sob_zero.mpr hw)
  rw [Nat.add_comm j 1,lower_add] at hh
  obtain ⟨v,hv,he⟩ := sob_range hh
  have he' : v = lower p j (u t) := by
    ext i
    have hi := congrArg (fun w : X => w i) he
    simp only [lower_apply] at hi
    rw [lower_apply]
    exact (div_left_inj₀ (Real.sqrt_pos_of_pos (pow_pos (q_pos p i) 1)).ne').mp hi
  rwa [← he']

end FoldExit.Dual
