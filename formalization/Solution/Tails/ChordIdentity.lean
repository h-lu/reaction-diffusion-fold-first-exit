module

public import Solution.Tails.SegmentValue

@[expose] public section

/-! # Exact decomposition into three averaged partial derivatives -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Tails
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


abbrev dx (φ : Reaction) := partialR φ (1,0,0)
abbrev dy (φ : Reaction) := partialR φ (0,1,0)
abbrev de (φ : Reaction) := partialR φ (0,0,1)

lemma scalar_chord (hφ : regularOn φ R) {a b : State} (h : ∀ s ∈ Icc (0:ℝ) 1, mix a b s ∈ domain R) :
    φ b - φ a =
      (∫ s in (0:ℝ)..1, dx φ (mix a b s)) * (b.1-a.1) +
      (∫ s in (0:ℝ)..1, dy φ (mix a b s)) * (b.2.1-a.2.1) +
      (b.2.2-a.2.2) * (∫ s in (0:ℝ)..1, de φ (mix a b s)) := by
  have hi (v : State) : IntervalIntegrable (fun s => partialR φ v (mix a b s)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    intro s hs
    exact (((hφ.partial v _ (h s hs)).continuousAt.comp (f:=mix a b)
      (mix_deriv a b s).continuousAt)).continuousWithinAt
  have he : (∫ s in (0:ℝ)..1, partialR φ (b-a) (mix a b s)) = φ b - φ a := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun s => φ (mix a b s))
      (fun s hs => ((hφ _ (h s (by rwa [uIcc_of_le zero_le_one] at hs))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt s (mix_deriv a b s)) (hi (b-a))
    simpa only [partialR,mix,sub_self,zero_smul,zero_add,one_smul,sub_zero,add_zero] using hh
  rw [← he,← intervalIntegral.integral_mul_const,← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add ((hi _).mul_const _)
      ((hi _).mul_const _),← intervalIntegral.integral_add
        (((hi _).mul_const _).add ((hi _).mul_const _)) ((hi _).const_mul _)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have hsum : b-a = (b.1-a.1) • ((1,0,0):State) + (b.2.1-a.2.1) • ((0,1,0):State) +
      (b.2.2-a.2.2) • ((0,0,1):State) := by ext <;> simp
  rw [hsum]
  simp only [partialR,map_add,map_smul,smul_eq_mul]
  ring

lemma value_subtract (hL : 0 < p.L) (w y : X) (x : ℝ) :
    value p (w-y) x = value p w x - value p y x := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ y,value_add hL,value_smul]
  ring

theorem react_chord (hL : 0 < p.L) (hφ : regularOn φ R) (h : Range p R C e w y)
    (h' : Range p R C e' w' y') :
    react p φ e' w' y' - react p φ e w y =
    specMul p (chord p (dx φ) e w y e' w' y') (w'-w) +
    specMul p (chord p (dy φ) e w y e' w' y') (y'-y) +
    (e'-e) • chord p (de φ) e w y e' w' y' := by
  apply values_ext hL
  intro x hx
  rw [value_subtract hL,react_value hL hφ h' hx,react_value hL hφ h hx,
    value_add hL,value_add hL,value_specMul hL,value_specMul hL,value_smul,
    value_subtract hL,value_subtract hL,chord_value hL (hφ.partial _) h h' hx,
    chord_value hL (hφ.partial _) h h' hx,chord_value hL (hφ.partial _) h h' hx]
  exact scalar_chord hφ (fun _ hs => mix_inside hL h h' x hs)

end FoldExit.Tails
