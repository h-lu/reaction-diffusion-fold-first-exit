module

public import Solution.Tails.AverageField

public section

/-! # Scalar representation of the averaged multiplier -/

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


lemma values_ext (hL : 0 < p.L) (h : ∀ x ∈ domK p, value p w x = value p y x) : w = y := by
  ext j
  rw [← analysis_value_eq hL w,← analysis_value_eq hL y]
  unfold analysis
  congr 1
  congr 1
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (by linarith only [hL])] at hx
  exact congrArg (· * mode p j x) (h x hx)

lemma react_value (hL : 0 < p.L) (hφ : regularOn φ R) (h : Range p R C e w y)
    {x : ℝ} (hx : x ∈ domK p) :
    value p (react p φ e w y) x = φ (value p w x,value p y x,e) := by
  have hi := h.inside hL
  have hm := (pointwise_eq_reconCLM (r:=φ) (e:=e) (u:=w) (v:=y) hL
    (fun x _ => (hφ _ (hi x)).of_le (by simp))).1
  exact value_analysis_eq hL (hφ.continuous hi (continuous_value hL _) (continuous_value hL _)).continuousOn hm x hx

lemma chord_value (hL : 0 < p.L) (hφ : regularOn φ R) (h : Range p R C e w y)
    (h' : Range p R C e' w' y') {x : ℝ} (hx : x ∈ domK p) :
    value p (chord p φ e w y e' w' y') x =
      ∫ s in (0:ℝ)..1, φ (mix (value p w x,value p y x,e) (value p w' x,value p y' x,e') s) := by
  let L := (ContinuousMap.evalCLM ℝ (⟨x,hx⟩ : domK p)).comp (valueCLM p hL)
  have hi : IntervalIntegrable _ volume (0:ℝ) 1 := (between_cont hL hφ h h').intervalIntegrable_of_Icc zero_le_one
  change L (∫ s in (0:ℝ)..1, between p φ e w y e' w' y' s) = _
  rw [← L.intervalIntegral_comp_comm hi]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  change value p (react p φ _ _ _) x = _
  rw [react_value hL hφ (h.mix h' hs) hx]
  simp only [mix,value_add hL,value_smul]
  rfl

lemma mix_deriv (a b : State) (s : ℝ) : HasDerivAt (mix a b) (b-a) s := by
  have h := (((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id' s)).smul_const a).add
    ((hasDerivAt_id' s).smul_const b)
  simp only [zero_sub,neg_smul,one_smul,neg_add_eq_sub] at h
  exact h

lemma mix_inside (hL : 0 < p.L) (h : Range p R C e w y) (h' : Range p R C e' w' y')
    (x : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    mix (value p w x,value p y x,e) (value p w' x,value p y' x,e') s ∈ domain R := by
  have he := (h.mix h' hs).inside hL x
  simp only [arg,mix,value_add hL,value_smul] at he
  exact he

end FoldExit.Tails
