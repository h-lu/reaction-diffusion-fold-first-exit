module

public import Solution.Injection.WaveBudget

@[expose] public section

/-! # One derivative of smoothing for a uniformly forced fast field -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Injection
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Packets
open FoldExit.Separation hiding mass
open FoldExit.Convolution FoldExit.LocalFlow FoldExit.Dual FoldExit.Leakage
open FoldExit.Tails MeasureTheory
variable {γ L A M T D : ℝ} {r₁ r₂ : Run} {u₀ v₀ : X} {U V f g₁ : ℝ → X}
  {P R Y Z : ℝ → ℝ} {J : Upper.Context h}
open FoldExit.Homogeneous

lemma short_gain (hK : Gain K) (ht : t ∈ Icc 0 T) (ha : 0 ≤ A) (hb : 0 ≤ C)
    (hu : mild p 0 1 0 (Icc 0 T) 0 f U) (hc : ContinuousOn f (Icc 0 T))
    (hf : ∀ s ∈ Icc 0 T, ‖lower p (k+1) (f s)‖ ≤ C)
    (hw : ∀ s ∈ Icc 0 T, ‖lower p (k+1) (U s)‖ ≤ A) :
    ‖lower p k (U t)‖ ≤ K * (2*A + 3*C) := by
  have hk := hK.1
  have hm := mild_mono hu (Icc_subset_Icc_right ht.2)
  have hc' := hc.mono (Icc_subset_Icc_right ht.2)
  rcases ht.1.eq_or_lt with h|h
  · rw [← h,hu.1,map_zero,norm_zero]
    positivity
  by_cases h₁ : t ≤ 1
  · have ht' : 1*(t-0) ≤ 1 := by simpa
    have he := lower_gain (j:=k) hK one_pos h ht' hb hm hc'
      (fun s hs => by rw [one_mul]; exact hf s ⟨hs.1,hs.2.trans ht.2⟩)
      (show ‖lower p (k+1) 0‖ ≤ 0 by simp)
    rw [mul_zero,zero_add] at he
    exact he.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hk.le)
  have hs : t-1 ∈ Icc 0 t := ⟨by linarith,by linarith⟩
  have he := lower_gain (j:=k) hK one_pos (show t-1 < t by linarith)
    (by linarith) hb (mild_restrict_right zero_le_one hs.1 hs.2 hm)
    (hc'.mono (Icc_subset_Icc_left hs.1))
    (fun s hs' => by rw [one_mul]; exact hf s ⟨hs.1.trans hs'.1,hs'.2.trans ht.2⟩)
    (hw _ ⟨hs.1,hs.2.trans ht.2⟩)
  simpa only [show 1*(t-(t-1))=1 by ring,diffusionFactor,Real.one_rpow,one_add_one_eq_two] using he

def sourceCost (γ L : ℝ) := (γ/2+γ)*fastCost γ L + L*slowCost γ L + forcingCost γ L
def gainFactor (K γ L : ℝ) := K * (2*fastCost γ L + 3*sourceCost γ L)

lemma sourceCost_pos (hγ : 0 < γ) (hL : 0 < L) : 0 < sourceCost γ L := by
  have := forcingCost_pos hγ hL.le
  have := fastCost_pos hγ hL
  have := slowCost_pos hγ hL
  unfold sourceCost; positivity

lemma gainFactor_pos (hK : Gain K) (hγ : 0 < γ) (hL : 0 < L) : 0 < gainFactor K γ L :=
  mul_pos hK.1 (add_pos (mul_pos (by norm_num) (fastCost_pos hγ hL))
    (mul_pos (by norm_num) (sourceCost_pos hγ hL)))

lemma unshifted (hγ : 0 < γ) (p : Model) (k : ℕ) (u v : X) :
    ‖lower p k v‖ ≤ ‖lower p k (v - (-γ) • u)‖ + γ * ‖lower p k u‖ := by
  have h := norm_add_le (lower p k (v - (-γ) • u)) (lower p k ((-γ) • u))
  rwa [← map_add,sub_add_cancel,map_smul,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hγ] at h

end FoldExit.Injection
