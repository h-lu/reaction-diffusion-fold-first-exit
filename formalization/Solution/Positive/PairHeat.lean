module

public import Solution.Relaxation.WaveData

@[expose] public section

/-! # Mild equations on the product of two spatial fields -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Positive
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
open FoldExit.Injection
variable {u' v' z z' ξ η : X} {u₁ v₁ : ℝ → X} {N₀ : ℕ} {τ : ℝ}
variable {D₀ : ℝ} {F₁ G₁ F₂ G₂ : ℝ → ℝ} {a₁ b₁ : ℝ → X} {y₀ : X}
open FoldExit.Impulse
open FoldExit.Deep FoldExit.SmoothInput
variable {σ : ℝ} {X₁ X₂ : ℝ → X}
variable {ys : ℕ → Input} {tr : ∀ i : ℕ, Kick.Trial p (e i) (τ/e i) w}
open FoldExit.Kick FoldExit.Recovery
variable {R₀ : ℝ} {ψ : Reaction}
open FoldExit.Regularize
variable {z₁ z₂ : ℝ → X}
variable {seqU : ℕ → ℝ → X}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m}
variable {lam : Option ℝ} {hl : 0 < p.L}
open FoldExit.Relaxation
variable {d₁ d₂ T₀ T₁ d₀ : ℝ} {a₀ b₀ : Input} {r₀ : Run}
  {Y₁ Y₂ F₀ G₀ : ℝ → Input} {A₀ A₁ : ℝ → Input →L[ℝ] Input}

def pairHeat (p : Model) (ε t : ℝ) (x : Input) : Input :=
  (heat p (1*t) x.1,heat p (ε*t) x.2)

lemma pair_integrable (p : Model) (he : 0 ≤ ε) (hc : ContinuousOn F₀ (Icc s T))
    (ht : t ∈ Icc s T) :
    IntervalIntegrable (fun r => pairHeat p ε (t-r) (F₀ r)) volume s t := by
  have h (D : ℝ) (hd : 0 ≤ D) (g : ℝ → X) (hg : ContinuousOn g (Icc s T)) :
      ContinuousOn (fun r => heat p (D*(t-r)) (g r)) (Icc s t) :=
    continuousOn_heat_apply_pair p (by fun_prop) (fun _ hr => mul_nonneg hd (sub_nonneg.mpr hr.2))
      (hg.mono (Icc_subset_Icc_right ht.2))
  exact ((h 1 zero_le_one _ hc.fst).prodMk (h ε he _ hc.snd)).intervalIntegrable_of_Icc ht.1

lemma pair_split (p : Model) (he : 0 ≤ ε) (hc : ContinuousOn F₀ (Icc s T))
    (ht : t ∈ Icc s T) :
    (∫ r in s..t, pairHeat p ε (t-r) (F₀ r)) =
      (∫ r in s..t, heat p (1*(t-r)) (F₀ r).1, ∫ r in s..t, heat p (ε*(t-r)) (F₀ r).2) := by
  have hi := pair_integrable p he hc ht
  exact Prod.ext ((ContinuousLinearMap.fst ℝ X X).intervalIntegral_comp_comm hi).symm
    ((ContinuousLinearMap.snd ℝ X X).intervalIntegral_comp_comm hi).symm

lemma pair_contraction (p : Model) (he : 0 ≤ ε) (ht : 0 ≤ t) (x y : Input) :
    ‖pairHeat p ε t x - pairHeat p ε t y‖ ≤ ‖x-y‖ :=
  max_le (le_trans (heat_difference p (mul_nonneg zero_le_one ht) x.1 y.1) (le_max_left _ _))
    (le_trans (heat_difference p (mul_nonneg he ht) x.2 y.2) (le_max_right _ _))

lemma pair_cont (p : Model) (he : 0 ≤ ε) (hs : s ≤ T) (x : Input)
    (hc : ContinuousOn F₀ (Icc s T)) :
    ContinuousOn (fun t => pairHeat p ε (t-s) x +
      ∫ r in s..t, pairHeat p ε (t-r) (F₀ r)) (Icc s T) := by
  have hu := continuousOn_duhamel p zero_le_one hs hc.fst
  have hv := continuousOn_duhamel p he hs hc.snd
  have hh : ContinuousOn (fun t => pairHeat p ε (t-s) x) (Icc s T) :=
    (continuousOn_heat_apply_pair p (A:=Icc s T) (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
      (fun _ ht => mul_nonneg zero_le_one (sub_nonneg.mpr ht.1)) continuousOn_const).prodMk
    (continuousOn_heat_apply_pair p (A:=Icc s T) (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
      (fun _ ht => mul_nonneg he (sub_nonneg.mpr ht.1)) continuousOn_const)
  apply hh.add
  refine (hu.prodMk hv).congr ?_
  intro t ht
  exact pair_split p he hc ht

structure PairMild (p : Model) (ε s T : ℝ) (x : Input) (F Y : ℝ → Input) : Prop where
  pos : 0 < ε
  time : s ≤ T
  cont : ContinuousOn Y (Icc s T)
  source : ContinuousOn F (Icc s T)
  eqn : ∀ t ∈ Icc s T, Y t = pairHeat p ε (t-s) x +
    ∫ r in s..t, pairHeat p ε (t-r) (F r)

lemma PairMild.start (P : PairMild p ε s T x F₀ Y₁) : Y₁ s = x := by
  simpa [pairHeat,heat_zero] using P.eqn s (left_mem_Icc.mpr P.time)

end FoldExit.Positive
