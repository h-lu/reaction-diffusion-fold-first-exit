module

public import Solution.Injection.StableResidual

@[expose] public section

/-! # Mass and pointwise bounds in terms of one free envelope -/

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

def integralCost (γ L : ℝ) := transfer γ L * (forcingCost γ L + L)
def slowCost (γ L : ℝ) := L*integralCost γ L + L
def fastCost (γ L : ℝ) := 2/γ*(L*slowCost γ L + forcingCost γ L)

lemma integralCost_pos (hγ : 0 < γ) (hL : 0 ≤ L) : 0 < integralCost γ L :=
  mul_pos (transfer_pos hγ hL) (add_pos_of_pos_of_nonneg (forcingCost_pos hγ hL) hL)

lemma slowCost_pos (hγ : 0 < γ) (hL : 0 < L) : 0 < slowCost γ L :=
  add_pos (mul_pos hL (integralCost_pos hγ hL.le)) hL

lemma fastCost_pos (hγ : 0 < γ) (hL : 0 < L) : 0 < fastCost γ L :=
  mul_pos (by positivity) (add_pos (mul_pos hL (slowCost_pos hγ hL)) (forcingCost_pos hγ hL.le))

lemma Motion.rest_mass (H : Motion h x y ε T) (hk : k ≤ p.h-1+2) (hz : boundsHeat p x y k ε T Z) :
    mass ε T (fun t => component p k (restU p m x y ε) t + component p k (restV p m x y ε) t) ≤
      integralCost (dissipation p B.b) h.L * mass ε T Z := by
  refine ((H.forced hk hz).total h.width H.width).trans_eq ?_
  rw [mass_left,mass_left,integralCost]; ring

lemma Motion.rest_slow (H : Motion h x y ε T) (hk : k ≤ p.h-1+2) (hz : boundsHeat p x y k ε T Z)
    (ht : t ∈ Icc 0 T) :
    component p k (restV p m x y ε) t ≤ slowCost (dissipation p B.b) h.L * mass ε T Z := by
  refine ((H.forced hk hz).slow_uniform h.width H.width ht).trans_eq ?_
  rw [mass_left,mass_left,slowCost,integralCost]; ring

lemma Motion.rest_fast (H : Motion h x y ε T) (hk : k ≤ p.h-1+2) (hz : boundsHeat p x y k ε T Z)
    (ha : 0 ≤ A) (hm : mass ε T Z ≤ A) (hb : ∀ s ∈ Icc 0 T, Z s ≤ A)
    (ht : t ∈ Icc 0 T) :
    component p k (restU p m x y ε) t ≤ fastCost (dissipation p B.b) h.L * A := by
  have hL := h.W.bound.pos
  have hf := forcingCost_pos h.W.slope hL.le
  have hs := slowCost_pos h.W.slope hL
  unfold fastCost
  rw [mul_assoc,add_mul]
  refine (H.forced hk hz).fast_uniform (by positivity) ?_ ht
  intro s hs'
  rw [mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left ((H.rest_slow hk hz hs').trans
    (mul_le_mul_of_nonneg_left hm hs.le)) hL.le)
    (mul_le_mul_of_nonneg_left (hb s hs') hf.le)

end FoldExit.Injection
