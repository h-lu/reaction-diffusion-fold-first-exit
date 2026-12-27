module

public import Solution.Wave.MeanSquare

@[expose] public section

/-! # A positive fast contribution to the mean velocity -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Wave
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate MeasureTheory
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t s T C c K E : ℝ} {n k : ℕ} {x y : Input} {m : Family} {z z' : Contact}
    {r r' : Run} {v w : X} {u u' f g : ℝ → X} {d : ℝ → ℝ}
variable {R L M a b δ α l σ : ℝ} {u₀ v₀ : X}

def meanState (u v : X) (e : ℝ) : Point := (avg u,avg v,e)
def pointState (p : Model) (u v : X) (e x : ℝ) : Point := (value p u x,value p v x,e)

structure Range (p : Model) (u v : X) (e R : ℝ) : Prop where
  mean : ‖meanState u v e‖ < R
  point : ∀ x ∈ domK p, ‖pointState p u v e x‖ < R

lemma Range.safe (h : Range p v w e R) (hL : 0 < p.L) (hc : ScalarWindow p R M) :
    FoldExit.safe p e v w :=
  safe_of_regular_range hL fun x hx => hc.diff _ (h.point x hx)

lemma value_fluct (hL : 0 < p.L) (u : X) (x : ℝ) :
    value p (Q u) x = value p u x - avg u := by
  rw [Q,value_sub' hL,Spectral.value_flat]

lemma subtract_affine (hL : 0 < p.L) (u v w : X) (k : ℝ) (D : Point →L[ℝ] ℝ)
    (h : ∀ x ∈ domK p, value p (Q u) x ^ 2/4 - M*value p (Q v) x ^ 2 ≤
      value p w x - k - D (value p (Q u) x,value p (Q v) x,0)) :
    spatial p 0 (Q u) ^ 2/4 - M*spatial p 0 (Q v) ^ 2 ≤ avg w - k := by
  let W := w - flat k - (D (1,0,0) • Q u + D (0,1,0) • Q v)
  have hm : avg W = avg w - k := by
    change avgCLM W = avg w - k
    unfold W
    rw [map_sub,map_sub,map_add,map_smul,map_smul]
    change avg w - avg (flat k) - (D (1,0,0) • avg (Q u) + D (0,1,0) • avg (Q v)) = _
    rw [avg_flat,avg_Q,avg_Q,smul_zero,smul_zero,add_zero,sub_zero]
  rw [← hm]
  apply mean_from_squares hL
  intro x hx
  refine (h x hx).trans_eq ?_
  have he (a b : ℝ) : D (a,b,0) = D (1,0,0)*a + D (0,1,0)*b := by
    rw [show (a,b,(0:ℝ)) = a • ((1,0,0) : Point) + b • ((0,1,0) : Point) by ext <;> simp]
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm a,mul_comm b]
  unfold W
  rw [he,value_sub' hL,value_sub' hL,Spectral.value_flat,value_add hL,value_smul,value_smul]

lemma mean_speed (hL : 0 < p.L) (hc : ScalarWindow p R M) (h : Range p v w e R) :
    spatial p 0 (Q v)^2/4 - (M^2+M)*spatial p 0 (Q w)^2 ≤
      avg (F p n e v w) - p.f (avg v,avg w,e) := by
  rw [F,avg_project]
  apply subtract_affine hL _ _ _ _ (fderiv ℝ p.f (meanState v w e))
  intro x hx
  have hs := h.safe hL hc
  rw [value_fluct hL,value_fluct hL,reaction_value (f := p.f) hL
    (fun x hx => (contDiffAt_f_reaction (hs.1 x hx).1).continuousAt) hs.2.1 hx]
  exact hc.lower h.mean (h.point x hx)

end FoldExit.Wave
