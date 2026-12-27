module

public import Solution.ReducedError.LowerConvexity

@[expose] public section

/-! # Comparison of lower roots at the same slow mean -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.ReducedError
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner hiding amplitude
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
open FoldExit.Dual
variable {F G H U₁ V₁ F₁ G₁ : ℝ → ℝ} {σ τ η₀ : ℝ}
open FoldExit.Convolution
variable {P : ℝ × ℝ → Prop} {B₁ B₂ A₁ A₂ : ℝ}
variable {i₁ i₂ : Kind}
variable {I : Branch}
open FoldExit.Leakage
open FoldExit.Recovery
variable {z' : Contact} {g₀ : Chart}
variable {gp : GraphParams p} {fc : FoldChartParams p} {n' : ℕ} {a' : ℝ}

abbrev low (ip : IncomingParams p) (n : ℕ) (y : X) := (buildChart ip.rp.fc n).low y
abbrev lowerAt (ip : IncomingParams p) (n : ℕ) (y : X) := (buildChart ip.rp.fc n).lower y

structure Root (ip : IncomingParams p) (n : ℕ) (y : X) (t : ℝ) : Prop where
  branch : onLower p n (buildChart ip.rp.fc n) y
  equil : Equilibrium ip n (low ip n y) (lowerAt ip n y) y
  height : t/8 ≤ (buildChart ip.rp.fc n).height y

def defect (ip : IncomingParams p) (n n' : ℕ) (y : X) :=
  ‖FoldExit.F p n 0 (lowerAt ip n y) y - FoldExit.F p n' 0 (lowerAt ip n y) y‖

lemma Root.ordered (h : Root ip n y t) (h' : Root ip n' y' t)
    (hd : defect ip n n' y ≤ δ) (hm : avg y = avg y')
    (hle : low ip n y ≤ low ip n' y') :
    Real.sqrt t * (low ip n' y'-low ip n y) ≤
      12*(ip.rp.fc.fb.C_z*‖y-y'‖+2*δ) := by
  have hp : proj n' (Q y') = Q y' := by rw [proj_Q_comm,h'.branch.1.1]
  have hv := h.equil.vertical hp (avg_Q _) h'.branch.1.2.2 hd
  have hq : ‖Q y'-Q y‖ ≤ ‖y-y'‖ := by
    rw [← QCLM_eq_Q,← QCLM_eq_Q,← map_sub,QCLM_eq_Q,norm_sub_rev y]
    exact norm_Q_le _
  have hl := lower_drop h'.branch h'.height h.equil.coord hle
  rw [hm] at hv
  unfold low at *
  linarith only [hl,(abs_le.mp hv).1,mul_le_mul_of_nonneg_left hq ip.rp.fc.fb.hC_z_pos.le]

lemma Root.both (h : Root ip n y t) (h' : Root ip n' y' t)
    (hd : defect ip n n' y ≤ δ) (hd' : defect ip n' n y' ≤ δ)
    (hm : avg y = avg y') :
    Real.sqrt t * |low ip n y-low ip n' y'| ≤
      12*(ip.rp.fc.fb.C_z*‖y-y'‖+2*δ) := by
  rcases le_total (low ip n y) (low ip n' y') with hle|hle
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hle)]
    exact h.ordered h' hd hm hle
  rw [abs_of_nonneg (sub_nonneg.mpr hle),norm_sub_rev]
  exact h'.ordered h hd' hm.symm hle

def rootCost (ip : IncomingParams p) :=
  2*(12*(ip.rp.fc.fb.C_z+2)+(μ p 1)⁻¹*(1+ip.L_F_e))

lemma rootCost_pos (ip : IncomingParams p) : 0 < rootCost ip := by
  have := ip.rp.fc.fb.hC_z_pos
  have := mu_pos ip.rp.fc.fb.hL one_pos
  have := one_pos.trans_le ip.hL_F_e_ge
  unfold rootCost
  positivity

lemma Root.fields (h : Root ip n y t) (h' : Root ip n' y' t) (ht : t ≤ 1)
    (hd : defect ip n n' y ≤ δ) (hd' : defect ip n' n y' ≤ δ) (hm : avg y = avg y') :
    Real.sqrt t * ‖lowerAt ip n y-lowerAt ip n' y'‖ ≤ rootCost ip*(δ+‖y-y'‖) := by
  have hx := h.equil.compare h'.equil hd
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hd
  have hv := norm_nonneg (y-y')
  have hz := ip.rp.fc.fb.hC_z_pos
  have hl := one_pos.trans_le ip.hL_F_e_ge
  have hi := inv_pos.mpr (mu_pos ip.rp.fc.fb.hL one_pos)
  have hy := mul_le_of_le_one_left
    (show 0 ≤ (μ p 1)⁻¹*(δ+ip.L_F_e*‖y-y'‖) by positivity) (Real.sqrt_le_one.mpr ht)
  refine (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)).trans ?_
  unfold rootCost
  linarith only [h.both h' hd hd' hm,hy,mul_nonneg hz.le hδ,hv,mul_nonneg hi.le hv,
    mul_nonneg hi.le (mul_nonneg hl.le hδ)]

end FoldExit.ReducedError
