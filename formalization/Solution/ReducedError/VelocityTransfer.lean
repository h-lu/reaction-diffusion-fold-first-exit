module

public import Solution.ReducedError.StationaryData

@[expose] public section

/-! # Lossless comparison of the shape, slow drift and full contact velocity -/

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

structure DataGap (ip : IncomingParams p) (n j : ℕ) (z z' : Contact) (C : ℝ)
    : Prop extends ContactGap ip n j z z' C where
  fast : Sob p j (shapeAt ip 0 z'-shapeAt ip n z) C
  drift : Sob p j (driftAt ip 0 z'-driftAt ip n z) C
  velocity : Sob p j (z'.V-z.V) C

lemma data_gap (H : Setup ip B m E b θ I) (j l : ℕ) :
    ∃ L > (0:ℝ), ∀ {n : ℕ} {C : ℝ}, 1/q p n^l ≤ C →
      ∀ x ∈ ball p B, let z := contact p n m x
        let z' := contact p 0 m x
        ContactGap ip n (j+2) z z' C → DataGap ip n j z z' (L*C) := by
  obtain ⟨A,hA,hb⟩ := H.shapes (j+2*l)
  obtain ⟨K,hK,hd⟩ := equilibrium_tail H.W.region hA.le l
  obtain ⟨P,hP,hf⟩ := shape_change H.W.region hA.le j l
  obtain ⟨M,hm,hg⟩ := shape_source H.W.region hA.le j l
  let L := 2*(1+(μ p 1)⁻¹*(K+ip.L_F_e))
  have hμ := mu_pos ip.rp.fc.fb.hL one_pos
  have hp := one_pos.trans_le hP
  have hl := one_pos.trans_le ip.hL_F_e_ge
  have hL : 1 ≤ L := by
    unfold L
    linarith only [show 0 ≤ (μ p 1)⁻¹*(K+ip.L_F_e) by positivity]
  have hl' := one_pos.trans_le hL
  refine ⟨P*L+(1+M*L),by positivity,?_⟩
  intro n C hc x hx z z' hu
  have hC := hu.slow.nn
  have hv := hu.slow.drop (show j ≤ j+2 by omega)
  have h := input_red H.H n hx
  have h' := input_red H.H 0 hx
  have he := contact_equilibrium h
  have he' := contact_equilibrium h'
  have h₁ := hb n x hx
  have h₂ := hb 0 x hx
  have h₃ := hd (show opposite n 0 n from Or.inr ⟨rfl,rfl⟩) he'
    (h₂.slow.drop (Nat.le_add_left _ _))
  have h₄ : K/q p n^l ≤ K*C := by rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left hc hK.le
  have h₅ : ‖shapeAt ip 0 z'-shapeAt ip n z‖ ≤ L*C := by
    refine (he'.compare he (h₃.trans h₄)).trans ?_
    rw [abs_sub_comm]
    refine (mul_le_mul_of_nonneg_left (add_le_add hu.mean (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.norm hl.le)) (inv_nonneg.mpr hμ.le)))
      (by norm_num : 0 ≤ (2:ℝ))).trans_eq ?_
    unfold L
    ring
  have he₁ := le_mul_of_one_le_left hC hL
  have hu' := (hf he' he h₂ h₁ (hc.trans he₁) h₅ (hv.mono he₁)).fast
  have hv' := (hg he' he h₂ h₁ (hc.trans he₁) h₅ (hv.mono he₁)).slow
  have hw := sob_add (lap_estimate hu.slow (lap_subtract (contact_lap h') (contact_lap h))) hv'
  rw [sub_sub_sub_comm,sub_add_cancel] at hw
  have h₆ : C ≤ (1+M*L)*C :=
    le_mul_of_one_le_left hC (le_add_of_nonneg_right (by positivity))
  have h₇ : (1+M*L)*C ≤ (P*L+(1+M*L))*C :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hC
  refine ⟨(hu.drop (by omega)).mono (h₆.trans h₇),hu'.mono ?_,hv'.mono ?_,hw.mono ?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hC
  · rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hC).trans h₇
  · rw [show C+M*(L*C) = (1+M*L)*C by ring]
    exact h₇

end FoldExit.ReducedError
