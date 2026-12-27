module

public import Solution.Inner.MatchPrecision

@[expose] public section

/-! # Uniform slow field match for the actual family -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {E M : ℝ}
    {e a d L K : ℝ} {z : Contact} {x : Input} {y P : ℝ → X} {pStar : X} {n : ℕ}

def innerTrial (p : Model) (n : ℕ) (g : Chart) (z : Contact) (w : X) (e s : ℝ) :=
  trialField (κ p n g z) (ν p n g z) e z w (psi p n g z) (slowTime z e s)

def fieldDiscrepancy (p : Model) (n : ℕ) (g : Chart) (z : Contact)
    (w : X) (r : Run) (e s : ℝ) :=
  r.v (fastTime z e s) - z.v - innerTrial p n g z w e s

def entryCost (H : LayerBox ip B m E) (A : OperatorWindow ip) (M K : ℝ) :=
  |reducedCost A H.J B.b M| + (17*K + 4*(A.Gbound*(5/4)))

lemma entry_rate {Q R : ℝ} (h : Scale e a) (hK : 0 < K) (hQ : Q ≤ L) :
    R*(a^60)^(7/4:ℝ) + e*(K*(cutoffUnit e * logWeight (cutoffUnit e ^ 2) +
      e*(a^60)^(-(3/2:ℝ))) + 4*length a ^ (-(3/2:ℝ))*Q) ≤
      (|R|+(17*K+4*L))*(e*a^6) := by
  have hp := h.pos
  have h₁ := (mul_le_mul_of_nonneg_right (le_abs_self R)
    (show 0 ≤ (a^60)^(7/4:ℝ) by positivity)).trans
    (mul_le_mul_of_nonneg_left h.order_field (abs_nonneg _))
  rw [h.order_length]
  have h₂ := add_le_add (mul_le_mul_of_nonneg_left h.approach_rate hK.le)
    (mul_le_mul_of_nonneg_left hQ (show 0 ≤ 4*a^6 by positivity))
  exact (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ h.eps.le)).trans_eq (by ring)

lemma entry_match (H : LayerBox ip B m E) (A : OperatorWindow ip)
    (u : UniformPath ip B.b M) (h : Scale e a) (he : e < E)
    (hx : x ∈ ball p B) (hd : a^60 ≤ B.b/2) (hK : 0 < K)
    (h₀ : ‖Incoming.normalized (m.run n e x) (contact p n m x) e ((contact p n m x).T-a^60) -
      Real.log (a^60) • contactResidue p n (m.graph n) (contact p n m x) - pStar‖ ≤
      K*(cutoffUnit e * logWeight (cutoffUnit e ^ 2) + e*(a^60)^(-(3/2:ℝ)))) :
    ‖fieldDiscrepancy p n (m.graph n) (contact p n m x) pStar (m.run n e x) e (-length a)‖ ≤
      entryCost H A M K * e^(17/16:ℝ) := by
  let z := contact p n m x
  let g := buildChart ip.rp.fc n
  let s := z.T - a^60
  let r := m.run n e x
  have hr := H.window.entry n x hx e ⟨h.eps,he⟩
  have hc := H.window.charts n
  rw [H.window.graph] at hc h₀ ⊢
  have ht : s ∈ Icc (B.b/4) z.T := by
    unfold s z
    exact ⟨by linarith only [hd,hr.red.lo],sub_le_self _ (pow_nonneg h.pos.le _)⟩
  have hf := u.expansion hr.red hr.tube hc A hr.hb.1 hr.time ht
  dsimp only [s,z] at hf
  rw [sub_sub_cancel] at hf
  have hk : 1/4 ≤ κ p n g z := by unfold g z; linarith only [hr.tube.k]
  have hν := (u.near hr.red).1.1
  have hψ : ‖psi p n g z‖ ≤ A.Gbound*(5/4) := by
    rw [← hr.red.contact_slope hc]
    exact (hr.red.field _ (right_mem_Icc.mpr hr.red.red.1.le)).slope_norm A hc
  have hb := field_match (z := z) (w := pStar) (q := psi p n g z) (u := r.v (s/e))
    (f := z.path s) hk hν h.eps h.long h.overlap.symm hf h₀
  rw [← h.precision,fieldDiscrepancy,fastTime,h.gap]
  exact hb.trans (entry_rate h hK hψ)

end FoldExit.Inner
