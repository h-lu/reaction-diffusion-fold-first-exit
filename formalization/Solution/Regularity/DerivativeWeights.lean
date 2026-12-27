module

public import Solution.Regularity.ParityEnergy

@[expose] public section

/-! # Integer spectral moments from the two Parseval identities -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Regularity
open FoldExit.Spectral

open MeasureTheory
variable {p : Model} {f g u v : ℝ → ℝ} {w y : X} {D A B C M R K L t s : ℝ}
    {k i j n N : ℕ} {b : Bool}
variable {r : Reaction} {e : ℝ}

def swap (b : Bool) : ℕ → Bool
  | 0 => b
  | i+1 => !(swap b i)

lemma parity_weights (hL : 0 < p.L) (hp : parity p b f)
    (hd : ∀ j < k, Differentiable ℝ (iteratedDeriv j f))
    (hc : ∀ j ≤ k, Continuous (iteratedDeriv j f)) :
    parity p (swap b k) (iteratedDeriv k f) ∧ ∀ i,
    component p (swap b k) (iteratedDeriv k f) i ^ 2 = μ p i ^ k * component p b f i ^ 2 := by
  induction k with
  | zero => simpa only [swap,iteratedDeriv_zero,pow_zero,one_mul] using
      And.intro hp (fun i : ℕ => (rfl : component p b f i ^ 2 = component p b f i ^ 2))
  | succ k ih =>
    obtain ⟨hp',he⟩ := ih (fun j hj => hd j (Nat.lt_succ_of_lt hj))
      (fun j hj => hc j (Nat.le_succ_of_le hj))
    have hh := hd k (Nat.lt_succ_self _)
    have ht := hc (k+1) le_rfl
    rw [iteratedDeriv_succ] at ht ⊢
    refine ⟨hp'.derivative hh,fun i => ?_⟩
    rw [swap,derivative_sq hL hp' hh ht,he,pow_succ' (μ p i) k,mul_assoc]

lemma energy_moment (hL : 0 < p.L) (hp : parity p b f) (h : EnergyJet p k f A D) :
    Summable (fun i => μ p i ^ k * component p b f i ^ 2) ∧
    ∑' i, μ p i ^ k * component p b f i ^ 2 ≤ (A*D^k)^2 := by
  obtain ⟨_,he⟩ := parity_weights hL hp h.2.2.2 (fun j hj => (h.2.2.1 j hj).1)
  obtain ⟨hc,hb⟩ := h.2.2.1 k le_rfl
  simp_rw [← he]
  exact ⟨(parseval hL _ hc).1,(parseval hL _ hc).2.trans_le hb⟩

lemma derivative_moment (hL : 0 < p.L) (hp : parity p false f)
    (hf : Differentiable ℝ f) (h : EnergyJet p k (deriv f) A D) :
    Summable (fun i => μ p i ^ (k+1) * component p false f i ^ 2) ∧
    ∑' i, μ p i ^ (k+1) * component p false f i ^ 2 ≤ (A*D^k)^2 := by
  have he := energy_moment hL (hp.derivative hf) h
  simpa only [derivative_sq hL hp hf h.base.1,pow_succ,mul_assoc] using he

end FoldExit.Regularity
