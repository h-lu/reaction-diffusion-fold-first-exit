module

public import Solution.Estimate.Subtract
public import Solution.Entry.Successful

public section

/-! # The two joint estimates from coefficient control at finite index -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Estimate
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {D : Box} {n k j d : ℕ} {m : Family} {x y : Input}
    {u v w : Exit} {α β s t c C e E r K L M : ℝ} {a b : Terms} {A : Airy} {F : ℕ → Input → Exit}

theorem finite_bounds (hh : 1 ≤ p.h) (hi : index p D = some d)
    (hE : E ≤ 1) (h : expansion p D m A F E)
    (hl : ∀ k > 0, ∀ x ∈ ball p D,
      leading (terms p k D m A F x) (terms p 0 D m A F x) ≤ L*rate p k d)
    (hk : ∀ k > 0, ∀ x ∈ ball p D, size (F k x-F 0 x) ≤ K/q p k^p.h) :
    finiteBounds p D m A F E d := by
  obtain ⟨C,hC,hb⟩ := expansion_bound h
  let M := max L (max K (2*C))
  have h₁ : L ≤ M := le_max_left _ _
  have h₂ : K ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : 2*C ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hp : 0 < M := (by positivity : 0 < 2*C).trans_le h₃
  refine ⟨M,hp,M*3,by positivity,?_⟩
  intro k hn x hx a b r
  refine ⟨(hl k hn x hx).trans (mul_le_mul_of_nonneg_right h₁ (rate_pos p k d).le),?_⟩
  intro e he u
  have ht : e ∈ Ioc (0:ℝ) 1 := ⟨he.1,he.2.le.trans hE⟩
  exact ⟨finite_error ht ((hb k x hx).2 e he) ((hb 0 x hx).2 e he)
      (hl k hn x hx) (hk k hn x hx) h₁ h₂ h₃,
    (mul_le_mul_of_nonneg_left (joint_weights hh (Entry.index_lt_three hi) k ht) hp.le).trans_eq
      (mul_assoc _ _ _).symm⟩

end FoldExit.Estimate
