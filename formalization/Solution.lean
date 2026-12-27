module

public import Statement
public import Solution.Memory.Passage
public import Solution.History.UniformThird
public import Solution.Wide.JointLaw
public import Solution.Profiles.Separation

public section

/-! # First exit at a reaction–diffusion fold

The five proofs use the definitions in Statement. Theorems 2.3 and 2.4
are projections of the same uniform result on the non-affine branch.
-/
namespace FoldExit

/-- Theorem 2.1. Uniform passage including the full Neumann PDE. -/
theorem theorem_2_1 (model : Model) (hyp : admissible model) :
    small model (passage model) :=
  Memory.uniform_passage hyp

/-- Theorem 2.3. All exit and synchronous observations, minimax time and reduced time. -/
theorem theorem_2_3 (model : Model) (hyp : admissible model) :
    nonAffine model (fun D f E d => sharp model D f E d) :=
  Detection.project_criterion (Profiles.joint_criteria hyp) (fun _ _ _ _ h => h.1)

/-- Theorem 2.4. Sharp uniform and fixed-input criteria, compact sets and residual failure. -/
theorem theorem_2_4 (model : Model) (hyp : admissible model) :
    nonAffine model (fun D f _ d => targets model D f d) :=
  Detection.project_criterion (Profiles.joint_criteria hyp) (fun _ _ _ _ h => h.2)

/-- Proposition 2.5. Coefficient comparisons for finite d and the affine exception. -/
theorem proposition_2_5 (model : Model) (hyp : admissible model) :
    small model (comparison model) :=
  History.comparison hyp

/-- Theorem 2.6. A common smooth input for all paths and both orders of limits. -/
theorem theorem_2_6 (L : ℝ) (h : ℕ) (length : 0 < L) (order : 1 ≤ h) :
    small (exampleModel L h) (limits (exampleModel L h)) :=
  Wide.smooth_example length order

end FoldExit
