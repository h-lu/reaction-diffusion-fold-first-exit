# Airy delay and sharp Galerkin resolution for first exit at a reaction-diffusion fold

This Lean 4 development proves five results from Section 2 of
[Haibo Lu’s paper](https://github.com/h-lu/reaction-diffusion-fold-first-exit/blob/d0b2e7a2481b1cedecef24d025d03a8630580037/first-exit.pdf).
The problem asks when a slow passage through a fold first reaches a prescribed
level of the fast mean, and how accurately a finite cosine expansion predicts
that event. The exit data consist of the slow time, the slow field and the
fast field at the first hit.

## Proved statements

The five declarations in [Solution.lean](Solution.lean) use the namespace
`FoldExit`. Their definitions and quantifiers are in
[Statement.lean](Statement.lean).

| Paper | Declaration | Content and proof entry point |
| --- | --- | --- |
| Theorem 2.1 | `FoldExit.theorem_2_1` | [Uniform passage](Solution/Memory/Passage.lean) for the PDE and its truncations, tracking, the Airy regime, the exit expansion and an example of dependence on the initial fast field. |
| Theorem 2.3 | `FoldExit.theorem_2_3` | [Sharp bounds](Solution/Profiles/Separation.lean) for reduced time, five observations and deterministic time prediction from the two projected inputs. |
| Theorem 2.4 | `FoldExit.theorem_2_4` | [Resolution criteria](Solution/Detection/CriteriaTransfer.lean) for uniform and fixed-input accuracy along joint sequences, including compact subsets, residual failure and power tolerances. |
| Proposition 2.5 | `FoldExit.proposition_2_5` | [Coefficient estimates](Solution/History/UniformThird.lean) for finite indices and the local affine exception, including the analytic case at zero parameter. |
| Theorem 2.6 | `FoldExit.theorem_2_6` | [Path dependence](Solution/Wide/JointLaw.lean) of normalized errors for one smooth input and one increasing rank sequence, including both orders of iterated limits. |

The cosine coefficients use weighted real square-summable coordinates.
Rank zero denotes the full Neumann PDE. Positive rank `N` keeps modes
`0` through `N − 1`, including the mean. The first-hit condition requires
strict inequality at every earlier time and a solution extending past the hit.

Theorems 2.3 and 2.4 are projections of the same
[`Profiles.joint_criteria`](Solution/Profiles/Separation.lean) result.
Each starts from an admissible model and classifies the local affine
exception at zero parameter by the absence of a finite index. Definition 2.2
tests three second derivatives as germs at entry. For each finite index, the
joint proof supplies one family of solutions for both conclusions.

The five observations are the exit time, slow field at exit, complete exit
triple and two simultaneous field errors measured through the earlier hit.
Theorem 2.3 uses a capped time contribution to the simultaneous errors. Its
lower estimates allow witnesses depending on rank and parameter. Theorem 2.4
asks when the error divided by a vanishing tolerance tends to zero. This
holds uniformly exactly when the uncapped scale divided by the tolerance
tends to zero. It holds for every fixed input exactly when that ratio is bounded.

This development targets the five core Section 2 results listed above. The paper includes separate computational materials reproducing its numerical illustrations.

## Build and inspect

Use the Lean release in [lean-toolchain](lean-toolchain) and run these commands
from the directory containing [lakefile.toml](lakefile.toml). The manifest pins
Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and fixes its transitive
dependencies. The first build needs access to the pinned packages or populated
dependency caches.

```sh
sha256sum --check --quiet SHA256SUMS
export LEAN_NUM_THREADS=1
lake build
lake build Solution.Outgoing.Third
```

The last command checks an additional source module outside the import closure
of `Solution`. To use the proved results, import `Solution` in a separate file.

```lean
module

public import Solution

public section

#check FoldExit.theorem_2_1
#check FoldExit.theorem_2_3
#check FoldExit.theorem_2_4
#check FoldExit.proposition_2_5
#check FoldExit.theorem_2_6
```

## Verification scope

[Challenge.lean](Challenge.lean) is the independent comparison side. It repeats
the definitions and contains five intentional `sorry` placeholders, so building
it emits warnings. The proof side imports `Statement` and supplies all five
proofs. Keep `Challenge` and `Solution` in separate Lean environments because
they declare the same names. [comparator.json](comparator.json) specifies the
targets and permits only `propext`, `Quot.sound` and `Classical.choice`.

Local validation with Lean 4.36.0 covered all 1,435 Lean files. A separate
module imported `Solution` and used all five declarations at their stated
types. Each theorem and its type depend only on the three permitted axioms.
LeanChecker, Con-Ron in verified mode and NanoDa accepted the same proof
export. [Official GitHub mechanical-verification CI](https://github.com/h-lu/reaction-diffusion-fold-first-exit/actions/workflows/lean.yml) tracks the separate protected comparison for these five targets.

## Citation and licenses

Haibo Lu, *Airy delay and sharp Galerkin resolution for first exit at a
reaction-diffusion fold*, version 1.0.0, 24 December 2026.
[DOI 10.5281/zenodo.25596141](https://doi.org/10.5281/zenodo.25596141) ·
[Hexagon 2612.07129v1](https://hexagonmath.org/2612.07129v1).

See [LICENSE-SCOPE.md](LICENSE-SCOPE.md) for the Apache-2.0 license of the
original Lean code, the reused Airy and ODE source files, and the unchanged
terms of the paper.
