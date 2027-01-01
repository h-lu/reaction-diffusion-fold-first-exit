# Airy delay and sharp Galerkin resolution for first exit at a reaction-diffusion fold

[![Official mechanical verification CI](https://github.com/h-lu/reaction-diffusion-fold-first-exit/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/reaction-diffusion-fold-first-exit/actions/runs/52044258246)

**Formalization scope:** Theorems 2.1, 2.3, 2.4 and 2.6, and Proposition 2.5: all five core Section 2 results passed official verification. [official run](https://github.com/h-lu/reaction-diffusion-fold-first-exit/actions/runs/52044258246).

**Haibo Lu · Shanghai Institute of Technology · 24 December 2026**

[Zenodo DOI 10.5281/zenodo.25596141](https://doi.org/10.5281/zenodo.25596141) · [Hexagon 2612.07129v1](https://hexagonmath.org/2612.07129v1) · [Read the 67-page paper](first-exit.pdf) · [Download LaTeX](first-exit.tex) · [Frozen paper and reproducibility archive](first-exit-roadmap-source.zip) · [Detailed reproduction instructions](REPRODUCIBILITY.md)

## What problem does this paper solve?

When a slowly changing system reaches a fold, its attracting equilibrium disappears. Yet its actual trajectory may remain nearby for a while before jumping away. This delay is familiar in ordinary differential equations. In a reaction–diffusion equation, however, the state is an entire spatial field: arbitrarily many spatial modes can influence when the jump takes place and what the fields look like at exit.

The central question is **how many spatial modes must a Galerkin approximation retain to predict the first exit of the full PDE, as the fast–slow time-scale ratio tends to zero?** A fixed finite-dimensional approximation alone cannot answer this question.

The starting point is Engel, Hummel, Kuehn, Popović, Ptashnyk and Zacharis's work on geometric singular perturbation theory for a reaction–diffusion fold (*Nonlinearity*, reference [2] of the paper). Their Theorem 4.3 establishes passage through the fold for fixed Galerkin rank under its hypotheses. Here we study the first-exit map of the PDE itself, estimates uniform across Galerkin ranks, and the optimal resolution required in the joint limit.

![Geometry of entry, reduced fold, delayed first hit](docs/figures/geometry.png)

*Figure 1 (paper, p. 2). The dashed path tracks attracting equilibria to the reduced fold. The solid path for a positive time-scale ratio reaches the exit section later. The vertical gap in the slow variable measures the delay. This is a geometric schematic, not a numerical trajectory.*

## Mathematical setup

On a fixed interval $I=(-L/2,L/2)$, with homogeneous Neumann boundary conditions, the two fields satisfy

$$
\begin{aligned}
u_t&=\Delta u+u^2-v+H^u(u,v,\varepsilon),\\
v_t&=\varepsilon\left[\Delta v-1+Qg(u,v,\varepsilon)\right],
\end{aligned}
$$

where $Qz=z-\langle z\rangle$ removes the spatial mean. Here $u$ is the fast field, $v$ the slow field, $\varepsilon>0$ the time-scale ratio, and $\theta=\varepsilon t$ the slow time. The initial fields vary independently in small spectral Sobolev balls of order $h\ge1$ with fixed slow mean $b_0$. The paper assumes smooth reactions and the local fold conditions in Section 2.

Let $a=\langle u\rangle$ be the fast mean. The first exit is its first upward hit of a fixed level $\rho>0$. At Galerkin rank $N$ retain the modes $0,\ldots,N-1$; $N=\infty$ denotes the full PDE. The exit records the time and both spatial fields:

$$
E_N^\varepsilon=(\theta_{e,N},v_{e,N},u_{e,N}).
$$

## Main mathematical results

### 1. Uniform first-exit expansion (Theorem 2.1)

The first hit exists and is transverse, with a precise expansion

$$
\theta_{e,N}=T_N+\varepsilon^{2/3}D_N
+\varepsilon\log(\varepsilon^{-1/3})J_N
+\varepsilon C_{T,N}+O(\varepsilon^{17/16}).
$$

Here $T_N$ is the reduced fold time; $D_N>0$ is determined by the first Airy zero, fast curvature and reduced velocity at contact. The time and both $H^1$ exit fields admit expansions with uniform remainders for the PDE and every Galerkin rank.

### 2. Sharp Galerkin error and optimal resolution (Theorems 2.3–2.4)

For the non-affine-feedback case characterized in the paper, there is a reaction-dependent index $d\in\{0,1,2\}$. The worst-case time error and exit-triple error have the sharp order

$$
R(N,\varepsilon)=N^{-2h-2}\bigl(N^{-2d}+\varepsilon\bigr).
$$

More precisely, with the suprema taken over the entrance balls,

$$
\sup |\theta_{e,N}-\theta_{e,\infty}|
\asymp \sup\|E_N^\varepsilon-E_\infty^\varepsilon\|
\asymp R(N,\varepsilon).
$$

This includes matching lower bounds, not only an upper estimate for one Galerkin algorithm. Given a target error scale $\tau\downarrow0$ while $N\to\infty$ and $\varepsilon\downarrow0$:

- Uniform error $o(\tau)$ over the entire input ball holds **if and only if** $R=o(\tau)$.
- Error $o(\tau)$ for every fixed input holds **if and only if** $R=O(\tau)$.

For the exit time, the order is also optimal among deterministic predictors that see the same two projections of the initial fields. The affine exceptional case is treated separately in the manuscript.

### 3. A genuine order-of-limits effect (Theorem 2.6)

The unscaled exit triple converges in every joint limit. But the normalized truncation error can remember the relative speed of the two limits. For the explicit reaction pair $f=u^2-v$, $g=uv^2$, the paper constructs smooth input and ranks for which the scaled exit error depends on the limit of

$$
\varepsilon(N\pi/L)^2.
$$

Taking the rank limit first or the small-parameter limit first yields distinct limiting corrections in both exit time and the first nonconstant slow mode. This explains why convergence alone cannot determine resolution at finer scales.

## Lean 4 formalization



The five core Section 2 results are formalized in Lean 4.36.0 with pinned Mathlib, in the [formalization project](formalization/README.md). The exact statement definitions and quantifiers are in [Statement.lean](formalization/Statement.lean), and the proof declarations are in [Solution.lean](formalization/Solution.lean).

| Paper result | Lean declaration | Mathematical contribution |
| --- | --- | --- |
| Theorem 2.1 | `FoldExit.theorem_2_1` | Uniform first passage and exit expansion for the PDE and Galerkin truncations, including the Airy regime. |
| Theorem 2.3 | `FoldExit.theorem_2_3` | Matching sharp orders for five exit observations and deterministic time prediction from the retained initial modes. |
| Theorem 2.4 | `FoldExit.theorem_2_4` | Necessary and sufficient resolution criteria along joint small-parameter/high-rank sequences, both uniformly over the entrance ball and for each fixed input. |
| Proposition 2.5 | `FoldExit.proposition_2_5` | Finite-index coefficient estimates and the local affine exceptional case. |
| Theorem 2.6 | `FoldExit.theorem_2_6` | Path dependence of normalized errors and distinct iterated limits for a common smooth input and increasing ranks. |

A fresh local build checked all **1,435 Lean source modules**. The five proof declarations and their types use exactly the three standard axioms `propext`, `Quot.sound` and `Classical.choice`. LeanChecker, Con-Ron (verified mode) and NanoDa independently accepted the same proof export; 572 additional migrated modules were replayed separately by LeanChecker. The official CI badge above tracks the separate GitHub mechanical-verification workflow for this repository.

The [Lean README](formalization/README.md) describes the theorem statements, source correspondence, dependency pins and reproducible build commands. The [comparison configuration](formalization/comparator.json) specifies all five target names. [License scope](LICENSE-SCOPE.md) distinguishes the original Lean code (Apache-2.0), preserved upstream notices and the original CC BY 4.0 manuscript.

## How the proofs work

The proof roadmap in Section 1.1 (p. 2) answers three questions.

**A. What determines the delay? (Sections 3–6.)** Solve the stationary elliptic problem near the fold. Only one fast direction loses stability. The rescaled motion has a scalar Riccati leading equation and an Airy-function solution selected by tracking the attracting branch. Match this local solution to the outgoing fast orbit using the increasing fast mean as a time coordinate, so that the expansion remains valid all the way to the actual exit section.

![Airy profile and inverse-time matching](docs/figures/inverse.png)

*Figure 7 (p. 25). The Airy trajectory determines the leading delay; inverse time and the outgoing frozen travel time are used to reach the prescribed exit.*

**B. How far can omitted modes move the exit? (Sections 7–9.)** Compare the PDE and Galerkin evolutions from the same entrance. Backward adjoint estimates capture the part of the initial truncation error that survives diffusion. During the fast jump, compare trajectories at equal fast means rather than only at equal times, separating time shifts from field differences.

**C. Why are these bounds optimal? (Sections 8–11.)** Two initial fields agreeing in every retained mode are indistinguishable to any predictor using only those modes. Omitted modes $N$ and $N+m$ can multiply to generate a retained low mode $m$. The exit-map response to these perturbations supplies the matching lower bounds; comparing slow diffusion with fast relaxation then identifies the order-of-limits mechanism.

![High-mode interaction and competing diffusion time scales](docs/figures/modes.png)

*Figure 10 (p. 41). The omitted modes 6 and 8 generate the retained mode 2 through their product. Their fast and slow diffusion factors evolve on distinct time scales. This is the mechanism by which fine spatial structure can alter a coarse exit prediction.*

## See the actual solution

The following numerical example uses the paper's equation (C.1), with

$$
u_t=u_{xx}+u^2+0.8u^3-v,\qquad
v_t=\varepsilon\left[v_{xx}-1+Q((1+60u)v^2)\right].
$$

The interval is $(-\pi/2,\pi/2)$, $\varepsilon=8\times10^{-6}$, and the entrance is a nonconstant slow profile $w=0.04-0.023e_1+0.006e_2$ with its rank-12 attracting fast equilibrium. All projections use this same entrance.

![Computed spatiotemporal fast and slow fields](docs/figures/fields.png)

*Figure 2 (p. 6), computed rank-24 solution. Left: full space–time evolution of the fast and slow fields. Right: magnified passage at reduced contact and first exit. The fast field changes sign at different times across the interval. At first hit its mean is 0.12, but its endpoint values are approximately 0.1583 and 0.0786. The spatial profile is not captured by the mean alone.*

![Exit time and spatial field error versus retained modes](docs/figures/resolution.png)

*Figure 12 (p. 50). The number of retained modes changes both the predicted exit time and the exit-field accuracy. The graphs compare numerical finite-rank solutions, using rank 24 as a reference checked by rank and integration refinement. They illustrate the mechanism; the sharp uniform estimate is established by proof.*

## Reproduce and read the paper

The paper includes **14 figures and two tables**. The self-contained LaTeX source is buildable without shell escape or Python; Python is used to reproduce computations and plots.

```sh
sha256sum --check FINAL.sha256
./build.sh
./reproduce.sh
```

For software requirements, integration tolerances, source arrays and figure data, read [REPRODUCIBILITY.md](REPRODUCIBILITY.md). All figures shown above are rendered from the paper's own reproducible artwork, not newly drawn approximations.

The paper is released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [CITATION.cff](CITATION.cff) for citation information.
