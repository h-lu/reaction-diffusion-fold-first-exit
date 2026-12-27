# License scope

The original Lean code in this formalization is offered under the
[Apache License, Version 2.0](LICENSE). This covers the original statements,
definitions, proofs and module packaging. Reused sources keep their own terms
and attribution.

## Reused Lean files

The eleven Lean files in [Solution/Canard](Solution/Canard) come from
[the Canard project at revision f96ee089](https://github.com/h-lu/longest-period-canard-lienard/tree/f96ee0899e55c0bebc25655df246d970d3985dd0/Canard).
The local copies redirect imports from `Canard.*` to `Solution.Canard.*`.
The [source list and original Git blob identifiers](sources/Canard.blobs)
identify the files in this package. Their [license](Solution/Canard/LICENSE),
[scope](Solution/Canard/LICENSE-SCOPE.md) and [upstream reuse
ledger](Solution/Canard/REUSE.md) are retained. The ledger covers the broader
upstream project. Two of the included files contain modified extracts that
the Canard project credits under Apache-2.0.

- [I41Flow.lean](Solution/Canard/I41Flow.lean) draws on
  `h-lu/i41-quadratic-cyclicity` at `d8b10c3089f21af575d4c0828ca4c202b1353ec8`.
- [LinearInterval.lean](Solution/Canard/LinearInterval.lean) draws on
  `openai/NavierStokesAndEuler` at `8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538`.

The [dependency notices](sources/licenses) cover Lean, Mathlib and the other
pinned Lake packages. The package manager obtains those dependencies separately.

## Manuscript

Haibo Lu retains copyright in the [paper and manuscript
source](https://github.com/h-lu/reaction-diffusion-fold-first-exit/tree/d0b2e7a2481b1cedecef24d025d03a8630580037).
Their [Creative Commons Attribution 4.0 International
license](https://creativecommons.org/licenses/by/4.0/) and the terms of the
original supplementary materials remain unchanged.
