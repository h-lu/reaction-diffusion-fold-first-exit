# Reproduction details

## Building and reproducing

Use Bash, TeX Live with the packages in the preamble (including AMS,
Latin Modern, mathtools, enumitem, booktabs, microtype, TikZ, geometry and
hyperref), Poppler tools and a Python environment with the versions in
`requirements.txt`. The reference build used Python 3.14.4 and pdfTeX 1.40.28.
Run the following commands in the extracted directory.

```sh
sha256sum --check FINAL.sha256
./build.sh
./reproduce.sh
```

The build runs three passes in each of two directories and compares their
PDFs. Alternatively, run `pdflatex -no-shell-escape -halt-on-error first-exit.tex`
three times in a directory containing just the source. The build script pins
the date for byte comparison. Different TeX installations can change the PDF.
Numerical checks use tolerances. Library, processor or platform differences
can affect last digits. Hashes identify the supplied files.

The reproduction script regenerates all numerical files in `output/`, checks the
table cells, formulas, embedded figures and diagnostics, and writes separate TeX
files and PDFs for all 14 figures in `build/artwork/`. The plot for Figure 14 is
generated directly by `checks/panels.py`. The other 13 have TikZ copies in
`figures/`. The generators compare to the article without modifying its text.
The numerical studies underlying the original ten figures and two tables run
first (dynamic, memory, pair, orders, fastpair, competition and sensitivity).

## One trajectory viewed in four ways

For Figures 2, 5, 8 and 12 use (2.3) on the interval $(-\pi/2,\pi/2)$
with homogeneous Neumann conditions and $\theta=\varepsilon t$.
The reactions are those of (C.1). Before projection the system is

$$
u_t=u_{xx}+u^2+0.8u^3-v,\qquad
v_t=\varepsilon\left[v_{xx}-1+Q((1+60u)v^2)\right],
\qquad Qz=z-\langle z\rangle.
$$

The average is normalized by the interval length. With $e_0=1$,
$e_j=\sqrt2\cos(j(x+\pi/2))$ for $j\ge1$, the entrance is
$w=0.04-0.023e_1+0.006e_2$, $u_i=U_{12}(w)$.
Compute the lower equilibrium once at rank 12 and project the same pair at
every rank, padding with zeros as needed. Here $\varepsilon=0.02^3$.
The two entrance distances in (2.2) for $h=1$ are approximately 0.0247541
and 0.0351852. The stop is the first upward crossing of $\langle u\rangle=0.12$.
The slow mean is $0.04-\theta$. The field norm is the square root of
$\sum_j (1+j^2)|c_j|^2$ for coefficients $c_j=\langle f e_j\rangle$.

- `checks/fields.py` integrates ranks 1–8, 12, 16, 24 and 32 by Radau in
  shifted fast time. It uses an analytic Jacobian, exact slow mean, $3n+1$
  midpoint products, relative and absolute tolerances 6e-13 and 6e-17, and
  maximum step 40. The event check includes interior extrema of the dense
  cubics. It also computes reduced contact $T_{24}$ and the nearby zero
  $\theta_H$ of $H$ along the evolving slow field. The latter uses the
  equilibrium of the frozen fast problem. The actual fast state can still lag.
- `checks/field_checks.py` separately solves for the entrance, evaluates the
  polynomial terms by even Fourier convolution and integrates both means by
  BDF at all twelve ranks. Its variable is $(\theta-0.0395)/0.0004$, the
  tolerances are 2e-13 and 2e-17 and the maximum step is 0.4. A separate
  tangent calculation locates reduced contact, and a bordered system locates
  the stationary state and its kernel along the BDF solution. Four additional
  Radau checks vary rank and step control as in Appendix C.1. Comparisons use
  2,678 time entries, including repeated landmarks. At a time within roundoff
  or integration error of the other stop we use its endpoint if earlier.
  Each exit map is always evaluated at its own hit.
- `checks/field_plots.py` generates `fields`, `amplitudes`, `profiles` and
  `resolution`. Only the four dense colour arrays and two colour bars use
  embedded RGB samples. Curves, annotations and symbols are vector objects.
- `checks/plot_checks.py` checks the CSVs, raw trajectories, signs, vector
  coordinates, normalization and marker positions. It reconstructs both fields
  by Chebyshev recurrence and decodes all inline images from the standalone
  PDF and, when present, the article. The check writes unquantized field arrays
  to `build/raw-grid.npz`, with `full_values` and `zoom_values` indexed by
  time, field and increasing space. Diagnostics are in `build/*-checks.json`.

Rank 24 is a numerical reference checked by raising the rank and refining
the integration. The reported differences are floating-point diagnostics
for these finite systems. They give neither enclosures of the infinite-dimensional
solution nor explicit thresholds for the local theorems.

## Reading the data

Use `numpy.load(path, allow_pickle=False)`. All NPZ arrays have numeric entries.
Times in plots are in slow units unless the axis explicitly rescales them.
Space in plots is $x/\pi$, increasing from $-1/2$ to $1/2$.

| File in `output/` | Contents |
|---|---|
| `fields.json` | Parameters, times, event residuals and slopes, means, endpoint and centre values, rank diagnostics |
| `field-runs.npz` | `rank_n` rows at accepted Radau steps, including the initial point and terminal event. Columns are shifted fast time, slow time, n coefficients of u, n coefficients of v, starting at mode 0 |
| `fields.npz` | `full`, `zoom`, `mode`, `stage` prefixes with `_theta` and `_coeff` arrays. Coefficients indexed by time, field (u then v), mode. Includes stage values, frozen and reduced profiles, zero curves as pairs of space and slow time, and exit coefficients padded to 32 modes |
| `slices.csv` | Seven stages at 121 locations each, with slow time, fast time, space, scaled space, both fields and their means |
| `exit-errors.csv` | One row per rank, signed slow hit difference from rank 24 and the two positive or zero field distances at the respective hits |

The seven stages are entry, $\theta=0.02$, $T_{24}-4\eta^2$, $T_{24}$,
$\theta_H$, $\theta=0.04$ and the first hit. Figure 12 displays only
the time and field differences resolved by the numerical comparisons.
See `NEW-FIGURES-zh.md` for a brief reading guide in Chinese.
