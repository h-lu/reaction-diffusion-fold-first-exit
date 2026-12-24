#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export TZ=UTC LC_ALL=C.UTF-8
mkdir -p build output figures
for n in dynamic memory pair orders fastpair competition sensitivity; do python3 checks/"$n".py; done
python3 checks/figures.py
python3 checks/proof_figures.py
python3 checks/identities.py
python3 checks/panels.py
python3 checks/figures.py --check
python3 checks/proof_figures.py --check
python3 checks/figure_checks.py
python3 checks/proof_checks.py
python3 checks/artwork.py
python3 checks/fields.py
python3 checks/field_plots.py
python3 checks/field_plots.py --check --export
python3 checks/field_checks.py
python3 checks/plot_checks.py
