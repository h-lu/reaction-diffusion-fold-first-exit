#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1798075164 FORCE_SOURCE_DATE=1 TZ=UTC LC_ALL=C.UTF-8
for d in build/one build/two; do
 mkdir -p "$d"; cp first-exit.tex "$d/"
 (cd "$d"; for i in 1 2 3; do pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -file-line-error first-exit.tex >pass-$i.log; done)
done
cmp build/one/first-exit.pdf build/two/first-exit.pdf
cp build/one/first-exit.pdf first-exit.pdf
pdfinfo first-exit.pdf |grep -E 'Author:|Pages:|Page size:'
grep -E '^!|Overfull|Underfull|Warning:|Missing character:' build/one/first-exit.log || true
