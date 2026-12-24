"""Produce one tightly framed, standalone vector PDF per plot for inspection.

The article contains the same TikZ code literally and needs none of these files.
"""
from pathlib import Path
import os
import subprocess

from pypdf import PdfReader
from panels import plot

PANELS = ("geometry", "passage", "powers", "lag", "inverse", "clocks",
          "modes", "projection", "sampling", "transition")

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "build" / "artwork"

# Match the document's point size and fonts without extra TeX dependencies.
BEFORE = r"""
\newcommand{\DoNotLoadEpstopdf}{}
\documentclass[11pt,reqno]{amsart}
\usepackage[T1]{fontenc}
\usepackage{lmodern,amsmath,amssymb,mathtools,enumitem,booktabs}
\usepackage{tikz}
\usepackage{microtype}
\newcommand{\ep}{\varepsilon}
\newcommand{\av}[1]{\langle #1\rangle}
\begin{document}
\pdfhorigin=0pt
\pdfvorigin=0pt
\setbox0=\hbox{%
"""
AFTER = r"""%
}
\typeout{PLOTWIDTH \the\wd0}
\ifdim\wd0>\textwidth\errmessage{Plot wider than article}\fi
\pdfpagewidth=\dimexpr\wd0+12pt\relax
\pdfpageheight=\dimexpr\ht0+\dp0+12pt\relax
\shipout\vbox{\kern6pt\hbox{\kern6pt\box0\kern6pt}\kern6pt}
\end{document}
"""


def main():
    DEST.mkdir(parents=True, exist_ok=True)
    for name in PANELS:
        content = (plot() if name == "transition"
                   else (ROOT / "figures" / (name+".tikz")).read_text().rstrip("\n"))
        tex = DEST / f"{name}.tex"
        tex.write_text(BEFORE+content+AFTER)
        env = dict(os.environ, TZ="UTC", SOURCE_DATE_EPOCH="1798075164", FORCE_SOURCE_DATE="1")
        run = subprocess.run(["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                              "-halt-on-error", "-file-line-error", tex.name],
                             cwd=DEST, env=env, capture_output=True, text=True)
        if run.returncode:
            raise RuntimeError(run.stdout[-1700:])
        pdf = tex.with_suffix(".pdf")
        if len(PdfReader(pdf).pages) != 1:
            raise RuntimeError("Check the number of pages of "+str(pdf))
        print(pdf.relative_to(ROOT), next(s for s in run.stdout.splitlines()
                                          if s.startswith("PLOTWIDTH")))


if __name__ == "__main__":
    main()
