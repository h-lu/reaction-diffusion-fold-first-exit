"""Render the TeX data blocks and compare them with the self-contained article.

Run "python3 checks/panels.py --show transition" to print the TikZ artwork.
Reading and comparing are the default. This program never edits the manuscript.
"""
import argparse
import json
from math import log10
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "output"


def record(stem):
    return json.loads((DATA / (stem + ".json")).read_text())


def table_row(values):
    return " " + " & ".join("$" + str(v) + "$" for v in values) + r" \\"


def dynamic_rows():
    rows = record("dynamic")[0]["rows"]
    return "\n".join(table_row([f"{row['eta']:.4f}",
                                *(f"{row[k]:.5f}" for k in
                                  ("scaled", "err_T", "err_v")),
                                format(row["err_u"], ".4f" if row["eta"] <= .001 else ".5f")])
                     for row in rows if row["eta"] >= 0.0005)


def fast_rows():
    rows = record("fastpair")["rows"]
    return "\n".join(table_row([f"{row['scale']:g}",
                                *(f"{row[k]:.6f}" for k in ("fast", "slow", "raw_ratio"))])
                     for row in rows if row["N"] == 256)


def plot():
    """Map 2 cm per decade horizontally and 240 cm per unit vertically."""
    data = record("competition")
    out = []
    add = out.append

    def x(rate):
        return f"{2 * (log10(rate) + 3):.5f}"

    def y(value):
        return f"{240 * (value + 0.139):.5f}"

    xmax = x(50)
    add(r"""\begin{tikzpicture}[x=1cm,y=1cm,font=\small]
 \definecolor{asymptote}{RGB}{95,103,114}
 \definecolor{response}{RGB}{0,111,117}
 \definecolor{bluepoint}{RGB}{70,76,167}
 \definecolor{redpoint}{RGB}{188,64,19}""")
    for label in [-136, -132, -128, -124, -120]:
        height = y(label / 1000)
        add(rf" \draw (0,{height}) -- ++(-.09,0) node[left] " + "{$%.3f$};" % (label/1000))
    for d in (-3, -2, -1, 0, 1):
        label = "10^{" + str(d) + "}" if d < 0 else str(10**d)
        add(rf" \draw ({x(10**d)},0) -- ++(0,-.09) node[below] " + "{$%s$};" % label)
    add(rf" \draw ({xmax},0) -- ++(0,-.09) node[below] {{$50$}};")
    add(rf" \draw (0,5.28) -- (0,0) -- ({xmax},0);")
    add(r""" \node[rotate=90] at (-1.6,2.64) {Slow response in mode $j=1$};
 \node at (4.699,-.87) {$\lambda=\ep N^2$};""")
    for key in ["rank_first", "eps_first"]:
        height = y(data[key])
        add(rf" \draw[asymptote,dashed] (0,{height}) -- ({xmax},{height});")
    add(r""" \node[anchor=west] at (.2,4.44) {Reference at $\lambda=\infty$};
 \node[anchor=east] at (9.32,.38) {Reference at $\lambda=0$};
 \draw[response,line width=1.15pt,line join=round] plot coordinates {""")
    coords = [f"({x(rate)},{y(val)})" for rate, val in data["curve"]]
    for start in range(0, len(coords), 4):
        add("   " + " ".join(coords[start:start+4]))
    add(" };")
    for n in (128, 2048):
        pts = [x(r["rate"]) + "/" + y(r["scaled"]) for r in data["rows"] if r["N"] == n]
        add(r" \foreach \xx/\yy in {" + ",\n                      ".join(pts) + "}{")
        if n == 128:
            add(r"""   \draw[bluepoint,line width=.9pt,fill=white]
      (\xx,\yy) ++(0,.12) -- ++(.12,-.12) -- ++(-.12,-.12) -- ++(-.12,.12) -- cycle;""")
        else:
            add(r"   \filldraw[fill=redpoint,draw=white,line width=.55pt] (\xx,\yy) circle (.096);")
        add(" }")
    add(r""" \draw[response,line width=1.15pt] (6.20,2.69) -- (6.76,2.69);
 \node[anchor=west] at (6.87,2.69) {$l_1\mathfrak a(\lambda)$};
 \draw[bluepoint,line width=.9pt,fill=white] (6.48,2.19)
   -- ++(.12,-.12) -- ++(-.12,-.12) -- ++(-.12,.12) -- cycle;
 \node[anchor=west] at (6.87,2.07) {$N=128$};
 \filldraw[fill=redpoint,draw=white,line width=.55pt] (6.48,1.45) circle (.096);
 \node[anchor=west] at (6.87,1.45) {$N=2048$};
\end{tikzpicture}""")
    return "\n".join(out)


BLOCKS = {"dynamic": dynamic_rows, "fastpair": fast_rows, "transition": plot}


def block(name):
    return f"% BEGIN {name}\n" + BLOCKS[name]() + f"\n% END {name}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--show", choices=BLOCKS)
    args = parser.parse_args()
    if args.show:
        print(block(args.show))
        return
    paper = (ROOT / "first-exit.tex").read_text()
    for name in BLOCKS:
        expected = block(name)
        if paper.count(expected) != 1:
            raise ValueError(f"Check embedded data or formatting for {name} against --show {name}")
        print(name, "agrees with the recomputed data")


if __name__ == "__main__":
    main()
