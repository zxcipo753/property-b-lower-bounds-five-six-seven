# Lower bounds for Property B at uniformities five, six and seven

Let $m(k)$ be the least number of edges in a finite $k$-uniform hypergraph with no proper red–blue coloring. The paper proves the following lower bounds. [Manuscript (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex)

| Uniformity | Previous lower bound | Lower bound here | Known upper bound |
| ---: | ---: | ---: | ---: |
| 5 | 33 | **35** | 51 |
| 6 | 64 | **69** | 147 |
| 7 | 128 | **140** | 421 |

If a balanced coloring of a counterexample has just one monochromatic edge, flipping any of its vertices must create another. At that vertex at least one candidate petal lies in the opposite color and none lies in the original color. Counting these events in vertex links reduces the proof to exact inequalities at 114 vertex orders. The comparison bounds come from [Grill and Linzmayer](https://arxiv.org/abs/2403.05674), [Agarwal](https://doi.org/10.5281/zenodo.22070117), and the construction table in [Aglave et al.](https://ajc.maths.uq.edu.au/pdf/76/ajc_v76_p073.pdf).

A second theorem excludes all five-uniform counterexamples with at most 50 edges that admit a single cycle on the whole vertex set. The exact values of $m(5),m(6),m(7)$ and the general asymptotic problem remain open. The shared-core example in the paper explains why distinct greedy witnesses can impose the same constraint.

## Verifying the bounds

Both scripts use only the Python 3.8+ standard library. From the repository root, run either command to recompute all three lower bounds and the finite witness checks.

```sh
python3 -I -B verify.py
python3 -O verify.py
```

Each command checks all 17, 35, and 62 admissible orders at ranks five, six, and seven, respectively. The verifier generates the four-set types, checks their labelled masses and all six deletion scores, evaluates the link and partition bounds, and checks the exact maxima in the manuscript. For the asymptotic discussion it compares finite beta integrals, order counts, and shared-core examples. The general statements about growth are proved analytically in the paper. On an Apple-silicon machine running CPython 3.8.10, the commands took 52.92 and 42.43 seconds and printed identical output.

```sh
python3 -I -B verify.py --rows --direct
python3 -I -B verify_cyclic.py
```

`--rows` prints the exact bound at each order. `--direct` also enumerates both balanced slices on 18 exterior points and compares their maxima with the binomial-moment calculation. The combined row and direct replay took 98.04 seconds. The separate cyclic verifier finds a common proper coloring in its palette for each of the 12,460,935 maximal orbit families on 13 through 50 vertices. It also checks the four small-order union bounds. The paper treats orders at most eight and above fifty analytically. Two complete cyclic runs took 187.71 and 269.72 seconds on the same machine. Timings depend on system load.

## Building and checking the files

The archived PDF was built with Tectonic 0.17.0. The fixed UTC epoch reproduces its build timestamp.

```sh
SOURCE_DATE_EPOCH=1796947200 tectonic paper/main.tex
shasum -a 256 -c SHA256SUMS.txt
```

The manifest covers every tracked file except itself. The PDF, TeX source, and documentation use CC BY 4.0. The Python source uses the MIT License. [License texts](LICENSE)

## Authors

1. **Peiwei Wu** · [ORCID 0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669)
2. **Qian Peng**, corresponding author · [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au) · [ORCID 0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)
