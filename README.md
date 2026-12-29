# Explicit Two-Sided Bounds for the 4D Cheese-Cut Count N^4(n)

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/cheese-cut-4d-law
- **Repository:** https://github.com/mathdiscoveries/cheese-cut-4d-law
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **Imre Bárány and Péter Frankl**, *"Cells in the box and a hyperplane"* (`https://arxiv.org/abs/2004.12306`, *J. Eur. Math. Soc.* **25** (2023), 2863–2877) — Section 1 poses the higher-dimensional question, credits Bárány and Frankl's companion paper with the three-dimensional asymptotic, and defines $N^d(n)$ and $V_d$. The authors prove $N^d(n) = V_d n^{d-1}(1+o(1))$ (Theorem 1.1) via lattice-basis well-positioning.
- **Iskander Aliev**, *"On the volume of hyperplane sections of a d-cube"* (`https://arxiv.org/abs/2004.00873`, *Acta Math. Hungar.* **163** (2021), 547–551) — Confirms Bárány and Frankl's conjecture that the diagonal normal attains $V_d$ via Busemann's theorem on the intersection body of the cube and a planar projection argument.
- **Joseph Kalarickal, David Rotunno, Salil Singh, and Tomasz Tkocz**, *"Convexity properties of sections of 1-symmetric bodies and Rademacher sums"* (`https://arxiv.org/abs/2312.13922`, *Proc. Amer. Math. Soc. Ser. B* **12** (2025), 187–196) — Read in full (`arXiv:2312.13922v3`). Surveys the 3D and $d$-dimensional cube-slicing literature and proves convexity properties of hyperplane sections of 1-symmetric bodies (Section 1, Theorem 1).
- **Frank Proschan**, *"Peakedness of Distributions of Convex Combinations"* (`https://doi.org/10.1214/aoms/1177699798`, *Ann. Math. Statist.* **36** (1965), no. 6, 1703–1706) — Classical probabilistic antecedent establishing peakedness inequalities for convex combinations of i.i.d. symmetric log-concave random variables (bibliographic metadata verified via Crossref). Theorem V's Robin Hood transfer and uniform-weight density maximality results specialize that phenomenon to uniform convolutions via a self-contained pure-kernel Lean 4 proof in this package, distinct from Proschan's earlier classical result.
- **I. Bárány and P. Frankl**, *"How (not) to cut your cheese"* (`https://doi.org/10.1080/00029890.2021.1901463`, Amer. Math. Monthly, 2021) — a neighbouring result: the three-dimensional case; seen as a search snippet only.
- **Imre Bárány** (joint work with Péter Frankl), *"Cells in the box and a hyperplane"* (extended abstract), in *Discrete Geometry (hybrid meeting)*, Oberwolfach Reports **17** (2020), Report No. 30/2020, pp. 1477–1480, edited by K. A. Adiprasito, X. Goaoc, and G. Rote (`https://doi.org/10.4171/OWR/2020/30`) — a neighbouring result summarizing $N^3(n) = (9/4) n^2 + O(n)$, the leading asymptotics of $N^d(n)$ for $d > 3$, and exact values only for $d = 3$; no $d = 4$ values or second-order term.
- Andrei Yu. Zaitsev, "Bound for the maximal probability in the Littlewood-Offord problem" ([arXiv:1512.00697](https://arxiv.org/abs/1512.00697)).
- Tomas Juškevičius, Valentas Kurauskas, "On Littlewood-Offord theory for arbitrary distributions" ([arXiv:1912.08770](https://arxiv.org/abs/1912.08770)).
- Gergely Ambrus, Imre Bárány, Péter Frankl, Dániel Varga, "Piercing the chessboard" ([arXiv:2111.09702](https://arxiv.org/abs/2111.09702)).
- Tomas Juškevičius, "The sharp form of the Kolmogorov--Rogozin inequality and a conjecture of Leader--Radcliffe" ([arXiv:2201.09861](https://arxiv.org/abs/2201.09861)).
- Piotr Nayar, Tomasz Tkocz, "Extremal sections and projections of certain convex bodies: a survey" ([arXiv:2210.00885](https://arxiv.org/abs/2210.00885)).
- Friedrich Götze, Andrei Yu. Zaitsev, "Improved applications of Arak's inequalities to the Littlewood-Offord problem" ([arXiv:2304.02268](https://arxiv.org/abs/2304.02268)).
- Valentas Kurauskas, "An asymptotically optimal bound for the concentration function of a sum of independent integer random variables" ([arXiv:2603.11043](https://arxiv.org/abs/2603.11043)).
- Colin Tang, Tomasz Tkocz, "Cube slicing from within" ([arXiv:2612.16009](https://arxiv.org/abs/2612.16009)).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Local Lean 4 kernel checking (`lake build`), `#print axioms` verification (`CheeseCut4D/Verify.lean` and `CheeseCut4D/axioms.out`), and local specification-comparison checks have completed and are recorded in `CheeseCut4D/receipt.json` (with subsequent comment-only docstring edits recertified against that kernel build); `.github/workflows/palomar-preflight.yml` is configured for preflight with no completed workflow run receipt bundled here. Independent mechanical Lean/Comparator replay and automated editorial review through the Palomar submission pipeline are pending submission.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
