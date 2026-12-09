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

- **Imre Bárány and Péter Frankl**, *"Cells in the box and a hyperplane"* (`https://arxiv.org/abs/2004.12306`, *J. Eur. Math. Soc.* **25** (2023), 2863–2877) — Recounts the 3D cheese-cut origin, defines $N^d(n)$ and $V_d$, and proves $N^d(n) = V_d n^{d-1}(1+o(1))$ (Theorem 1.1) via lattice-basis well-positioning.
- **Iskander Aliev**, *"On the volume of hyperplane sections of a d-cube"* (`https://arxiv.org/abs/2004.00873`, *Acta Math. Hungar.* **163** (2021), 547–551) — Confirms Bárány and Frankl's conjecture that the diagonal normal attains $V_d$ via Busemann's theorem on the intersection body of the cube and a planar projection argument.
- **Frank Proschan**, *"Peakedness of Distributions of Convex Combinations"* (`https://doi.org/10.1214/aoms/1177699798`, *Ann. Math. Statist.* **36** (1965), no. 6, 1703–1706) — Classical probabilistic antecedent establishing peakedness inequalities for convex combinations of i.i.d. symmetric log-concave random variables (bibliographic metadata verified via Crossref). Theorem V's Robin Hood transfer and uniform-weight density maximality results specialize that phenomenon to uniform convolutions via a self-contained pure-kernel Lean 4 proof in this package, distinct from Proschan's earlier classical result.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `source_sha256` records reader-copy edits, and `dossier_sha256` records Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts are reissued on each recertification, so their digests can differ from the printed ones.
