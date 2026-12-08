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

- **Imre Bárány and Péter Frankl**, *"Cells in the box and a hyperplane"* (`https://arxiv.org/abs/2004.12306`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Recounts the 3D cheese-cut origin and defines N^d(n) and V_d in ; Theorem 1.1 establishes N^d(n) = V_d...
- **Iskander Aliev**, *"On the volume of hyperplane sections of a d-cube"* (`https://arxiv.org/abs/2004.00873`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Theorem 1 confirms Bárány and Frankl's conjecture that the diagonal normal attains V_d, via Busemann's...

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.
