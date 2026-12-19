# `CheeseCut4D` — Lean 4 + Mathlib Formalization of Explicit Two-Sided Bounds for the 4D Cheese-Cut Count $N^4(n)$

Formalizes explicit two-sided bounds for the 4-dimensional hypercube-slicing problem asking for the maximum number $N^4(n)$ of open unit 4-cubes of $[0, n]^4$ intersected by a single real hyperplane $\{x \in \mathbb{R}^4 : v \cdot x = t\}$ ($v \ne 0$).

The 4D cheese-cut results in this library are proved unconditionally over $\mathbb{R}^4$, supported by auxiliary integer/natural-number divisibility, 1D convolution-density, and 3D box-volume lemmas over $\mathbb{Z}$, $\mathbb{N}$, $\mathbb{R}$, and $\mathbb{R}^3$. Every listed theorem in the library is locally machine-checked in Lean 4 using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) — zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, and zero external computational assumptions.

## Headline Results Proved Unconditionally

1. **Unconditional Lower Bound for All $n \ge 4$ (`lower_bound_F4_all_n`, Lemma A):**
   $$N^4(n) \ge F_4(n) = \frac{8n^3 + 3n^2 - 26n + 21}{3} \qquad (\forall n \ge 4),$$
   with exact divisibility $3 \mid (8n^3 + 3n^2 - 26n + 21)$ (`three_dvd_F4_num`), explicit witness normal $v = (n - 1, n - 1, n - 1, n)$ and offset $t = 2n(n - 1) + \frac{1}{2}$ (`lemmaA_hyperplane_count`), and exact small-value corollaries $F_4(4) = 159$, $F_4(5) = 322$, $F_4(6) = 567$, $F_4(7) = 910$ (`F4_small_values`, `lower_bound_small_4_to_7`).
2. **Unconditional Exact Small Values ($n = 1, 2, 3$):**
   $$N^4(1) = 1, \qquad N^4(2) = 15, \qquad N^4(3) = 63$$
   (`maxCutCount4_1`, `maxCutCount4_2`, `witness_n3_63`, `maxCutCount4_3`).
3. **Exact 4-Slab Identity (Lemma K) & 4D Diagonal-Line Decomposition:**
   For every $n \ge 1$, strictly positive normal $v > 0$ (`∀ i, 0 < v i`), and generic offset $t$ (`IsGeneric4 n v t`), `cutCount4 n v t` equals the exact sum of four 3D slab counts (`lemmaK_four_slabs`, `lemmaK_tail_form`, with the threshold-sum identity `lemmaK_alpha_add_beta` holding for all $n \ge 1$ and arbitrary $v, t$). For any $n \in \mathbb{N}$, the $n^4$ grid cells partition into $n^4 - (n - 1)^4$ diagonal lines parallel to $(1, 1, 1, 1)$ (using natural-number subtraction, which equals $0$ at $n = 0$ and $4n^3 - 6n^2 + 4n - 1$ for $n \ge 1$), and any nonnegative normal $v \ge 0$ with $\sum_i v_i > 0$ cuts at most one cell on each diagonal line (`diag_line_partition_4`). For $n \ge 1$, strictly positive normal $v > 0$, and generic offset $t$ (`IsGeneric4 n v t`), the exact diagonal-line cut identity `#cut + #A + #A' = n^4 - (n - 1)^4` holds (`diag_line_cut_identity`); separately, for every $n \ge 1$ and arbitrary nonzero normal $v \ne 0$ and real offset $t$, `cutCount4 n v t ≤ n^4 - (n - 1)^4` (`cutCount4_le_diag_lines`).
4. **Self-Contained 1D Convolution-Density Formulation of Aliev's Constants (Theorem V, 1D):**
   Proved completely from scratch via 1D Lebesgue convolution of symmetric unimodal densities for strictly positive weights (`∀ i, 0 < v i`) — establishing the exact density constants `V₂ = 2`, `V₃ = 9/4`, `V₄ = 8/3` and far-field bound `5/2` with **zero** Brunn–Minkowski or Busemann intersection-body input (distinct from Aliev's full geometric hyperplane-section theorem, which also identifies the density with normalized hyperplane-section measure and covers normals with zero coordinates):
   - Wintner SU closure via layer-cake decomposition (`conv_isSU`, `densityList_isSU`, `densityList_le_zero`);
   - Exact CDF of $|b U_1 + c U_2|$ for $b \ge c > 0$ and $x \ge 0$ & Robin Hood monotonicity (`integral_twoWeightDensity`, `twoWeightCdf_antitone`, `transfer_central_le`);
   - General $d$-dimensional maximum at uniform weights $e / d$ (`densityList_le_uniform`);
   - Exact constants $V_2 = 2$, $V_3 = \frac{9}{4}$, $V_4 = \frac{8}{3}$ (`theoremV_val_2`, `theoremV_val_3`, `theoremV_val_4`), general bounds (`theoremV_bound_2`, `theoremV_bound_3`, `theoremV_bound_4`), and the far-field 4D bound $W f_v(y) \le \frac{5}{2}$ when $v_0 / W < \frac{1}{10}$ (`theoremV_4D_far_field`).
5. **Unconditional Explicit 4D Upper Bounds (Theorem D & Theorem E) and Two-Sided Sandwich:**
   - **Theorem D (`theoremD_4D_upper_bound`, `maxCutCount4_le_theoremD`):** for all $n \ge 1$,
     $$N^4(n) \le \frac{8}{3} n^3 + 6 n^2 - 8 n + 3.$$
   - **Theorem E (`theoremE_4D_upper_bound`, `maxCutCount4_le_theoremE`):** for all $n \ge 1$,
     $$N^4(n) \le \frac{8}{3} n^3 + 2 n^2 + 24 n - 22.$$
   - **Two-Sided 4D Sandwich (`zo02_4D_sandwich`):** for all $n \ge 4$,
     $$\frac{8}{3} n^3 + n^2 - \frac{26}{3} n + 7 \le N^4(n) \le \frac{8}{3} n^3 + 2 n^2 + 24 n - 22.$$

## Module Layout

| File | Listed Theorems | Role |
|---|---|---|
| [`RealDefs.lean`](RealDefs.lean) | 0 theorems (5 defs) | Real-valued definitions shared by Lemma G and Theorem V (1D): `wHalf`, `trapSum`, `quadRamp`, `unifDensity`, `twoWeightCdf`. Kept in one Mathlib-only module so that the auxiliary proof terms Lean abstracts from their numerals have the same owner as in the one-file `Challenge.lean`. |
| [`Defs.lean`](Defs.lean) | 21 | Faithful $\mathbb{R}^4$ open-unit-cube definitions (`OpenCube4`, `hyperplane4`, `IsNormal4`, `Meets4`, `cutSet4`, `cutCount4`, `maxCutCount4`), open-interval criterion (`meets4_iff_range`, `meets4_iff_nonneg`), symmetry reduction (`wlog_ordered_nonneg_4`), open generic perturbation (`exists_pos_generic_ge`), and `F4` divisibility/values (`three_dvd_F4_num`, `F4_real_eq`, `F4_small_values`). |
| [`SlabAndDiag.lean`](SlabAndDiag.lean) | 24 | Exact 4-slab identity **Lemma K** (`lemmaK_four_slabs`, `lemmaK_tail_form`, `lemmaK_alpha_add_beta`) and 4D diagonal-line decomposition (`card_lowerBdry`, `card_upperBdry`, `diag_line_partition_4`, `diag_line_cut_identity`, `cutCount4_le_diag_lines`). |
| [`LowerBound.lean`](LowerBound.lean) | 14 | Simplex/box layer counting, **Lemma A** exact count `F4 n` for all $n \ge 4$ (`lemmaA_hyperplane_count`, `lower_bound_F4_all_n`, `lower_bound_small_4_to_7`), and unconditional exact small values $N^4(1)=1$, $N^4(2)=15$, $N^4(3)=63$ (`maxCutCount4_1`, `maxCutCount4_2`, `witness_n3_63`, `maxCutCount4_3`). |
| [`LemmaG.lean`](LemmaG.lean) | 30 | Elementary 1D trapezoid calculus for positive weights (`ramp_trap_bounds`, `lam_trap_bound`, `ar_trap_bound`), 3D box volume for positive weights (`vol3Box_eq_measure`, `vol3Box_perm`), **Lemma G** (`lemmaG_ordered`), Theorem D counting step (`theoremD_counting_step`), and **Proposition S** (`weighted_facets_le_missed`, `propositionS_4D`). |
| [`TheoremV1D.lean`](TheoremV1D.lean) | 33 | Self-contained 1D proof of **Theorem V** (`conv_isSU`, `densityList_isSU`, `integral_twoWeightDensity`, `twoWeightCdf_antitone`, `transfer_central_le`, `densityList_le_uniform`, `theoremV_val_2/3/4`, `theoremV_bound_2/3/4`, `theoremV_4D_far_field`). |
| [`TheoremV.lean`](TheoremV.lean) | 20 | 4D cube-slab density bridge (`volume_unit_cube_slab_le`, `volume_box_slab_le`), 12-sector upper-to-lower boundary volume transfer for positive normal $v$ (`upper_facet_sum_eq`), diagonal shear bound for positive normal $v$ (`vol_Kprime_le_of_density_bound`), unconditional **Theorem D** (`theoremD_4D_upper_bound`, `maxCutCount4_le_theoremD`), unconditional **Theorem E** (`cutCount4_le_two_cube_of_half`, `theoremE_4D_upper_bound`, `maxCutCount4_le_theoremE`), and **`zo02_4D_sandwich`**. |
| [`Window.lean`](Window.lean) | 2 | Second-order ratio bounds (`secondOrderRatio_bounds`) and the asymptotic window (`asymptotic_window`). |
| [`Verify.lean`](Verify.lean) | 144/144 | Prints `#print axioms` for every single public `theorem` and `lemma` in `CheeseCut4D`. |
| [`Sanity.lean`](Sanity.lean) | 234 (not imported by `CheeseCut4D`) | Kernel sanity file: 134 `*_nonvacuous` witness declarations (covering the 102 selected theorems that require premise or dependent-binder satisfiability witnesses in `receipt.json`, plus 32 parameter-inhabitation declarations such as `three_dvd_F4_num_int_nonvacuous` exhibiting values for universally quantified theorems without propositional premises; the remaining 9 of the 143 selected theorems have zero outer binders), plus a positive and a negative test for each of the 50 specification definitions tracked by the local fidelity/sanity suite (`comparator.json` selects 143 theorems and 0 standalone definitions). |

## Theorem Mapping

| English Statement | Lean Declaration | Status |
|---|---|---|
| Exact open-cube hyperplane intersection criterion | `CheeseCut4D.meets4_iff_range`, `CheeseCut4D.meets4_iff_nonneg` | Unconditional over $\mathbb{R}^4$ |
| WLOG $0 \le v_0 \le v_1 \le v_2 \le v_3$, $\sum v_i = 1$ | `CheeseCut4D.wlog_ordered_nonneg_4` | Unconditional over $\mathbb{R}^4$ |
| Open perturbation to $0 < v_0 \le \dots \le v_3$, generic $t$ | `CheeseCut4D.exists_pos_generic_ge` | Unconditional over $\mathbb{R}^4$ |
| Exact divisibility $3 \mid (8n^3 + 3n^2 - 26n + 21)$ and small values | `CheeseCut4D.three_dvd_F4_num`, `CheeseCut4D.F4_real_eq`, `CheeseCut4D.F4_small_values` | Unconditional |
| Lemma K: exact 4-slab identity ($n \ge 1$, $v > 0$, `IsGeneric4 n v t`; threshold sum `lemmaK_alpha_add_beta` for $n \ge 1$ and arbitrary $v, t$) | `CheeseCut4D.lemmaK_four_slabs`, `CheeseCut4D.lemmaK_tail_form`, `CheeseCut4D.lemmaK_alpha_add_beta` | Unconditional over $\mathbb{R}^4$ |
| 4D diagonal-line partition (all $n \in \mathbb{N}$; $4n^3 - 6n^2 + 4n - 1$ lines for $n \ge 1$), exact cut identity `#cut + #A + #A' = n^4 - (n-1)^4` ($n \ge 1$, $v > 0$, `IsGeneric4 n v t`), and general bound `cutCount4 ≤ n^4 - (n-1)^4` ($n \ge 1$, $v \ne 0$) | `CheeseCut4D.diag_line_partition_4`, `CheeseCut4D.diag_line_cut_identity`, `CheeseCut4D.cutCount4_le_diag_lines` | Unconditional over $\mathbb{R}^4$ |
| Lemma A: $N^4(n) \ge F_4(n) = (8n^3 + 3n^2 - 26n + 21)/3$ for all $n \ge 4$ | `CheeseCut4D.lemmaA_hyperplane_count`, `CheeseCut4D.lower_bound_F4_all_n` | Unconditional ($\forall n \ge 4$) |
| Small-value lower bounds $N^4(4) \ge 159$, $N^4(5) \ge 322$, $N^4(6) \ge 567$, $N^4(7) \ge 910$ | `CheeseCut4D.lower_bound_small_4_to_7` | Unconditional |
| Exact small values $N^4(1) = 1$, $N^4(2) = 15$, $N^4(3) = 63$ | `CheeseCut4D.maxCutCount4_1`, `CheeseCut4D.maxCutCount4_2`, `CheeseCut4D.witness_n3_63`, `CheeseCut4D.maxCutCount4_3` | Unconditional |
| Lemma G: 3D weighted lattice-point lower bound with gained coordinate faces (for positive weights) | `CheeseCut4D.lemmaG_ordered`, `CheeseCut4D.vol3Box_eq_measure`, `CheeseCut4D.vol3Box_perm` | Unconditional over $\mathbb{R}^3$ |
| Proposition S: 4D boundary-gain upper bound in terms of `vol(K')` and strip/error terms | `CheeseCut4D.theoremD_counting_step`, `CheeseCut4D.weighted_facets_le_missed`, `CheeseCut4D.propositionS_4D` | Unconditional over $\mathbb{R}^4$ |
| Theorem V (1D): Wintner SU closure, 2-weight Robin Hood transfer, $V_2 = 2$, $V_3 = 9/4$, $V_4 = 8/3$, far-field $5/2$ | `CheeseCut4D.conv_isSU`, `CheeseCut4D.twoWeightCdf_antitone`, `CheeseCut4D.transfer_central_le`, `CheeseCut4D.densityList_le_uniform`, `CheeseCut4D.theoremV_val_2`, `CheeseCut4D.theoremV_val_3`, `CheeseCut4D.theoremV_val_4`, `CheeseCut4D.theoremV_bound_2`, `CheeseCut4D.theoremV_bound_3`, `CheeseCut4D.theoremV_bound_4`, `CheeseCut4D.theoremV_4D_far_field` | Unconditional over $\mathbb{R}$ |
| 4D cube-slab density bridge & diagonal shear volume inequality | `CheeseCut4D.volume_unit_cube_slab_le`, `CheeseCut4D.volume_box_slab_le`, `CheeseCut4D.upper_facet_sum_eq`, `CheeseCut4D.vol_Kprime_le_of_density_bound` | Unconditional over $\mathbb{R}^4$ |
| **Theorem D:** $N^4(n) \le \frac{8}{3} n^3 + 6 n^2 - 8 n + 3$ for all $n \ge 1$ | `CheeseCut4D.theoremD_4D_upper_bound`, `CheeseCut4D.maxCutCount4_le_theoremD` | **100% Unconditional ($\forall n \ge 1$)** |
| **Theorem E:** $N^4(n) \le \frac{8}{3} n^3 + 2 n^2 + 24 n - 22$ for all $n \ge 1$ | `CheeseCut4D.cutCount4_le_two_cube_of_half`, `CheeseCut4D.theoremE_4D_upper_bound`, `CheeseCut4D.maxCutCount4_le_theoremE` | **100% Unconditional ($\forall n \ge 1$)** |
| **Two-Sided 4D Sandwich:** $\frac{8}{3}n^3 + n^2 - \frac{26}{3}n + 7 \le N^4(n) \le \frac{8}{3}n^3 + 2n^2 + 24n - 22$ for all $n \ge 4$ | `CheeseCut4D.zo02_4D_sandwich` | **100% Unconditional ($\forall n \ge 4$)** |

## Trust Boundary & Open Scope

- **Zero external axioms / assumptions:** All 144 explicitly listed public theorems and lemmas in `CheeseCut4D` (including `F4_small_values` alongside the 143 theorems selected in `comparator.json`, while the local receipt separately tracks 50 specification definitions — `comparator.json` lists 143 compared theorems and 0 standalone definitions) depend exclusively on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), audited in [`Verify.lean`](Verify.lean).
- **What remains open:** Exact equality $N^4(n) = F_4(n)$ for $n \ge 4$ remains an open conjecture (Remark~13 of the companion preprint notes that unverified exact counts for $n \in \{4, \dots, 8\}$ are not claimed, and Section~4 states that no theorem in the preprint depends on external computation); the unconditional Lean sandwich `zo02_4D_sandwich` pins down the leading term $\frac{8}{3} n^3$ exactly and narrows the $n^2$-coefficient gap to $[1, 2]$.
- **Provenance and review status:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Verification

```bash
lake build CheeseCut4D
```

Local Lean 4 kernel building, `#print axioms` checks for the 144 explicitly listed theorems and lemmas (`Verify.lean` and `axioms.out`), and local specification-comparison checks have completed and are recorded in `CheeseCut4D/receipt.json` (with subsequent comment-only docstring edits recertified against that kernel build); `.github/workflows/palomar-preflight.yml` is configured for preflight with no completed workflow run receipt bundled here. `Solution.lean` and the audited `CheeseCut4D` library contain zero `sorry` and zero `native_decide`, while `Challenge.lean` holds the 143 intentional Palomar Comparator `sorry` placeholders. Independent mechanical replay and automated editorial review through the Palomar submission pipeline are pending submission. The companion paper and full verification archive are at https://mathdiscoveries.org/results/cheese-cut-4d-law.
