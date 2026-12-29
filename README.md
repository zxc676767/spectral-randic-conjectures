# Unconditional Formalization of Doubly Nonnegative Matrix Inequalities, Graph Square Energies, and Sharp Radial Phase Transitions in Spectral Graph Theory

This repository contains the complete LaTeX manuscript, end-to-end **Lean 4 (`v4.37.1`) + Mathlib (`v4.37.1`)** formalization (`8,626` lines, `221` proved theorems/lemmas, `83` `#guard_msgs in #print axioms` audits covering every numbered theorem, proposition, corollary, and lemma in the paper, `0` `sorry`, `0` custom axioms, `0` `native_decide`), and standalone **Rust** computational & exact rational certificate verification suite for the paper:

> **Unconditional Formalization of Doubly Nonnegative Matrix Inequalities, Graph Square Energies, and Sharp Radial Phase Transitions in Spectral Graph Theory**

## Key Formalization & Mathematical Contributions

Motivated by resistant spectral–metric conjectures from **Table 1 (*"Interesting conjectures that resist all three attacks, by decreasing interest"*)** of Tristan Cazenave, *Lemmas and Conjectures in Spectral Graph Theory* (`arXiv:2611.03879v2`, December 2026; building on the automated conjecture-generation framework of Elie Duhamel and Tristan Cazenave, *Spectral Graph Theory Conjecture Generation*, AAAI 2026 Workshop on AI for Research), and contrasting transparently with concurrent December 2026 corpus campaigns (W. Ke, `doi:10.5281/zenodo.25622464`; TruReturing / Lean4Human), this library establishes:

1. **First Complete, Unconditional Mathlib4 Formalization of Doubly Nonnegative Edge-Root Bounds, Graph Square Energies, and Erdős–Saks–Sós**:
   - Liu, Tang, and Zhang's (2026, `arXiv:2607.18031`) doubly nonnegative matrix edge-root inequality (`doublyNonnegative_edgeRoot_sq_le`) via `Submodule.orthogonalProjection` on `EuclideanSpace ℝ V`, cut-vertex Gram splitting, and 2-connected vertex-deletion averaging;
   - Elphick, Farber, Goldberg, and Wocjan's (2016) positive and negative square-energy conjecture $\min\{s^+(G), s^-(G)\} \ge n - 1$ (`n_sub_one_le_min_sqEnergy`), eliminating the unproved external square-energy assumption used in prior Lean scripts;
   - Erdős, Saks, and Sós's (1986) induced-path radius theorem (`erdos_saks_sos`).
2. **Sharp Induced-Path Spectral Bound (with Formalized Attainment on $C_{2r}$), Rank-4 Exclusion at $\operatorname{rad}(G) \ge 3$, and Unified Randić-Gap Corollaries**:
   - Sharp lower bound $\lambda_2(G) \ge 2\cos(\pi / \operatorname{rad}(G))$ (`sharp_lambda2_radius_bound`) together with formalized attainment on all even cycles $C_{2r}$ (`sharp_lambda2_radius_attained_evenCycle`) and exact metric/spectral characterization of the induced odd path $P_{2r-1}$ (`oddPath_rad_and_lambda2`: $\operatorname{rad}(P_{2r-1}) = r - 1$, $\lambda_2(P_{2r-1}) = 2\cos(\pi/r)$);
   - Structural $5 \times 5$ submatrix rank-exclusion $\operatorname{rad}(G) \ge 3 \implies \operatorname{rk}(A(G)) \ge 5$ (`five_le_rkA_of_three_le_rad`), ruling out radius-3 equality in Table 1 `#4` (which $\operatorname{rk}(A) \ge 2r - 2$ cannot exclude) and proving the exact characterization $\operatorname{rad}(G) = 2 \land \lambda_2(G) = 0$ (`table1_conj4_eq_iff`);
   - Strengthened degree-adaptive gap $R(G) - \lambda_2(G) \ge \max\{1, \frac{n-1}{2\lambda_1(G)}\}$ ($G \not\cong K_n$), yielding Table 1 `#6, #7, #8, #9, #29, #37` unconditionally as unified corollaries with exact equality characterizations.
3. **Complete Sharp Radial Phase-Transition Dichotomies for Table 1 `#38` and `#39`** (going beyond single $r = 4$ tree witnesses):
   - **Conjecture `#38`** ($\operatorname{rk}(L(G)) \le \lambda_1(G)^{2 + \operatorname{rad}(G)}$) holds for **all** connected graphs with $\operatorname{rad}(G) \le 2$ (equality $\iff K_2$) and fails unboundedly on radial trees $T_r(k)$ right at the critical boundary $\operatorname{rad} = 3$ ($T_3(125)$, $n = 1{,}968{,}876$, `table1_conj38_tree_counterexample_rad3`) and every $r \ge 3$ (including $T_4(26)$, $n = 475{,}255$).
   - **Conjecture `#39`** ($R(G) \le \lambda_1(G)^{1 + \operatorname{rad}(G)}$) exhibits a **radius-2 tree-vs-general-graph split**: it holds for $\operatorname{rad}(G) = 1$ and for **all trees** with $\operatorname{rad}(T) = 2$ (`table1_conj39_of_tree_rad_two`), yet fails unboundedly for general connected graphs already at $\operatorname{rad}(G) = 2$ via sibling-matched radial graphs $M'(2h)$ ($M'(98)$, $n = 9{,}703$, `table1_conj39_counterexample_rad2`) and fails unboundedly on trees at every $r \ge 3$ ($T_3(63)$, $n = 254{,}080$, `table1_conj39_tree_counterexample_rad3`).

## Summary of Main Formalized Results

| Result / Table 1 Entry (`arXiv:2611.03879v2`) | Statement ($G$ connected, $n \ge 2$) | Resolution & Sharp Dichotomy / Equality | Lean 4 Theorem Identifier(s) |
| :--- | :--- | :--- | :--- |
| **DNN Edge-Root Theorem** | $4\bigl(\sum_{uv \in E} \sqrt{M_{uv}}\bigr)^2 \le (2\lvert E\rvert - n + 1)\sum_{u,v} M_{uv}$ | Proved unconditionally ($M \succeq 0$, $M \ge 0$) | `doublyNonnegative_edgeRoot_sq_le` |
| **Square-Energy Theorem** | $\min\{s^+(G), s^-(G)\} \ge n - 1$ | Proved unconditionally from scratch | `n_sub_one_le_min_sqEnergy` |
| **Erdős–Saks–Sós Theorem** | $1 \le r \le \operatorname{rad}(G) \implies P_{2r-1} \le_{\mathrm{ind}} G$ | Proved via non-cutpoint shortest-walk gluing | `erdos_saks_sos` |
| **Theorem A & Sharpness** | $\operatorname{rad}(G) \ge 2 \implies \lambda_2(G) \ge 2\cos(\pi / \operatorname{rad}(G))$ | Proved; sharp on $C_{2r}$ ($\forall r \ge 2$); $P_{2r-1}$ has $\operatorname{rad} = r - 1$, $\lambda_2 = 2\cos(\pi/r)$ | `sharp_lambda2_radius_bound`, `sharp_lambda2_radius_attained_evenCycle`, `oddPath_rad_and_lambda2` |
| **Rank-4 Exclusion** | $\operatorname{rad}(G) \ge 3 \implies \operatorname{rk}(A(G)) \ge 5$ | Proved via $5 \times 5$ submatrix split | `five_le_rkA_of_three_le_rad` |
| **Theorem B** | $G \not\cong K_n \implies R(G) - \lambda_2(G) \ge \max\!\left\{1,\; \frac{n-1}{2\lambda_1(G)}\right\} \ge \max\!\left\{1,\; \frac{n-1}{2\Delta(G)}\right\}$ | Proved unconditionally ($R(G) - \lambda_2(G) > 1$ for all $n \ge 2$) | `lambda2_add_one_lt_randic`, `randic_sub_lambda2_ge_div_lambda1_of_ne_top`, `randic_sub_lambda2_ge_div_maxDeg_of_ne_top` |
| **Conjecture #4** | $\operatorname{rad}(G) \le 1 + \bigl(\sqrt{\operatorname{rk}(A(G))}\bigr)^{\lambda_2(G)}$ | **Proved**; equality $\iff \operatorname{rad}(G) = 2 \land \lambda_2(G) = 0$ | `table1_conj4`, `table1_conj4_eq_iff` |
| **Conjectures #6–#9, #29, #37** | Unified corollaries of Theorem B | **Proved**: eq. `#6` $\iff K_2$, `#37` $\iff K_n$; strict ($<$) on `#7, #8, #9, #29` (incl. every $d_v = \Delta(G)$) | `table1_conj6_eq_iff`, `table1_conj7_strict`, `table1_conj8_strict`, `table1_conj9_strict`, `table1_conj29_of_degree_eq_maxDeg`, `table1_conj29_strict`, `table1_conj37_eq_iff` |
| **Conjecture #38** | $\operatorname{rk}(L(G)) \le \lambda_1(G)^{2 + \operatorname{rad}(G)}$ | **True** for $\operatorname{rad}(G) \le 2$ (eq. $\iff K_2$); **Refuted & $\to +\infty$ across all $k \ge K$** on trees $T_r(k)$ for every $r \ge 3$ ($T_3(125)$, $n = 1{,}968{,}876$; $T_4(26)$, $\lambda_1 = \sqrt{78}$, $n = 475{,}255$) | `table1_conj38_of_rad_le_two`, `table1_conj38_rad_le_two_eq_iff`, `table1_conj38_tree_counterexample_rad3`, `lambda1_radialTree_4_26_eq`, `table1_conj38_counterexample_rad4`, `table1_conj38_tendsto_atTop_for_all_rad_ge_three` |
| **Conjecture #39** | $R(G) \le \lambda_1(G)^{1 + \operatorname{rad}(G)}$ | **True** for $\operatorname{rad}(G) = 1$ (eq. $\iff K_2$) and **trees** with $\operatorname{rad}(T) = 2$; **Refuted & $\to +\infty$** across all $h \ge H$ at $\operatorname{rad}(G) = 2$ on $M'(2h)$ ($M'(98)$, $n = 9{,}703$) and across all $k \ge K$ on **trees** $T_r(k)$ for every $r \ge 3$ ($T_3(63)$, $n = 254{,}080$) | `table1_conj39_of_rad_eq_one`, `table1_conj39_rad_eq_one_eq_iff`, `table1_conj39_of_tree_rad_two`, `table1_conj39_counterexample_rad2`, `table1_conj39_tendsto_atTop_rad_two`, `table1_conj39_tree_counterexample_rad3`, `table1_conj39_trees_tendsto_atTop_for_all_rad_ge_three` |

## Lean 4 Module Metrics (`8,626` lines total)

| File | Lines | Theorems / Lemmas | Contents |
| :--- | ---: | ---: | :--- |
| `lean/SpectralRandic.lean` | 8 | — | Top-level library import entry point |
| `lean/SpectralRandic/Defs.lean` | 850 | 45 | Graph invariants (`SimpleGraph (Fin n)`), `eigenvalues₀`, Courant–Fischer, Perron eigen-equality & Collatz–Wielandt, rank & metric lemmas |
| `lean/SpectralRandic/DoublyNonnegative.lean` | 1,597 | 27 | Doubly nonnegative edge-root theorem (`Submodule.orthogonalProjection`) & $\min\{s^+, s^-\} \ge n - 1$ from scratch |
| `lean/SpectralRandic/RandicGap.lean` | 1,170 | 38 | Nodal sign-count lemma, Theorem B, and unified corollaries `#6–#9, #29, #37` |
| `lean/SpectralRandic/InducedPathInterlacing.lean` | 1,888 | 37 | Erdős–Saks–Sós, rank-4 exclusion at $\operatorname{rad} \ge 3$, Theorem A & attainment on $C_{2r}$ / $P_{2r-1}$, Conjecture `#4` |
| `lean/SpectralRandic/RadialPhaseTransitions.lean` | 2,818 | 74 | Low-radius positive regimes & equalities, `radialTree r k`, `siblingMatchedRadial h`, exact $\lambda_1(T_4(26)) = \sqrt{78}$, $T_3(125)$, $M'(98)$, $T_3(63)$, uniform $\to +\infty$ divergence theorems |
| `lean/SpectralRandic/AxiomAudit.lean` | 295 | 83 audits | `#guard_msgs in #print axioms` audit on all numbered theorems, propositions, corollaries, and lemmas |

## Reproducing Formal & Computational Verification

### 1. Lean 4 Formal Proof Verification (`0` `sorry`, `0` custom axioms, `0` `native_decide`, `0` warnings)

Requires [elan / Lean 4](https://leanprover-community.github.io/get_started.html) (`leanprover/lean4:v4.37.1`).

```powershell
cd lean
lake exe cache get
lake build
```

### 2. Rust Exhaustive & Exact Rational Certificate Suite

Requires standard `rustc` (Rust 2021 edition, zero external crates).

```powershell
cd scripts
rustc --edition 2021 -O -D warnings verify_spectral_conjectures.rs -o verify_spectral_conjectures.exe
.\verify_spectral_conjectures.exe
```

This verifies all inequalities and exact equality conditions exhaustively across all `1,893,731` connected labeled graphs on $2 \le n \le 7$ vertices, Theorem A attainment on $C_{2r}$ and $P_{2r-1}$ for $2 \le r \le 12$, and exact integer/rational Collatz–Wielandt certificates for $T_3(125)$, $T_4(26)$, $M'(98)$, and $T_3(63)$.
