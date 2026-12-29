# Induced-Path Interlacing, Doubly Nonnegative Square-Energy Bounds, and Radial Phase Transitions: Resolutions of Nine Open Conjectures in Spectral Graph Theory

This repository contains the complete LaTeX journal manuscript, end-to-end **Lean 4 (`v4.37.1`) + Mathlib (`v4.37.1`)** formal verification, and standalone **Rust** computational & exact rational certificate verification suite for the paper:

> **Induced-Path Interlacing, Doubly Nonnegative Square-Energy Bounds, and Radial Phase Transitions: Resolutions of Nine Open Conjectures in Spectral Graph Theory**

## Overview of Main Results

We establish two general spectral–metric theorems for finite connected graphs and use them—together with a complete, assumption-free formalization of the doubly nonnegative matrix edge-root inequality and radial phase-transition constructions—to settle **nine open conjectures** (`#4, #6, #7, #8, #9, #29, #37, #38, #39`) from **Table 1 (*"Interesting conjectures that resist all three attacks, by decreasing interest"*)** of Duhamel and Cazenave, *Lemmas and Conjectures in Spectral Graph Theory* (`arXiv:2611.03879`, December 2026):

| Result / Table 1 Conjecture (`arXiv:2611.03879`) | Statement ($G$ connected, $n \ge 2$) | Resolution & Sharp Dichotomy / Equality | Lean 4 Theorem Name |
| :--- | :--- | :--- | :--- |
| **Square-Energy Theorem** (unconditional) | $\min\{s^+(G), s^-(G)\} \ge n - 1$ | Proved unconditionally from scratch via doubly nonnegative matrix induction | `n_sub_one_le_min_sqEnergy` |
| **Theorem A** (New General Bound) | $\operatorname{rad}(G) \ge 2 \implies \lambda_2(G) \ge 2\cos(\pi / \operatorname{rad}(G))$ | Proved via Erdős–Saks–Sós induced $P_{2r-1}$ sine modes; sharp on $P_{2r-1}$ and $C_{2r}$ | `sharp_lambda2_radius_bound` |
| **Theorem B** (New Strengthened Gap) | $G \not\cong K_n \implies R(G) - \lambda_2(G) \ge \max\!\left\{1,\; \frac{n-1}{2\lambda_1(G)}\right\} \ge \max\!\left\{1,\; \frac{n-1}{2\Delta(G)}\right\}$ | Proved unconditionally ($R(G) - \lambda_2(G) > 1$ for all $n \ge 2$) | `lambda2_add_one_lt_randic`, `randic_sub_lambda2_ge_div_lambda1_of_ne_top`, `randic_sub_lambda2_ge_div_maxDeg_of_ne_top` |
| **Conjecture #4** | $\operatorname{rad}(G) \le 1 + \bigl(\sqrt{\operatorname{rk}(A(G))}\bigr)^{\lambda_2(G)}$ | **Proved**; equality $\iff \operatorname{rad}(G) = 2 \land \lambda_2(G) = 0$ | `table1_conj4`, `table1_conj4_eq_iff` |
| **Conjecture #6** | $\lambda_2(G) \le R(G) - \frac{2}{\operatorname{dia}(G)}$ | **Proved**; equality $\iff n = 2$ ($G \cong K_2$) | `table1_conj6`, `table1_conj6_eq_iff` |
| **Conjecture #7** | $\lambda_2(G) \le R(G) - \frac{\operatorname{rad}(G)}{\operatorname{dia}(G)}$ | **Proved strictly** ($<$) for all $n \ge 2$ | `table1_conj7_strict`, `table1_conj7` |
| **Conjecture #8** | $\lambda_2(G) \le R(G) - \frac{\operatorname{dia}(G)}{\operatorname{rk}(A(G))}$ | **Proved strictly** ($<$) for all $n \ge 2$ | `table1_conj8_strict`, `table1_conj8` |
| **Conjecture #9** | $\lambda_2(G) \le R(G) - \frac{\operatorname{rad}(G)}{\operatorname{rk}(A(G))}$ | **Proved strictly** ($<$) for all $n \ge 2$ | `table1_conj9_strict`, `table1_conj9` |
| **Conjecture #29** | $\lambda_2(G) \le \max_{v \in V(G)} \bigl(R(G) + \log \tau_v\bigr)$, $\tau_v = \frac{d_v}{n - d_v}$ | **Proved strictly** ($<$) for all $n \ge 2$ | `table1_conj29_strict`, `table1_conj29` |
| **Conjecture #37** | $\operatorname{rad}(G) \le \operatorname{dia}(G)^{R(G) - \lambda_2(G)}$ | **Proved**; equality $\iff G \cong K_n$ | `table1_conj37`, `table1_conj37_eq_iff` |
| **Conjecture #38** | $\operatorname{rk}(L(G)) \le \lambda_1(G)^{2 + \operatorname{rad}(G)}$ | **True** for $\operatorname{rad}(G) \le 2$ (eq. $\iff n = 2$); **Refuted & unboundedly false** on radial trees $T_r(k)$ for every $r \ge 3$ (e.g. $T_4(26)$, $n = 475{,}255$; $T_3(125)$, $n = 1{,}968{,}876$) | `table1_conj38_of_rad_le_two`, `table1_conj38_refuted`, `table1_conj38_counterexample_rad4`, `table1_conj38_unbounded_for_all_rad_ge_three` |
| **Conjecture #39** | $R(G) \le \lambda_1(G)^{1 + \operatorname{rad}(G)}$ | **True** for $\operatorname{rad}(G) = 1$ and for **trees** with $\operatorname{rad}(T) = 2$; **Refuted & unboundedly false** at $\operatorname{rad}(G) = 2$ on sibling-matched radial graphs $M'(2h)$ (e.g. $M'(98)$, $n = 9{,}703$) and on **trees** $T_r(k)$ for every $r \ge 3$ (e.g. $T_3(63)$, $n = 254{,}080$) | `table1_conj39_of_rad_eq_one`, `table1_conj39_of_tree_rad_two`, `table1_conj39_refuted`, `table1_conj39_counterexample_rad2`, `table1_conj39_tree_counterexample_rad3`, `table1_conj39_unbounded_rad_two`, `table1_conj39_trees_unbounded_for_all_rad_ge_three` |

## Repository Structure

```text
spectral-randic-conjectures-paper/
├── main.tex                                      # Self-contained AMS journal manuscript (amsart)
├── README.md                                     # Build and verification instructions
├── scripts/
│   └── verify_spectral_conjectures.rs            # Standalone zero-dependency Rust verification suite
└── lean/
    ├── lean-toolchain                            # leanprover/lean4:v4.37.1
    ├── lakefile.toml                             # Lake package config depending on Mathlib v4.37.1
    ├── SpectralRandic.lean                       # Top-level library import entry point
    └── SpectralRandic/
        ├── Defs.lean                             # Graph invariants, Courant–Fischer, Perron–Frobenius, rank & metric lemmas
        ├── DoublyNonnegative.lean                # Doubly nonnegative edge-root theorem & min(s^+, s^-) >= n - 1 from scratch
        ├── RandicGap.lean                        # Theorem B, nodal sign-count lemma, and Table 1 Conjectures #6–#9, #29, #37
        ├── InducedPathInterlacing.lean           # Erdős–Saks–Sós, rank-4 exclusion at rad >= 3, Theorem A, and Conjecture #4
        ├── RadialPhaseTransitions.lean           # Positive regimes & explicit infinite counterexample families for #38 and #39
        └── AxiomAudit.lean                       # Machine-checked `#guard_msgs in #print axioms` audit (0 sorry, 0 custom axioms)
```

## Reproducing Formal & Computational Verification

### 1. Lean 4 Formal Proof Verification (`0` `sorry`, `0` custom axioms, `0` warnings)

Requires [elan / Lean 4](https://leanprover-community.github.io/get_started.html) (`leanprover/lean4:v4.37.1`).

```powershell
cd lean
lake exe cache get
lake build
```

Every main theorem is audited in `lean/SpectralRandic/AxiomAudit.lean` via `#guard_msgs in #print axioms`, certifying dependence exclusively on Lean's three standard foundational axioms `[propext, Classical.choice, Quot.sound]` with **zero `sorry`**, **zero custom axioms**, and **zero unproved external hypotheses**.

### 2. Rust Exhaustive & Exact Rational Certificate Suite

Requires standard `rustc` (Rust 2021 edition, zero external crates).

```powershell
cd scripts
rustc --edition 2021 -O verify_spectral_conjectures.rs -o verify_spectral_conjectures.exe
.\verify_spectral_conjectures.exe
```

This verifies all inequalities and exact equality conditions exhaustively across all `1,893,731` connected labeled graphs on $2 \le n \le 7$ vertices, together with exact integer/rational Collatz–Wielandt certificates for the counterexamples $T_4(26)$, $T_3(125)$, $M'(98)$, and $T_3(63)$.
