# Non-Mass-Action CRNT: Sharp Multistability Thresholds, Certified Tetrastability, and Nondegenerate Fold Bifurcations

[![CI](https://github.com/ivan-fr/crnt-nonmass-action/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/crnt-nonmass-action/actions/workflows/ci.yml)

Formal Lean 4.36.0 (`Mathlib v4.36.0`) proofs and independent 250-digit `mpmath` verification of sharp multistability obstructions, high-multiplicity witnesses (including 4D Arrhenius **tetrastability** and non-integer Hill **quadrastability**), and certified **nondegenerate saddle-node (fold) / cusp bifurcations** across three non-mass-action kinetic families:

1. **Exact Arrhenius non-isothermal CSTRs ($e^{-\gamma_i/T}$)**
   - Classical 1D multiplicity bound $\le 3$ (`arrhenius_1rxn_at_most_3`), closed-form cusp monostability threshold $T_c \ge \gamma/4$ or $B \le 4 T_c^2 / (\gamma - 4 T_c)$ (`arrhenius_1rxn_monostable_threshold`), and exact cusp organizing center $(T_c, B, \gamma) = (1, 1, 8)$, $(T_*, \mathrm{Da}_*) = (4/3, \tfrac{1}{2} e^6)$ with $G = G' = G'' = 0$, $G''' = 81/8$ (`arrhenius_1rxn_exact_cusp`) — formally verified directly on `Real.exp` (building on Bilous–Amundson 1955; Uppal–Ray–Poore 1974).
   - **1D bistability** (`arrhenius_1rxn_bistable_3_and_folds`): **exact** steady-state count ($= 3$: 2 stable, 1 unstable) + 2 nondegenerate 1D saddle-node folds ($f = 0, f_T = 0, f_{TT} \neq 0, f_{T_c} = 1$).
   - **3D consecutive $A \to B \to C$ tristability** (`arrhenius_2rxn_tristable_5_and_folds`, formally certifying the 5-steady-state regime of Balakotaiah–Luss, *Chem. Eng. Sci.* **37**(3), 433–445, 1982, DOI `10.1016/0009-2509(82)80096-1`): at least 5 distinct positive steady states (3 exponentially stable via 3×3 Routh–Hurwitz on `fderivMatrix`, 2 unstable) + 4 nondegenerate 3D saddle-node folds ($f = 0$, $\det J = 0$, simple zero eigenvalue $c_2(J) > 0$, $F_2''(T^*) \neq 0$, $\partial_{T_c} F_2 = -1$).
   - **4D consecutive $A \to B \to C \to D$ tetrastability** (`arrhenius_3rxn_tetrastable_7_and_folds`, formally certifying in Lean 4 the seven-steady-state multi-reaction CSTR regime studied via singularity theory by Balakotaiah–Luss, *AIChE J.* **29**(4), 552–560, 1983, DOI `10.1002/aic.690290406`; *Chem. Eng. Sci.* **39**(5), 865–881, 1984, DOI `10.1016/0009-2509(84)85056-3`; and Farr–Aris, *Chem. Eng. Sci.* **41**(6), 1385–1402, 1986, DOI `10.1016/0009-2509(86)85226-5`): at least 7 distinct positive steady states (4 exponentially stable via 4×4 Routh–Hurwitz on `fderivMatrix`, 3 unstable) + 6 nondegenerate 4D saddle-node folds ($f = 0$, $\det J = 0$, simple zero eigenvalue $c_3(J) > 0$, $F_3''(T^*) \neq 0$, $\partial_{T_c} F_3 = -1$).

2. **Real-exponent Hill 2-gene MISA networks ($x^h / (K^h + x^h)$, $h \in \mathbb{R}_{>0}$)**
   - **Complete sharp all-real-exponent multistability dichotomy at $h = 1$** (`misa_unique_for_h_le_1`, `misa_cusp_window_all_h_gt_1`, `fderivMatrix_misa_eq`, `misa_multistable_all_h_gt_1`, `misa_sharp_multistability_dichotomy_h_eq_1`, `misa_sharp_dichotomy_h_eq_1`): universal uniqueness (at most one positive steady state) for **all** 8 positive asymmetric parameters and **all** 4 real exponents $h_1, h_2, h_3, h_4 \in (0, 1]$, versus true **exponential multistability** (at least 3 positive steady states: 2 exponentially stable nodes and 1 unstable node certified directly on `fderivMatrix`) of the common-exponent symmetric 2D MISA ODE for **every** real $h > 1$ (extending the integer-$h$ multistability analyses of Huang et al. 2007 and Guantes–Poyatos, *PLoS Comput. Biol.* **4**(11), e1000235, 2008, DOI `10.1371/journal.pcbi.1000235`; the mixed-exponent case where some $h_i \le 1$ and others $h_j > 1$ is not treated).
   - Certified **non-integer quadrastability** at $h = 3/2$, $(a, b, K) = (7/4, 2/5, 4)$ (`misa_h32_quadrastable_9`): at least 9 pairwise-distinct positive steady states (4 stable nodes, 4 saddles, 1 unstable node) directly on `Real.rpow` and `fderiv` via proven 2D $\ell_\infty$-Krawczyk boxes, plus 2 **nondegenerate 2D symmetric saddle-node folds** (`misa_h32_certified_folds`: $f = 0$, $\det J = 0$, simple zero eigenvalue $\mathrm{tr}(J) > 0$, quadratic nondegeneracy $\lambda_+'(u^*) \neq 0$, and parameter transversality $\partial_b f_0 > 0$).
   - Independent 250-digit verification (`verify_250dps.py`) also covers 2 asymmetric 2D Moore–Spence folds at $h = 3/2$ and 9-equilibrium quadrastability at $h = 5/4$, $(a, b, K) = (8/5, 2/5, 16)$.

3. **Pure Michaelis–Menten 1-species networks ($h = 1$, zero cooperativity)**
   - **Exact universal channel-count formula $\mu_{\mathrm{MM}}(m) = 2\lfloor m/2 \rfloor + 1$ for all $m \in \mathbb{N}$**:
     - Universal polynomial parity upper bound (`mm_1species_sharp_upper_bound`) proving at most $2\lfloor m/2 \rfloor + 1$ positive steady states for **every** $m \in \mathbb{N}$, with explicit corollaries $m \le 1 \implies \le 1$ (`mm_1species_m1_at_most_1`), $m \le 3 \implies \le 3$ (`mm_1species_m_le_3_at_most_3`, formal minimality of $m = 4$ for tristability), and $m \le 5 \implies \le 5$ (`mm_1species_m_le_5_at_most_5`, formal minimality of $m = 6$ for tetrastability).
     - General constructive partial-fraction theorems realizing **exactly** $2\lfloor m/2 \rfloor + 1$ positive steady states with alternating exponential stability for **every** $m \in \mathbb{N}$ with all $m$ channel rates strictly nonzero: even $m = 2k$ (`mm_1species_general_2k_plus_1`), odd $m = 2k+1$ (`mm_1species_general_2k_plus_1_odd`, appending one auxiliary negative root $-s$ with $s > \max_t a_t$), and unified all-$m$ (`mm_1species_exact_all_m`, including $m = 0, 1$).
     - Provably minimal integer witnesses: $m = 4$ tristability with **exact** steady-state set $\{1, 2, 3, 4, 5\}$ and 4 nondegenerate folds (`mm_1species_m4_tristable_5_and_folds`: $f = 0, f_x = 0, f_{xx} \neq 0, f_{v_0} = 1$), and $m = 6$ tetrastability with **exact** steady-state set $\{1, 2, 3, 4, 5, 6, 7\}$ (`mm_1species_m6_tetrastable_7`).

> **Scope note on exact vs. lower-bound equilibrium counts in Lean 4:** Lean 4 certifies **exact** positive steady-state counts (`∀ x > 0, f x = 0 ↔ ...`) for 1D Arrhenius ($= 3$) and all Michaelis–Menten theorems ($= 2k+1$, $= 5$ for $m=4$, $= 7$ for $m=6$). For 3D Arrhenius ($\ge 5$), 4D Arrhenius ($\ge 7$), and 2D Hill MISA at $h = 3/2$ ($\ge 9$), Lean 4 certifies pairwise-distinct lower bounds with proven stability classes, while global root counts are verified numerically in `verify_250dps.py`.

## Repository Structure

| Path | Description |
| --- | --- |
| `lean/CRNTNonMass/Interval.lean` | Bounded-denominator `QIv` ($D = 2^{64}$), proven-sound `QIv.expNeg` on `Real.exp`, 2×2 / 3×3 / 4×4 Routh–Hurwitz stability & instability theorems, and 2D $\ell_\infty$-Krawczyk contraction theorem. |
| `lean/CRNTNonMass/Arrhenius.lean` | Pillar 1: 1D/3D/4D exact Arrhenius CSTR theorems, Schur-complement determinant identities, exact 1D bistability, 3D tristability + 4 nondegenerate folds, 4D tetrastability + 6 nondegenerate folds. |
| `lean/CRNTNonMass/HillMISA.lean` | Pillar 2: complete sharp if-and-only-if $h = 1$ **multistability** dichotomy for all real $h > 0$, universal $h > 1$ window & 2D exponential multistability (2 stable + 1 unstable on `fderivMatrix`), certified $h = 3/2$ quadrastability ($\ge 9$) and 2 nondegenerate 2D folds on `Real.rpow` + `fderiv`. |
| `lean/CRNTNonMass/MichaelisMenten.lean` | Pillar 3: universal $2\lfloor m/2 \rfloor + 1$ upper bound for all $m \in \mathbb{N}$ (including formal minimality of $m = 4$ and $m = 6$), general even (`2k`), odd (`2k + 1`), and unified all-$m$ partial-fraction realizations, minimal integer $m = 4$ (+ 4 nondegenerate folds) and $m = 6$ witnesses. |
| `lean/CheckAxioms.lean` | Strict `#print axioms` audit for all 36 exported theorems (only `[propext, Classical.choice, Quot.sound]`). |
| `verify_250dps.py` | Standalone 250-digit `mpmath` + exact `fractions.Fraction` verifier (zero external solver dependencies). |
| `paper/crnt_nonmass_action.tex` / `.pdf` | Pure 7-bit ASCII AMS LaTeX paper and compiled PDF. |

## Verification

```bash
# 1. Independent 250-digit numerical & exact rational verification
python3 verify_250dps.py

# 2. Lean 4.36.0 formal verification & axiom audit (also runs automatically in CI)
cd lean
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

Companion mass-action CRNT repository: [`ivan-fr/crnt-multistationarity`](https://github.com/ivan-fr/crnt-multistationarity).

## Author

Ivan Besevic — ESIEE-IT, Pontoise, France (`ivan.besevic@edu.esiee-it.fr`, ORCID [`0009-0004-4124-1465`](https://orcid.org/0009-0004-4124-1465)).
