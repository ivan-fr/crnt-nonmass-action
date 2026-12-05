# Non-Mass-Action CRNT: Sharp Multistability Thresholds, Certified Tetrastability, and Exact Fold Bifurcations

[![CI](https://github.com/ivan-fr/crnt-nonmass-action/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/crnt-nonmass-action/actions/workflows/ci.yml)

Formal Lean 4.36.0 (`Mathlib v4.36.0`) proofs and independent 250-digit `mpmath` verification of sharp multistability obstructions, high-multiplicity witnesses (including 4D Arrhenius **tetrastability** and non-integer Hill **quadrastability**), and exact singular-Jacobian **fold / cusp bifurcations** across three non-mass-action kinetic families:

1. **Exact Arrhenius non-isothermal CSTRs ($e^{-\gamma_i/T}$)**
   - Sharp upper bound $\le 3$ positive steady states for 1-reaction $A \to B$ (`arrhenius_1rxn_at_most_3`).
   - Exact closed-form cusp monostability threshold: $T_c \ge \gamma/4$ or $B \le 4 T_c^2 / (\gamma - 4 T_c)$ (`arrhenius_1rxn_monostable_threshold`).
   - Exact cusp organizing center at $(T_c, B, \gamma) = (1, 1, 8)$, $(T_*, \mathrm{Da}_*) = (4/3, \tfrac{1}{2} e^6)$ with $G = G' = G'' = 0$ and $G''' = 81/8$ (`arrhenius_1rxn_exact_cusp`).
   - Certified 1D bistability (3 equilibria + 2 folds), 3D consecutive $A \to B \to C$ **tristability** (5 equilibria: 3 exponentially stable via 3×3 Routh–Hurwitz + 2 unstable; 4 exact 3D folds), and 4D consecutive $A \to B \to C \to D$ **tetrastability** (7 equilibria: 4 exponentially stable via 4×4 Routh–Hurwitz + 3 unstable; 6 exact 4D folds with $\det(\mathrm{fderivMatrix}) = 0$).

2. **Real-exponent Hill 2-gene MISA networks ($x^h / (K^h + x^h)$, $h \in \mathbb{R}_{>0}$)**
   - Sharp universal monostability obstruction at $h = 1$: for **all** 8 positive asymmetric parameters and **all** 4 real exponents $h_1, h_2, h_3, h_4 \in (0, 1]$, at most one positive steady state exists (`misa_unique_for_h_le_1`).
   - Universal cusp-to-positivity window $a_{\mathrm{fold}}(h) < a_0(h)$ for **every** real $h > 1$ (`misa_cusp_window_all_h_gt_1`).
   - Certified **9-equilibrium quadrastability** (4 stable nodes, 4 saddles, 1 unstable node) at non-integer exponent $h = 3/2$, $(a, b, K) = (7/4, 2/5, 4)$ directly on Mathlib's `Real.rpow` and `fderiv` via proven 2D $\ell_\infty$-Krawczyk boxes (`misa_h32_quadrastable_9`), plus 2 exact 2D symmetric fold bifurcations (`misa_h32_certified_folds`).
   - Independent 250-digit verification also covers 2 asymmetric 2D Moore–Spence folds at $h = 3/2$ and 9-equilibrium quadrastability at $h = 5/4$, $(a, b, K) = (8/5, 2/5, 16)$.

3. **Pure Michaelis–Menten 1-species networks ($h = 1$, zero cooperativity)**
   - Sharp channel-count parity obstructions: $m \le 1 \implies \le 1$ steady state (`mm_1species_m1_at_most_1`); $m \le 3 \implies \le 3$ steady states (`mm_1species_m_le_3_at_most_3`), proving tristability requires $m \ge 4$.
   - General constructive partial-fraction theorem realizing $2k+1$ positive steady states with alternating exponential stability for **every** $k \ge 1$ using $m = 2k$ channels (`mm_1species_general_2k_plus_1`).
   - Exact integer minimal witnesses: $m = 4$ tristability with steady states $\{1, 2, 3, 4, 5\}$ and 4 exact folds (`mm_1species_m4_tristable_5_and_folds`), and $m = 6$ tetrastability with steady states $\{1, 2, 3, 4, 5, 6, 7\}$ (`mm_1species_m6_tetrastable_7`).

## Repository Structure

| Path | Description |
| --- | --- |
| `lean/CRNTNonMass/Interval.lean` | Bounded-denominator `QIv` ($D = 2^{64}$), proven-sound `QIv.expNeg` on `Real.exp`, 2×2 / 3×3 / 4×4 Routh–Hurwitz stability & instability theorems, and 2D $\ell_\infty$-Krawczyk contraction theorem. |
| `lean/CRNTNonMass/Arrhenius.lean` | Pillar 1: 1D/3D/4D exact Arrhenius CSTR theorems, Schur-complement determinant identities, 3D tristability + 4 folds, 4D tetrastability + 6 folds. |
| `lean/CRNTNonMass/HillMISA.lean` | Pillar 2: sharp $h = 1$ dichotomy, universal $h > 1$ window, certified $h = 3/2$ 9-equilibrium quadrastability and 2D folds on `Real.rpow` + `fderiv`. |
| `lean/CRNTNonMass/MichaelisMenten.lean` | Pillar 3: $m \le 1, 3$ parity obstructions, general $2k+1$ partial-fraction construction, minimal integer $m = 4$ and $m = 6$ witnesses. |
| `lean/CheckAxioms.lean` | Strict `#print axioms` audit for all 27 exported theorems (only `[propext, Classical.choice, Quot.sound]`). |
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
