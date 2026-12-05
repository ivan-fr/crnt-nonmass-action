import CRNTNonMass.Interval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic

/-!
# Pillar 3: Sharp Channel-Count Hierarchy for Pure Michaelis-Menten Kinetics (h = 1)

This module proves sharp impossibility and constructive multistability theorems for
1-species pure Michaelis-Menten networks with zero cooperativity (`h = 1`):
  `x' = v0 - d*x + ∑_{i=1}^p v_i*x/(K_i + x) - ∑_{j=1}^q w_j*x/(M_j + x)`, `m = p + q`.

Main theorems:
1. `mm_1species_m1_at_most_1`: any `m ≤ 1` network has at most 1 positive steady state.
2. `mm_1species_m_le_3_at_most_3`: any `m ≤ 3` network (all `(p, q)` with `p + q ≤ 3`) has
   at most 3 positive steady states (sharp parity obstruction ruling out tristability at `m = 3`).
3. `mm_1species_general_2k_plus_1`: for EVERY `k ≥ 1`, any `2k` interleaved half-saturation
   constants and any `2k + 1` positive targets `r_0 < ... < r_{2k}`, there exist strictly positive
   rate constants achieving `2k + 1` exact positive steady states with alternating exponential
   stability (`k + 1` stable, `k` unstable).
4. `mm_1species_m4_tristable_5_and_folds`: minimal integer 4-channel witness with exact
   steady-state set `{1, 2, 3, 4, 5}` (3 stable, 2 unstable) and 4 exact fold bifurcations.
5. `mm_1species_m6_tetrastable_7`: minimal integer 6-channel witness with exact
   steady-state set `{1, 2, 3, 4, 5, 6, 7}` (4 stable, 3 unstable).
-/

namespace CRNTNonMass.MichaelisMenten

open scoped BigOperators

/-! ### 1. Sharp upper bounds and parity obstructions for `m ≤ 1` and `m ≤ 3` -/

/-- General 1-species Michaelis-Menten RHS with `m` signed channels (`c_i > 0` activation,
    `c_i < 0` inhibition, `c_i = 0` inactive channel). -/
noncomputable def mmRHS {m : ℕ} (v0 d : ℝ) (c K : Fin m → ℝ) (x : ℝ) : ℝ :=
  v0 - d * x + ∑ i : Fin m, c i * x / (K i + x)

/-- Sharp `m ≤ 1` obstruction: at most one positive steady state exists. -/
theorem mm_1species_m1_at_most_1 {v0 d c0 K0 x1 x2 : ℝ}
    (hv0 : 0 < v0) (hd : 0 < d) (hK0 : 0 < K0)
    (hx1 : 0 < x1) (hx2 : 0 < x2)
    (h1 : v0 - d * x1 + c0 * x1 / (K0 + x1) = 0)
    (h2 : v0 - d * x2 + c0 * x2 / (K0 + x2) = 0) :
    x1 = x2 := by
  have hd1 : K0 + x1 ≠ 0 := by linarith
  have hd2 : K0 + x2 ≠ 0 := by linarith
  have hp1 : -d * x1 ^ 2 + (v0 + c0 - d * K0) * x1 + v0 * K0 = 0 := by
    have h := congrArg (· * (K0 + x1)) h1
    simp only [zero_mul] at h
    field_simp [hd1] at h
    linarith
  have hp2 : -d * x2 ^ 2 + (v0 + c0 - d * K0) * x2 + v0 * K0 = 0 := by
    have h := congrArg (· * (K0 + x2)) h2
    simp only [zero_mul] at h
    field_simp [hd2] at h
    linarith
  by_contra hne
  have hdiff : (x1 - x2) * (-d * (x1 + x2) + (v0 + c0 - d * K0)) = 0 := by
    linear_combination hp1 - hp2
  have hlin : -d * (x1 + x2) + (v0 + c0 - d * K0) = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
  have hprod : v0 * K0 + d * x1 * x2 = 0 := by
    linear_combination hp1 - x1 * hlin
  nlinarith [mul_pos hv0 hK0, mul_pos (mul_pos hd hx1) hx2]

/-- A degree-`≤ 3` real polynomial vanishing at 4 pairwise-distinct points is identically zero. -/
private lemma cubic_four_roots_zero {d3 d2 d1 d0 r1 r2 r3 r4 : ℝ}
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h14 : r1 ≠ r4)
    (h23 : r2 ≠ r3) (h24 : r2 ≠ r4) (h34 : r3 ≠ r4)
    (hr1 : d3 * r1 ^ 3 + d2 * r1 ^ 2 + d1 * r1 + d0 = 0)
    (hr2 : d3 * r2 ^ 3 + d2 * r2 ^ 2 + d1 * r2 + d0 = 0)
    (hr3 : d3 * r3 ^ 3 + d2 * r3 ^ 2 + d1 * r3 + d0 = 0)
    (hr4 : d3 * r4 ^ 3 + d2 * r4 ^ 2 + d1 * r4 + d0 = 0) :
    d3 = 0 ∧ d2 = 0 ∧ d1 = 0 ∧ d0 = 0 := by
  have hsub2 : d3 * (r2 ^ 2 + r2 * r1 + r1 ^ 2) + d2 * (r2 + r1) + d1 = 0 := by
    have h : (r2 - r1) * (d3 * (r2 ^ 2 + r2 * r1 + r1 ^ 2) + d2 * (r2 + r1) + d1) = 0 := by
      linear_combination hr2 - hr1
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm h12))
  have hsub3 : d3 * (r3 ^ 2 + r3 * r1 + r1 ^ 2) + d2 * (r3 + r1) + d1 = 0 := by
    have h : (r3 - r1) * (d3 * (r3 ^ 2 + r3 * r1 + r1 ^ 2) + d2 * (r3 + r1) + d1) = 0 := by
      linear_combination hr3 - hr1
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm h13))
  have hsub4 : d3 * (r4 ^ 2 + r4 * r1 + r1 ^ 2) + d2 * (r4 + r1) + d1 = 0 := by
    have h : (r4 - r1) * (d3 * (r4 ^ 2 + r4 * r1 + r1 ^ 2) + d2 * (r4 + r1) + d1) = 0 := by
      linear_combination hr4 - hr1
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm h14))
  have hsub32 : d3 * (r3 + r2 + r1) + d2 = 0 := by
    have h : (r3 - r2) * (d3 * (r3 + r2 + r1) + d2) = 0 := by
      linear_combination hsub3 - hsub2
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm h23))
  have hsub42 : d3 * (r4 + r2 + r1) + d2 = 0 := by
    have h : (r4 - r2) * (d3 * (r4 + r2 + r1) + d2) = 0 := by
      linear_combination hsub4 - hsub2
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm h24))
  have hd3 : d3 = 0 := by
    have h : (r4 - r3) * d3 = 0 := by linear_combination hsub42 - hsub32
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm h34))
  have hd2 : d2 = 0 := by rw [hd3] at hsub32; linarith
  have hd1 : d1 = 0 := by rw [hd3, hd2] at hsub2; linarith
  have hd0 : d0 = 0 := by rw [hd3, hd2, hd1] at hr1; linarith
  exact ⟨hd3, hd2, hd1, hd0⟩

/-- Parity obstruction: a quartic with negative leading coefficient and positive constant term
    cannot have 4 pairwise-distinct positive roots. -/
private lemma quartic_neg_lead_pos_const_no_four_pos_roots {a4 a3 a2 a1 a0 r1 r2 r3 r4 : ℝ}
    (ha4 : a4 < 0) (ha0 : 0 < a0)
    (hpos1 : 0 < r1) (hpos2 : 0 < r2) (hpos3 : 0 < r3) (hpos4 : 0 < r4)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h14 : r1 ≠ r4)
    (h23 : r2 ≠ r3) (h24 : r2 ≠ r4) (h34 : r3 ≠ r4)
    (hr1 : a4 * r1 ^ 4 + a3 * r1 ^ 3 + a2 * r1 ^ 2 + a1 * r1 + a0 = 0)
    (hr2 : a4 * r2 ^ 4 + a3 * r2 ^ 3 + a2 * r2 ^ 2 + a1 * r2 + a0 = 0)
    (hr3 : a4 * r3 ^ 4 + a3 * r3 ^ 3 + a2 * r3 ^ 2 + a1 * r3 + a0 = 0)
    (hr4 : a4 * r4 ^ 4 + a3 * r4 ^ 3 + a2 * r4 ^ 2 + a1 * r4 + a0 = 0) :
    False := by
  let d3 := a3 + a4 * (r1 + r2 + r3 + r4)
  let d2 := a2 - a4 * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4)
  let d1 := a1 + a4 * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4)
  let d0 := a0 - a4 * (r1 * r2 * r3 * r4)
  have hdiff : ∀ z : ℝ,
      a4 * z ^ 4 + a3 * z ^ 3 + a2 * z ^ 2 + a1 * z + a0 -
        a4 * (z - r1) * (z - r2) * (z - r3) * (z - r4) =
      d3 * z ^ 3 + d2 * z ^ 2 + d1 * z + d0 := by
    intro z; dsimp only [d3, d2, d1, d0]; ring
  have hq : ∀ z : ℝ, a4 * z ^ 4 + a3 * z ^ 3 + a2 * z ^ 2 + a1 * z + a0 = 0 →
      (z - r1) * (z - r2) * (z - r3) * (z - r4) = 0 →
      d3 * z ^ 3 + d2 * z ^ 2 + d1 * z + d0 = 0 := by
    intro z h1 h2; rw [← hdiff z, h1]; linear_combination -a4 * h2
  have ⟨_, _, _, hd0⟩ := cubic_four_roots_zero h12 h13 h14 h23 h24 h34
    (hq r1 hr1 (by ring)) (hq r2 hr2 (by ring)) (hq r3 hr3 (by ring)) (hq r4 hr4 (by ring))
  have hprod : 0 < r1 * r2 * r3 * r4 := by positivity
  dsimp only [d0] at hd0
  nlinarith

/-- Sharp `m ≤ 3` parity obstruction: no 1-species pure Michaelis-Menten network with at most
    3 channels (any combination of activation and inhibition channels) can possess 4 distinct
    positive steady states. In particular, tristability (5 steady states) requires `m ≥ 4`. -/
theorem mm_1species_m_le_3_at_most_3 {v0 d : ℝ} {c K : Fin 3 → ℝ}
    (hv0 : 0 < v0) (hd : 0 < d) (hK : ∀ i, 0 < K i)
    (r : Fin 4 → ℝ) (hpos : ∀ j, 0 < r j) (hinj : Function.Injective r)
    (hzero : ∀ j, mmRHS v0 d c K (r j) = 0) :
    False := by
  let K0 := K 0; let K1 := K 1; let K2 := K 2
  let c0 := c 0; let c1 := c 1; let c2 := c 2
  let a4 : ℝ := -d
  let a3 : ℝ := v0 - d * (K0 + K1 + K2) + c0 + c1 + c2
  let a2 : ℝ := v0 * (K0 + K1 + K2) - d * (K0 * K1 + K0 * K2 + K1 * K2) +
    c0 * (K1 + K2) + c1 * (K0 + K2) + c2 * (K0 + K1)
  let a1 : ℝ := v0 * (K0 * K1 + K0 * K2 + K1 * K2) - d * (K0 * K1 * K2) +
    c0 * (K1 * K2) + c1 * (K0 * K2) + c2 * (K0 * K1)
  let a0 : ℝ := v0 * (K0 * K1 * K2)
  have hpoly : ∀ x : ℝ, 0 < x → mmRHS v0 d c K x = 0 →
      a4 * x ^ 4 + a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0 = 0 := by
    intro x hx hfx
    have h0 : K 0 + x ≠ 0 := by linarith [hK 0]
    have h1 : K 1 + x ≠ 0 := by linarith [hK 1]
    have h2 : K 2 + x ≠ 0 := by linarith [hK 2]
    have hmul := congrArg (· * ((K 0 + x) * (K 1 + x) * (K 2 + x))) hfx
    simp only [mmRHS, Fin.sum_univ_three, zero_mul] at hmul
    dsimp only [K0, K1, K2, c0, c1, c2, a4, a3, a2, a1, a0] at hmul ⊢
    field_simp [h0, h1, h2] at hmul
    linear_combination hmul
  have ha0 : 0 < a0 := by
    dsimp only [a0, K0, K1, K2]
    exact mul_pos hv0 (mul_pos (mul_pos (hK 0) (hK 1)) (hK 2))
  exact quartic_neg_lead_pos_const_no_four_pos_roots (by linarith : a4 < 0) ha0
    (hpos 0) (hpos 1) (hpos 2) (hpos 3)
    (fun h => by exact absurd (hinj h) (by decide))
    (fun h => by exact absurd (hinj h) (by decide))
    (fun h => by exact absurd (hinj h) (by decide))
    (fun h => by exact absurd (hinj h) (by decide))
    (fun h => by exact absurd (hinj h) (by decide))
    (fun h => by exact absurd (hinj h) (by decide))
    (hpoly (r 0) (hpos 0) (hzero 0))
    (hpoly (r 1) (hpos 1) (hzero 1))
    (hpoly (r 2) (hpos 2) (hzero 2))
    (hpoly (r 3) (hpos 3) (hzero 3))

/-! ### 2. General constructive rational-fraction theorem for ALL `k ≥ 1` (`2k + 1` steady states) -/

private lemma eval_sum_finset {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-- Universal sharp channel-count upper bound for ALL `m : ℕ`: any 1-species pure
    Michaelis-Menten network with `m` signed channels (`v0 > 0`, `d > 0`, `K_i > 0`,
    arbitrary `c_i ∈ ℝ`) admits at most `2 * (m / 2) + 1` distinct positive steady states.
    In particular, odd `m = 2k - 1` cannot exceed `2k - 1` steady states, so achieving
    `2k + 1` steady states (`k + 1`-stability) provably requires at least `m = 2k` channels. -/
theorem mm_1species_sharp_upper_bound (m : ℕ) {v0 d : ℝ} {c K : Fin m → ℝ}
    (hv0 : 0 < v0) (hd : 0 < d) (hK : ∀ i, 0 < K i)
    (r : Fin (2 * (m / 2) + 2) → ℝ) (hpos : ∀ j, 0 < r j) (hinj : Function.Injective r)
    (hzero : ∀ j, mmRHS v0 d c K (r j) = 0) :
    False := by
  let QK : Polynomial ℝ := ∏ i : Fin m, (Polynomial.C (K i) + Polynomial.X)
  have hQK_monic : QK.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => by
      simpa [add_comm] using Polynomial.monic_X_add_C (K i)
  have hQK_deg : QK.natDegree = m := by
    dsimp only [QK]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => by
      simpa [add_comm] using Polynomial.monic_X_add_C (K i))]
    simp
  let P : Polynomial ℝ :=
    (Polynomial.C v0 - Polynomial.C d * Polynomial.X) * QK +
    ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X *
      (∏ j ∈ Finset.univ.erase i, (Polynomial.C (K j) + Polynomial.X))
  let mainP : Polynomial ℝ := Polynomial.C (-d) * (Polynomial.X * QK)
  let restP : Polynomial ℝ :=
    Polynomial.C v0 * QK +
    ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X *
      (∏ j ∈ Finset.univ.erase i, (Polynomial.C (K j) + Polynomial.X))
  have hP_split : P = mainP + restP := by
    dsimp only [P, mainP, restP]
    rw [map_neg]
    ring
  have hXQK_monic : (Polynomial.X * QK).Monic := Polynomial.monic_X.mul hQK_monic
  have hXQK_deg : (Polynomial.X * QK).natDegree = m + 1 := by
    rw [Polynomial.natDegree_X_mul hQK_monic.ne_zero, hQK_deg]
  have hd_ne : (-d : ℝ) ≠ 0 := by linarith
  have hmain_deg : mainP.natDegree = m + 1 := by
    dsimp only [mainP]
    rw [Polynomial.natDegree_C_mul hd_ne, hXQK_deg]
  have hrest_deg : restP.natDegree ≤ m := by
    have h1 : (Polynomial.C v0 * QK).natDegree ≤ m := by
      calc (Polynomial.C v0 * QK).natDegree ≤ (Polynomial.C v0).natDegree + QK.natDegree :=
            Polynomial.natDegree_mul_le
        _ = m := by simp [hQK_deg]
    have h2 : (∑ i : Fin m, Polynomial.C (c i) * Polynomial.X *
          (∏ j ∈ Finset.univ.erase i, (Polynomial.C (K j) + Polynomial.X))).natDegree ≤ m := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun i _ => ?_⟩
      have hQi_deg : (∏ j ∈ Finset.univ.erase i, (Polynomial.C (K j) + Polynomial.X)).natDegree =
          m - 1 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => by
          simpa [add_comm] using Polynomial.monic_X_add_C (K j))]
        simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
      have hm1 : 1 ≤ m := by have := i.2; omega
      calc _ ≤ (Polynomial.C (c i) * Polynomial.X).natDegree +
              (∏ j ∈ Finset.univ.erase i, (Polynomial.C (K j) + Polynomial.X)).natDegree :=
              Polynomial.natDegree_mul_le
        _ ≤ ((Polynomial.C (c i)).natDegree + Polynomial.X.natDegree) + (m - 1) := by
              rw [hQi_deg]; exact Nat.add_le_add_right Polynomial.natDegree_mul_le _
        _ ≤ m := by simp; omega
    exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
  have hP_deg : P.natDegree = m + 1 := by
    rw [hP_split, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)]
    exact hmain_deg
  have hP_coeff : P.coeff (m + 1) = -d := by
    rw [hP_split, Polynomial.coeff_add,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : restP.natDegree < m + 1), add_zero]
    dsimp only [mainP]
    rw [Polynomial.coeff_C_mul, ← hXQK_deg, Polynomial.coeff_natDegree, hXQK_monic.leadingCoeff, mul_one]
  have hP_ne : P ≠ 0 := by
    intro h0
    have := hP_coeff
    rw [h0, Polynomial.coeff_zero] at this
    linarith
  have hP_eval_zero : ∀ j : Fin (2 * (m / 2) + 2), P.eval (r j) = 0 := by
    intro j
    have hx := hpos j
    have hfx := hzero j
    have hmul := congrArg (· * (∏ i : Fin m, (K i + r j))) hfx
    simp only [mmRHS, zero_mul, add_mul, Finset.sum_mul] at hmul
    have hsum_eq : (∑ i : Fin m, c i * r j / (K i + r j) * ∏ u : Fin m, (K u + r j)) =
        ∑ i : Fin m, c i * r j * ∏ u ∈ Finset.univ.erase i, (K u + r j) := by
      apply Finset.sum_congr rfl
      intro i _
      have hi_ne : K i + r j ≠ 0 := by linarith [hK i]
      have hsplit : (∏ u : Fin m, (K u + r j)) =
          (K i + r j) * ∏ u ∈ Finset.univ.erase i, (K u + r j) :=
        (Finset.mul_prod_erase Finset.univ (fun u => K u + r j) (Finset.mem_univ i)).symm
      rw [hsplit]
      field_simp [hi_ne]
    simp only [P, QK, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      eval_sum_finset, Polynomial.eval_prod, Polynomial.eval_C, Polynomial.eval_X]
    rw [← hsum_eq]
    exact hmul
  let S : Finset ℝ := Finset.univ.image r
  have hS_card : S.card = 2 * (m / 2) + 2 := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- Even `m = 2k`: `2 * (m / 2) + 2 = m + 2 > m + 1 = P.natDegree`:
    have hS_sub : S.val ⊆ P.roots := by
      intro z hz
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      have hz' : z ∈ S := hz
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hz'
      rcases hz' with ⟨j, rfl⟩
      exact hP_eval_zero j
    have hcard_le : S.card ≤ P.roots.card :=
      Multiset.card_le_card (Multiset.le_iff_subset S.nodup |>.mpr hS_sub)
    have hroots_le : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    omega
  · -- Odd `m = 2k + 1`: `2 * (m / 2) + 2 = m + 1` is EVEN, forcing `P = -d * ∏ (X - r_j)`
    -- and contradicting `P(0) > 0` vs `R(0) < 0`:
    have hn_eq : 2 * (m / 2) + 2 = m + 1 := by omega
    let R : Polynomial ℝ :=
      Polynomial.C (-d) * ∏ j : Fin (2 * (m / 2) + 2), (Polynomial.X - Polynomial.C (r j))
    have hRprod_monic : (∏ j : Fin (2 * (m / 2) + 2), (Polynomial.X - Polynomial.C (r j))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (r j)
    have hRprod_deg :
        (∏ j : Fin (2 * (m / 2) + 2), (Polynomial.X - Polynomial.C (r j))).natDegree = m + 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (r j))]
      simp [hn_eq]
    have hR_deg : R.natDegree = m + 1 := by
      dsimp only [R]
      rw [Polynomial.natDegree_C_mul hd_ne, hRprod_deg]
    have hR_coeff : R.coeff (m + 1) = -d := by
      dsimp only [R]
      rw [Polynomial.coeff_C_mul, ← hRprod_deg, Polynomial.coeff_natDegree,
        hRprod_monic.leadingCoeff, mul_one]
    let D : Polynomial ℝ := P - R
    have hD_zero : D = 0 := by
      by_contra hD_ne
      have hD_deg_le : D.natDegree ≤ m + 1 := by
        calc D.natDegree ≤ max P.natDegree R.natDegree := Polynomial.natDegree_sub_le _ _
          _ = m + 1 := by rw [hP_deg, hR_deg, max_self]
      have hD_deg_lt : D.natDegree < m + 1 := by
        refine lt_of_le_of_ne hD_deg_le ?_
        intro heq
        have hlc : D.coeff (m + 1) = 0 := by
          dsimp only [D]; rw [Polynomial.coeff_sub, hP_coeff, hR_coeff, sub_self]
        have hne0 : D.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hD_ne
        rw [Polynomial.leadingCoeff, heq] at hne0
        exact hne0 hlc
      have hS_sub : S.val ⊆ D.roots := by
        intro z hz
        rw [Polynomial.mem_roots hD_ne, Polynomial.IsRoot.def]
        have hz' : z ∈ S := hz
        simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hz'
        rcases hz' with ⟨j, rfl⟩
        dsimp only [D]
        rw [Polynomial.eval_sub, hP_eval_zero j]
        have hR0 : R.eval (r j) = 0 := by
          simp only [R, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C]
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _), mul_zero]
        rw [hR0, sub_zero]
      have hcard_le : S.card ≤ D.roots.card :=
        Multiset.card_le_card (Multiset.le_iff_subset S.nodup |>.mpr hS_sub)
      have hroots_le : D.roots.card ≤ D.natDegree := Polynomial.card_roots' D
      omega
    have hP_eq_R : P = R := sub_eq_zero.mp hD_zero
    have hP0_pos : 0 < P.eval 0 := by
      simp only [P, QK, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        eval_sum_finset, Polynomial.eval_prod, Polynomial.eval_C, Polynomial.eval_X,
        mul_zero, zero_mul, sub_zero, add_zero, Finset.sum_const_zero]
      exact mul_pos hv0 (Finset.prod_pos fun i _ => hK i)
    have hR0_neg : R.eval 0 < 0 := by
      simp only [R, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, zero_sub]
      rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      have hev : Even (2 * (m / 2) + 2) := ⟨m / 2 + 1, by omega⟩
      rw [hev.neg_one_pow, one_mul]
      have hprod_pos : 0 < ∏ j : Fin (2 * (m / 2) + 2), r j :=
        Finset.prod_pos fun j _ => hpos j
      nlinarith
    rw [hP_eq_R] at hP0_pos
    linarith

/-- Sharp `m ≤ 5` parity obstruction: no 1-species pure Michaelis-Menten network with at most
    5 channels can possess 6 distinct positive steady states. In particular, tetrastability
    (7 steady states) provably requires `m ≥ 6` channels, proving minimality of `mm6RHS`. -/
theorem mm_1species_m_le_5_at_most_5 {v0 d : ℝ} {c K : Fin 5 → ℝ}
    (hv0 : 0 < v0) (hd : 0 < d) (hK : ∀ i, 0 < K i)
    (r : Fin 6 → ℝ) (hpos : ∀ j, 0 < r j) (hinj : Function.Injective r)
    (hzero : ∀ j, mmRHS v0 d c K (r j) = 0) :
    False :=
  mm_1species_sharp_upper_bound 5 hv0 hd hK r hpos hinj hzero

/-- Exact rational-fraction construction achieving `2k + 1` positive steady states with `m = 2k`
    pure Michaelis-Menten channels (`k` inhibition + `k` activation) and strictly positive rates
    for EVERY `k ≥ 1`, with alternating exponential stability (`k + 1` stable, `k` unstable). -/
theorem mm_1species_general_2k_plus_1 (k : ℕ) (hk : 1 ≤ k)
    (a : Fin (2 * k) → ℝ) (ha_pos : ∀ t, 0 < a t) (ha_mono : StrictMono a)
    (r : Fin (2 * k + 1) → ℝ) (hr_pos : ∀ i, 0 < r i) (hr_mono : StrictMono r) :
    ∃ (v0 d : ℝ) (v w : Fin k → ℝ),
      0 < v0 ∧ 0 < d ∧ (∀ j, 0 < v j) ∧ (∀ j, 0 < w j) ∧
      let M : Fin k → ℝ := fun j => a ⟨2 * j.1, by omega⟩
      let K : Fin k → ℝ := fun j => a ⟨2 * j.1 + 1, by omega⟩
      let f : ℝ → ℝ := fun x =>
        v0 - d * x + (∑ j : Fin k, v j * x / (K j + x)) - (∑ j : Fin k, w j * x / (M j + x))
      (∀ x : ℝ, 0 < x →
        f x = -(∏ i : Fin (2 * k + 1), (x - r i)) / (∏ t : Fin (2 * k), (a t + x))) ∧
      (∀ x : ℝ, 0 < x → (f x = 0 ↔ ∃ i : Fin (2 * k + 1), x = r i)) ∧
      (∀ i : Fin (2 * k + 1),
        (Even i.1 → deriv f (r i) < 0) ∧ (Odd i.1 → 0 < deriv f (r i))) := by
  let A : Fin (2 * k) → ℝ := fun t =>
    (∏ i : Fin (2 * k + 1), (a t + r i)) /
    (∏ s ∈ Finset.univ.erase t, (a s - a t))
  have hprod_pos : ∀ t : Fin (2 * k), 0 < ∏ i : Fin (2 * k + 1), (a t + r i) := fun t =>
    Finset.prod_pos fun i _ => add_pos (ha_pos t) (hr_pos i)
  have hdenom_sign : ∀ t : Fin (2 * k),
      (Even t.1 → 0 < ∏ s ∈ Finset.univ.erase t, (a s - a t)) ∧
      (Odd t.1 → ∏ s ∈ Finset.univ.erase t, (a s - a t) < 0) := by
    intro t
    let Slt : Finset (Fin (2 * k)) := Finset.univ.filter (fun s => s < t)
    let Sgt : Finset (Fin (2 * k)) := Finset.univ.filter (fun s => t < s)
    have hdisj : Disjoint Slt Sgt := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
      exact lt_asymm hs1 hs2
    have hunion : Finset.univ.erase t = Slt ∪ Sgt := by
      ext s
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Slt, Sgt, Finset.mem_filter, true_and]
      exact ne_iff_lt_or_gt
    rw [hunion, Finset.prod_union hdisj]
    have hSgt_pos : 0 < ∏ s ∈ Sgt, (a s - a t) := by
      apply Finset.prod_pos
      intro s hs
      simp only [Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact sub_pos.mpr (ha_mono hs)
    have hSlt_eq : ∏ s ∈ Slt, (a s - a t) =
        (-1 : ℝ) ^ Slt.card * ∏ s ∈ Slt, (a t - a s) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro s _; ring
    have hSlt_abs_pos : 0 < ∏ s ∈ Slt, (a t - a s) := by
      apply Finset.prod_pos
      intro s hs
      simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact sub_pos.mpr (ha_mono hs)
    have hcard : Slt.card = t.1 := by
      have hbij : Slt.card = (Finset.range t.1).card := by
        apply Finset.card_bij (fun s _ => s.1)
        · intro s hs
          simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          exact Finset.mem_range.mpr hs
        · intro s1 _ s2 _ h; exact Fin.ext h
        · intro m hm
          rw [Finset.mem_range] at hm
          refine ⟨⟨m, lt_trans hm t.2⟩, ?_, rfl⟩
          simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hm
      rw [hbij, Finset.card_range]
    rw [hSlt_eq, hcard]
    constructor
    · intro hev
      rw [hev.neg_one_pow, one_mul]
      exact mul_pos hSlt_abs_pos hSgt_pos
    · intro hodd
      rw [hodd.neg_one_pow]
      have h := mul_pos hSlt_abs_pos hSgt_pos
      nlinarith
  let v0 : ℝ := (∏ i : Fin (2 * k + 1), r i) / (∏ t : Fin (2 * k), a t)
  let d : ℝ := 1
  let w : Fin k → ℝ := fun j => A ⟨2 * j.1, by omega⟩ / a ⟨2 * j.1, by omega⟩
  let v : Fin k → ℝ := fun j => -A ⟨2 * j.1 + 1, by omega⟩ / a ⟨2 * j.1 + 1, by omega⟩
  have hv0_pos : 0 < v0 :=
    div_pos (Finset.prod_pos fun i _ => hr_pos i) (Finset.prod_pos fun t _ => ha_pos t)
  have hw_pos : ∀ j : Fin k, 0 < w j := by
    intro j
    let t : Fin (2 * k) := ⟨2 * j.1, by omega⟩
    have ht_ev : Even t.1 := ⟨j.1, by dsimp [t]; omega⟩
    exact div_pos (div_pos (hprod_pos t) ((hdenom_sign t).1 ht_ev)) (ha_pos t)
  have hv_pos : ∀ j : Fin k, 0 < v j := by
    intro j
    let t : Fin (2 * k) := ⟨2 * j.1 + 1, by omega⟩
    have ht_odd : Odd t.1 := ⟨j.1, rfl⟩
    have hA_neg : A t < 0 := div_neg_of_pos_of_neg (hprod_pos t) ((hdenom_sign t).2 ht_odd)
    exact div_pos (by linarith) (ha_pos t)
  refine ⟨v0, d, v, w, hv0_pos, by norm_num, hv_pos, hw_pos, ?_⟩
  dsimp only
  let M : Fin k → ℝ := fun j => a ⟨2 * j.1, by omega⟩
  let K : Fin k → ℝ := fun j => a ⟨2 * j.1 + 1, by omega⟩
  let f : ℝ → ℝ := fun x =>
    v0 - d * x + (∑ j : Fin k, v j * x / (K j + x)) - (∑ j : Fin k, w j * x / (M j + x))
  -- Polynomial identity via `Polynomial.card_roots'` at the `2k + 1` distinct points `{0, -a_t}`:
  let P_L : Polynomial ℝ :=
    (Polynomial.C v0 - Polynomial.X) * (∏ t : Fin (2 * k), (Polynomial.C (a t) + Polynomial.X)) +
    ∑ t : Fin (2 * k), Polynomial.C (-A t / a t) * Polynomial.X *
      (∏ s ∈ Finset.univ.erase t, (Polynomial.C (a s) + Polynomial.X))
  let P_R : Polynomial ℝ := -(∏ i : Fin (2 * k + 1), (Polynomial.X - Polynomial.C (r i)))
  have hPL_eq_PR : P_L = P_R := by
    let D : Polynomial ℝ := P_L - P_R
    have hD_eval0 : D.eval 0 = 0 := by
      simp only [D, P_L, P_R, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_neg, eval_sum_finset, Polynomial.eval_prod,
        Polynomial.eval_C, Polynomial.eval_X, sub_zero, add_zero, mul_zero, zero_mul,
        Finset.sum_const_zero, zero_sub]
      have hprod_neg : (∏ i : Fin (2 * k + 1), (-r i)) = -(∏ i : Fin (2 * k + 1), r i) := by
        rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
        have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
        rw [hodd.neg_one_pow, neg_one_mul]
      rw [hprod_neg, neg_neg]
      have hden_ne : (∏ t : Fin (2 * k), a t) ≠ 0 :=
        ne_of_gt (Finset.prod_pos fun t _ => ha_pos t)
      dsimp only [v0]
      field_simp [hden_ne]
      ring
    have hD_eval_at : ∀ t : Fin (2 * k), D.eval (-a t) = 0 := by
      intro t
      simp only [D, P_L, P_R, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_neg, eval_sum_finset, Polynomial.eval_prod,
        Polynomial.eval_C, Polynomial.eval_X]
      have hterm1 : (∏ u : Fin (2 * k), (a u + -a t)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t) (by ring)
      have hsum : (∑ u : Fin (2 * k), (-A u / a u) * (-a t) *
          (∏ s ∈ Finset.univ.erase u, (a s + -a t))) =
          (-A t / a t) * (-a t) * (∏ s ∈ Finset.univ.erase t, (a s + -a t)) := by
        rw [Finset.sum_eq_single t]
        · intro u _ hut
          have h0 : (∏ s ∈ Finset.univ.erase u, (a s + -a t)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hut.symm, Finset.mem_univ t⟩) (by ring)
          rw [h0, mul_zero]
        · intro ht; exact absurd (Finset.mem_univ t) ht
      rw [hterm1, mul_zero, zero_add, hsum]
      have hprod_r : (∏ i : Fin (2 * k + 1), (-a t - r i)) =
          -(∏ i : Fin (2 * k + 1), (a t + r i)) := by
        have h1 : ∀ i : Fin (2 * k + 1), -a t - r i = -(a t + r i) := fun i => by ring
        simp_rw [h1, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
        have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
        rw [hodd.neg_one_pow, neg_one_mul]
      rw [hprod_r, neg_neg]
      have hden_ne : (∏ s ∈ Finset.univ.erase t, (a s - a t)) ≠ 0 := by
        rcases Nat.even_or_odd t.1 with hev | hodd
        · exact ne_of_gt ((hdenom_sign t).1 hev)
        · exact ne_of_lt ((hdenom_sign t).2 hodd)
      have hat_ne : a t ≠ 0 := ne_of_gt (ha_pos t)
      have hprod_eq : (∏ s ∈ Finset.univ.erase t, (a s + -a t)) =
          (∏ s ∈ Finset.univ.erase t, (a s - a t)) := by
        apply Finset.prod_congr rfl; intro s _; ring
      rw [hprod_eq]
      dsimp only [A]
      field_simp [hat_ne, hden_ne]
      ring
    -- Degree of `D` is `≤ 2k` because the leading `-X^(2k+1)` terms cancel:
    have hD_deg : D.natDegree ≤ 2 * k := by
      have hPR_monic : (∏ i : Fin (2 * k + 1), (Polynomial.X - Polynomial.C (r i))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (r i)
      have hPR_deg : (∏ i : Fin (2 * k + 1), (Polynomial.X - Polynomial.C (r i))).natDegree =
          2 * k + 1 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (r i))]
        simp
      have hQ_monic : (∏ t : Fin (2 * k), (Polynomial.C (a t) + Polynomial.X)).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun t _ => by
          simpa [add_comm] using Polynomial.monic_X_add_C (a t)
      have hQ_deg : (∏ t : Fin (2 * k), (Polynomial.C (a t) + Polynomial.X)).natDegree = 2 * k := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun t _ => by
          simpa [add_comm] using Polynomial.monic_X_add_C (a t))]
        simp
      -- Rewrite `D` as `C v0 * Q + sum_t (...) + (prod(X - r_i) - X * Q)`:
      have hD_split : D =
          Polynomial.C v0 * (∏ t : Fin (2 * k), (Polynomial.C (a t) + Polynomial.X)) +
          (∑ t : Fin (2 * k), Polynomial.C (-A t / a t) * Polynomial.X *
            (∏ s ∈ Finset.univ.erase t, (Polynomial.C (a s) + Polynomial.X))) +
          ((∏ i : Fin (2 * k + 1), (Polynomial.X - Polynomial.C (r i))) -
            Polynomial.X * (∏ t : Fin (2 * k), (Polynomial.C (a t) + Polynomial.X))) := by
        dsimp only [D, P_L, P_R]; ring
      rw [hD_split]
      have hd1 : (Polynomial.C v0 * ∏ t : Fin (2 * k), (Polynomial.C (a t) + Polynomial.X)).natDegree ≤
          2 * k := by
        calc _ ≤ (Polynomial.C v0).natDegree +
                (∏ t : Fin (2 * k), (Polynomial.C (a t) + Polynomial.X)).natDegree :=
                Polynomial.natDegree_mul_le
          _ = 2 * k := by simp [hQ_deg]
      have hd2 : (∑ t : Fin (2 * k), Polynomial.C (-A t / a t) * Polynomial.X *
            (∏ s ∈ Finset.univ.erase t, (Polynomial.C (a s) + Polynomial.X))).natDegree ≤ 2 * k := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun t _ => ?_⟩
        have hQt_deg : (∏ s ∈ Finset.univ.erase t, (Polynomial.C (a s) + Polynomial.X)).natDegree =
            2 * k - 1 := by
          rw [Polynomial.natDegree_prod_of_monic _ _ (fun s _ => by
            simpa [add_comm] using Polynomial.monic_X_add_C (a s))]
          simp [Finset.card_erase_of_mem (Finset.mem_univ t)]
        calc _ ≤ (Polynomial.C (-A t / a t) * Polynomial.X).natDegree +
                (∏ s ∈ Finset.univ.erase t, (Polynomial.C (a s) + Polynomial.X)).natDegree :=
                Polynomial.natDegree_mul_le
          _ ≤ ((Polynomial.C (-A t / a t)).natDegree + Polynomial.X.natDegree) + (2 * k - 1) := by
                rw [hQt_deg]; exact Nat.add_le_add_right Polynomial.natDegree_mul_le _
          _ ≤ 2 * k := by simp; omega
      have hd3 : ((∏ i : Fin (2 * k + 1), (Polynomial.X - Polynomial.C (r i))) -
            Polynomial.X * (∏ t : Fin (2 * k), (Polynomial.C (a t) + Polynomial.X))).natDegree ≤
          2 * k := by
        let p1 := ∏ i : Fin (2 * k + 1), (Polynomial.X - Polynomial.C (r i))
        let p2 := Polynomial.X * (∏ t : Fin (2 * k), (Polynomial.C (a t) + Polynomial.X))
        change (p1 - p2).natDegree ≤ 2 * k
        have hp2_monic : p2.Monic := Polynomial.monic_X.mul hQ_monic
        have hp2_deg : p2.natDegree = 2 * k + 1 := by
          dsimp only [p2]
          rw [Polynomial.natDegree_X_mul hQ_monic.ne_zero, hQ_deg]
        by_cases hsub : p1 - p2 = 0
        · simp [hsub]
        · have hlt : (p1 - p2).natDegree < 2 * k + 1 := by
            have hle : (p1 - p2).natDegree ≤ 2 * k + 1 := by
              calc (p1 - p2).natDegree ≤ max p1.natDegree p2.natDegree := Polynomial.natDegree_sub_le _ _
                _ = 2 * k + 1 := by rw [hPR_deg, hp2_deg, max_self]
            refine lt_of_le_of_ne hle ?_
            intro heq
            have hlc : (p1 - p2).coeff (2 * k + 1) = 0 := by
              rw [Polynomial.coeff_sub, ← hPR_deg, Polynomial.coeff_natDegree, hPR_monic.leadingCoeff,
                hPR_deg, ← hp2_deg, Polynomial.coeff_natDegree, hp2_monic.leadingCoeff, sub_self]
            have hne0 : (p1 - p2).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hsub
            rw [Polynomial.leadingCoeff, heq] at hne0
            exact hne0 hlc
          omega
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le hd1 hd2)) hd3)
    -- `D` has `2k + 1` distinct roots `{0} ∪ {-a_t}`, exceeding `D.natDegree ≤ 2k`, so `D = 0`:
    have hD_zero : D = 0 := by
      by_contra hD_ne
      let S : Finset ℝ := insert 0 (Finset.univ.image (fun t : Fin (2 * k) => -a t))
      have h0_not_mem : (0 : ℝ) ∉ Finset.univ.image (fun t : Fin (2 * k) => -a t) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro t ht
        linarith [ha_pos t]
      have hS_card : S.card = 2 * k + 1 := by
        rw [Finset.card_insert_of_notMem h0_not_mem, Finset.card_image_of_injective]
        · simp
        · intro t1 t2 h
          exact ha_mono.injective (by linarith)
      have hS_sub : S.val ⊆ D.roots := by
        intro z hz
        rw [Polynomial.mem_roots hD_ne, Polynomial.IsRoot.def]
        have hz' : z ∈ S := hz
        simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hz'
        rcases hz' with rfl | ⟨t, rfl⟩
        · exact hD_eval0
        · exact hD_eval_at t
      have hcard_le : S.card ≤ D.roots.card := by
        have hnd : S.val.Nodup := S.nodup
        exact Multiset.card_le_card (Multiset.le_iff_subset hnd |>.mpr hS_sub)
      have hroots_le : D.roots.card ≤ D.natDegree := Polynomial.card_roots' D
      omega
    exact sub_eq_zero.mp hD_zero
  -- Relate `f x` to `P_L.eval x / ∏ (a_t + x)`:
  have hf_eq : ∀ x : ℝ, 0 < x →
      f x = -(∏ i : Fin (2 * k + 1), (x - r i)) / (∏ t : Fin (2 * k), (a t + x)) := by
    intro x hx
    have hQ_pos : 0 < ∏ t : Fin (2 * k), (a t + x) :=
      Finset.prod_pos fun t _ => add_pos (ha_pos t) hx
    have hQ_ne : (∏ t : Fin (2 * k), (a t + x)) ≠ 0 := ne_of_gt hQ_pos
    -- Split the `2k`-term sum into even (`M_j`) and odd (`K_j`) indices:
    have hsum_split : (∑ t : Fin (2 * k), (-A t / a t) * x / (a t + x)) =
        (∑ j : Fin k, v j * x / (K j + x)) - (∑ j : Fin k, w j * x / (M j + x)) := by
      have hpair : ∀ j : Fin k,
          (-A ⟨2 * j.1, by omega⟩ / a ⟨2 * j.1, by omega⟩) * x / (a ⟨2 * j.1, by omega⟩ + x) +
          (-A ⟨2 * j.1 + 1, by omega⟩ / a ⟨2 * j.1 + 1, by omega⟩) * x /
            (a ⟨2 * j.1 + 1, by omega⟩ + x) =
          v j * x / (K j + x) - w j * x / (M j + x) := by
        intro j; dsimp only [v, w, K, M]; ring
      rw [← Finset.sum_sub_distrib]
      simp_rw [← hpair, Finset.sum_add_distrib]
      -- Reindex `Fin (2 * k)` by `Fin k ⊕ Fin k`:
      let e : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
        { toFun := Sum.elim (fun j => ⟨2 * j.1, by omega⟩) (fun j => ⟨2 * j.1 + 1, by omega⟩)
          invFun := fun t => if h : t.1 % 2 = 0 then Sum.inl ⟨t.1 / 2, by omega⟩
                             else Sum.inr ⟨t.1 / 2, by omega⟩
          left_inv := fun s => by
            cases s with
            | inl j =>
              have hmod : (2 * j.1) % 2 = 0 := by omega
              simp [hmod]
            | inr j =>
              have hmod : (2 * j.1 + 1) % 2 ≠ 0 := by omega
              have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
              simp [hmod, hdiv]
          right_inv := fun t => by
            by_cases h : t.1 % 2 = 0
            · simp only [h, ↓reduceDIte, Sum.elim_inl]
              ext; dsimp; omega
            · simp only [h, ↓reduceDIte, Sum.elim_inr]
              ext; dsimp; omega }
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      rfl
    have hf_rewrite : f x = v0 - x + ∑ t : Fin (2 * k), (-A t / a t) * x / (a t + x) := by
      dsimp only [f, d]
      rw [one_mul, hsum_split]
      ring
    rw [hf_rewrite, eq_div_iff hQ_ne]
    have hev := congrArg (Polynomial.eval x) hPL_eq_PR
    simp only [P_L, P_R, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_neg, eval_sum_finset, Polynomial.eval_prod,
      Polynomial.eval_C, Polynomial.eval_X] at hev
    rw [← hev, add_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    have hatx : a t + x ≠ 0 := by linarith [ha_pos t]
    have hsplit_prod : (∏ u : Fin (2 * k), (a u + x)) =
        (a t + x) * (∏ s ∈ Finset.univ.erase t, (a s + x)) :=
      (Finset.mul_prod_erase Finset.univ (fun u => a u + x) (Finset.mem_univ t)).symm
    rw [hsplit_prod]
    field_simp [hatx]
  refine ⟨hf_eq, ?_, ?_⟩
  · -- Exact root characterization on `(0, ∞)`:
    intro x hx
    change f x = 0 ↔ ∃ i : Fin (2 * k + 1), x = r i
    rw [hf_eq x hx]
    have hQ_ne : (∏ t : Fin (2 * k), (a t + x)) ≠ 0 :=
      ne_of_gt (Finset.prod_pos (s := Finset.univ) fun t _ => add_pos (ha_pos t) hx)
    rw [div_eq_zero_iff, neg_eq_zero, Finset.prod_eq_zero_iff]
    constructor
    · rintro (⟨i, _, hi⟩ | hQ0)
      · exact ⟨i, sub_eq_zero.mp hi⟩
      · exact absurd hQ0 hQ_ne
    · rintro ⟨i, rfl⟩
      exact Or.inl ⟨i, Finset.mem_univ i, sub_self _⟩
  · -- Exact derivative signs at every `r i` (alternating exponential stability):
    intro i
    let g : ℝ → ℝ := fun x =>
      -(∏ j : Fin (2 * k + 1), (x - r j)) / (∏ t : Fin (2 * k), (a t + x))
    have hfg_nhds : f =ᶠ[nhds (r i)] g := by
      filter_upwards [lt_mem_nhds (hr_pos i)] with x hx
      exact hf_eq x hx
    rw [hfg_nhds.deriv_eq]
    -- Write `g x = (x - r i) * h x` where `h x = -(∏_{j≠i} (x - r j)) / (∏ (a t + x))`:
    let h : ℝ → ℝ := fun x =>
      -(∏ j ∈ Finset.univ.erase i, (x - r j)) / (∏ t : Fin (2 * k), (a t + x))
    have hg_eq : g = fun x => (x - r i) * h x := by
      ext x
      dsimp only [g, h]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => x - r j) (Finset.mem_univ i)]
      ring
    have hQ_pos : 0 < ∏ t : Fin (2 * k), (a t + r i) :=
      Finset.prod_pos (s := Finset.univ) fun t _ => add_pos (ha_pos t) (hr_pos i)
    have hh_cont : ContinuousAt h (r i) := by
      dsimp only [h]
      have hnum : ContinuousAt (fun x : ℝ => -(∏ j ∈ Finset.univ.erase i, (x - r j))) (r i) := by
        fun_prop
      have hden : ContinuousAt (fun x : ℝ => ∏ t : Fin (2 * k), (a t + x)) (r i) := by
        fun_prop
      exact hnum.div hden (ne_of_gt hQ_pos)
    have hderiv_g : HasDerivAt g (h (r i)) (r i) := by
      rw [hg_eq]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hsim : (fun t : ℝ => t⁻¹ • (((r i + t - r i) * h (r i + t)) - (r i - r i) * h (r i))) =ᶠ[nhdsWithin 0 {(0 : ℝ)}ᶜ]
          fun t : ℝ => h (r i + t) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : t ≠ 0 := ht
        simp only [smul_eq_mul, add_sub_cancel_left, sub_self, zero_mul, sub_zero]
        field_simp [ht']
      rw [Filter.tendsto_congr' hsim]
      have hh0 : ContinuousAt h (r i + 0) := by simpa using hh_cont
      have hcomp : ContinuousAt (fun t : ℝ => h (r i + t)) 0 :=
        hh0.comp (by fun_prop : ContinuousAt (fun t : ℝ => r i + t) 0)
      simpa using hcomp.tendsto.mono_left nhdsWithin_le_nhds
    rw [hderiv_g.deriv]
    -- Determine exact sign of `h (r i) = -(∏_{j≠i} (r i - r j)) / Q(r i)`:
    let Rlt : Finset (Fin (2 * k + 1)) := Finset.univ.filter (fun j => j < i)
    let Rgt : Finset (Fin (2 * k + 1)) := Finset.univ.filter (fun j => i < j)
    have hdisj : Disjoint Rlt Rgt := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Rlt, Rgt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact lt_asymm h1 h2
    have hunion : Finset.univ.erase i = Rlt ∪ Rgt := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Rlt, Rgt, Finset.mem_filter, true_and]
      exact ne_iff_lt_or_gt
    have hRlt_pos : 0 < ∏ j ∈ Rlt, (r i - r j) :=
      Finset.prod_pos fun j hj => by
        simp only [Rlt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact sub_pos.mpr (hr_mono hj)
    have hRgt_eq : ∏ j ∈ Rgt, (r i - r j) =
        (-1 : ℝ) ^ Rgt.card * ∏ j ∈ Rgt, (r j - r i) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro j _; ring
    have hRgt_abs_pos : 0 < ∏ j ∈ Rgt, (r j - r i) :=
      Finset.prod_pos fun j hj => by
        simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact sub_pos.mpr (hr_mono hj)
    have hRgt_card : Rgt.card = 2 * k - i.1 := by
      have hbij : Rgt.card = (Finset.range (2 * k - i.1)).card := by
        apply Finset.card_bij (fun j _ => j.1 - i.1 - 1)
        · intro j hj
          simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [Finset.mem_range]; omega
        · intro j1 hj1 j2 hj2 h
          simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          exact Fin.ext (by omega)
        · intro m hm
          rw [Finset.mem_range] at hm
          have hi2 := i.2
          refine ⟨⟨i.1 + m + 1, by omega⟩, ?_, by dsimp only; omega⟩
          simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Fin.mk_lt_mk.mpr (by omega)
      rw [hbij, Finset.card_range]
    dsimp only [h]
    rw [hunion, Finset.prod_union hdisj, hRgt_eq, hRgt_card]
    constructor
    · intro hev
      have hi2 := i.2
      have hev' : Even (2 * k - i.1) := by
        rcases hev with ⟨m, hm⟩
        refine ⟨k - m, by omega⟩
      rw [hev'.neg_one_pow, one_mul]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hRlt_pos hRgt_abs_pos)) hQ_pos
    · intro hodd
      have hi2 := i.2
      have hodd' : Odd (2 * k - i.1) := by
        rcases hodd with ⟨m, hm⟩
        refine ⟨k - m - 1, by omega⟩
      rw [hodd'.neg_one_pow]
      have hpos_num : 0 < -((∏ j ∈ Rlt, (r i - r j)) * (-1 * ∏ j ∈ Rgt, (r j - r i))) := by
        have := mul_pos hRlt_pos hRgt_abs_pos
        nlinarith
      exact div_pos hpos_num hQ_pos

/-- Exact rational-fraction construction achieving `2k + 1` positive steady states with odd
    `m = 2k + 1` pure Michaelis-Menten channels (`k + 1` inhibition + `k` activation) and
    strictly positive rates for EVERY `k : ℕ` (including `m = 1` at `k = 0`), by appending one
    auxiliary negative root `-s` with `s > max_t a_t` so all `2k + 1` residues strictly alternate
    in sign and the positive steady-state set remains identically `{r_0, ..., r_{2k}}`. -/
theorem mm_1species_general_2k_plus_1_odd (k : ℕ)
    (a : Fin (2 * k + 1) → ℝ) (ha_pos : ∀ t, 0 < a t) (ha_mono : StrictMono a)
    (r : Fin (2 * k + 1) → ℝ) (hr_pos : ∀ i, 0 < r i) (hr_mono : StrictMono r)
    (s : ℝ) (hs : ∀ t, a t < s) :
    ∃ (v0 d : ℝ) (v : Fin k → ℝ) (w : Fin (k + 1) → ℝ),
      0 < v0 ∧ 0 < d ∧ (∀ j, 0 < v j) ∧ (∀ j, 0 < w j) ∧
      let M : Fin (k + 1) → ℝ := fun j => a ⟨2 * j.1, by omega⟩
      let K : Fin k → ℝ := fun j => a ⟨2 * j.1 + 1, by omega⟩
      let f : ℝ → ℝ := fun x =>
        v0 - d * x + (∑ j : Fin k, v j * x / (K j + x)) -
          (∑ j : Fin (k + 1), w j * x / (M j + x))
      (∀ x : ℝ, 0 < x →
        f x = -((x + s) * ∏ i : Fin (2 * k + 1), (x - r i)) /
          (∏ t : Fin (2 * k + 1), (a t + x))) ∧
      (∀ x : ℝ, 0 < x → (f x = 0 ↔ ∃ i : Fin (2 * k + 1), x = r i)) ∧
      (∀ i : Fin (2 * k + 1),
        (Even i.1 → deriv f (r i) < 0) ∧ (Odd i.1 → 0 < deriv f (r i))) := by
  have hs_pos : 0 < s := lt_trans (ha_pos ⟨0, by omega⟩) (hs ⟨0, by omega⟩)
  let A : Fin (2 * k + 1) → ℝ := fun t =>
    ((s - a t) * ∏ i : Fin (2 * k + 1), (a t + r i)) /
    (∏ u ∈ Finset.univ.erase t, (a u - a t))
  have hnum_pos : ∀ t : Fin (2 * k + 1),
      0 < (s - a t) * ∏ i : Fin (2 * k + 1), (a t + r i) := fun t =>
    mul_pos (sub_pos.mpr (hs t)) (Finset.prod_pos fun i _ => add_pos (ha_pos t) (hr_pos i))
  have hdenom_sign : ∀ t : Fin (2 * k + 1),
      (Even t.1 → 0 < ∏ u ∈ Finset.univ.erase t, (a u - a t)) ∧
      (Odd t.1 → ∏ u ∈ Finset.univ.erase t, (a u - a t) < 0) := by
    intro t
    let Slt : Finset (Fin (2 * k + 1)) := Finset.univ.filter (fun u => u < t)
    let Sgt : Finset (Fin (2 * k + 1)) := Finset.univ.filter (fun u => t < u)
    have hdisj : Disjoint Slt Sgt := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
      exact lt_asymm hu1 hu2
    have hunion : Finset.univ.erase t = Slt ∪ Sgt := by
      ext u
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Slt, Sgt, Finset.mem_filter, true_and]
      exact ne_iff_lt_or_gt
    rw [hunion, Finset.prod_union hdisj]
    have hSgt_pos : 0 < ∏ u ∈ Sgt, (a u - a t) := by
      apply Finset.prod_pos
      intro u hu
      simp only [Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact sub_pos.mpr (ha_mono hu)
    have hSlt_eq : ∏ u ∈ Slt, (a u - a t) =
        (-1 : ℝ) ^ Slt.card * ∏ u ∈ Slt, (a t - a u) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro u _; ring
    have hSlt_abs_pos : 0 < ∏ u ∈ Slt, (a t - a u) := by
      apply Finset.prod_pos
      intro u hu
      simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact sub_pos.mpr (ha_mono hu)
    have hcard : Slt.card = t.1 := by
      have hbij : Slt.card = (Finset.range t.1).card := by
        apply Finset.card_bij (fun u _ => u.1)
        · intro u hu
          simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact Finset.mem_range.mpr hu
        · intro u1 _ u2 _ h; exact Fin.ext h
        · intro m hm
          rw [Finset.mem_range] at hm
          refine ⟨⟨m, lt_trans hm t.2⟩, ?_, rfl⟩
          simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hm
      rw [hbij, Finset.card_range]
    rw [hSlt_eq, hcard]
    constructor
    · intro hev
      rw [hev.neg_one_pow, one_mul]
      exact mul_pos hSlt_abs_pos hSgt_pos
    · intro hodd
      rw [hodd.neg_one_pow]
      have h := mul_pos hSlt_abs_pos hSgt_pos
      nlinarith
  let v0 : ℝ := (s * ∏ i : Fin (2 * k + 1), r i) / (∏ t : Fin (2 * k + 1), a t)
  let d : ℝ := 1
  let w : Fin (k + 1) → ℝ := fun j => A ⟨2 * j.1, by omega⟩ / a ⟨2 * j.1, by omega⟩
  let v : Fin k → ℝ := fun j => -A ⟨2 * j.1 + 1, by omega⟩ / a ⟨2 * j.1 + 1, by omega⟩
  have hv0_pos : 0 < v0 :=
    div_pos (mul_pos hs_pos (Finset.prod_pos fun i _ => hr_pos i))
      (Finset.prod_pos fun t _ => ha_pos t)
  have hw_pos : ∀ j : Fin (k + 1), 0 < w j := by
    intro j
    let t : Fin (2 * k + 1) := ⟨2 * j.1, by omega⟩
    have ht_ev : Even t.1 := ⟨j.1, by dsimp [t]; omega⟩
    exact div_pos (div_pos (hnum_pos t) ((hdenom_sign t).1 ht_ev)) (ha_pos t)
  have hv_pos : ∀ j : Fin k, 0 < v j := by
    intro j
    let t : Fin (2 * k + 1) := ⟨2 * j.1 + 1, by omega⟩
    have ht_odd : Odd t.1 := ⟨j.1, rfl⟩
    have hA_neg : A t < 0 := div_neg_of_pos_of_neg (hnum_pos t) ((hdenom_sign t).2 ht_odd)
    exact div_pos (by linarith) (ha_pos t)
  refine ⟨v0, d, v, w, hv0_pos, by norm_num, hv_pos, hw_pos, ?_⟩
  dsimp only
  let M : Fin (k + 1) → ℝ := fun j => a ⟨2 * j.1, by omega⟩
  let K : Fin k → ℝ := fun j => a ⟨2 * j.1 + 1, by omega⟩
  let f : ℝ → ℝ := fun x =>
    v0 - d * x + (∑ j : Fin k, v j * x / (K j + x)) -
      (∑ j : Fin (k + 1), w j * x / (M j + x))
  let P_L : Polynomial ℝ :=
    (Polynomial.C v0 - Polynomial.X) *
      (∏ t : Fin (2 * k + 1), (Polynomial.C (a t) + Polynomial.X)) +
    ∑ t : Fin (2 * k + 1), Polynomial.C (-A t / a t) * Polynomial.X *
      (∏ u ∈ Finset.univ.erase t, (Polynomial.C (a u) + Polynomial.X))
  let P_R : Polynomial ℝ :=
    -((Polynomial.X + Polynomial.C s) *
      (∏ i : Fin (2 * k + 1), (Polynomial.X - Polynomial.C (r i))))
  have hPL_eq_PR : P_L = P_R := by
    let D : Polynomial ℝ := P_L - P_R
    have hD_eval0 : D.eval 0 = 0 := by
      simp only [D, P_L, P_R, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_neg, eval_sum_finset, Polynomial.eval_prod,
        Polynomial.eval_C, Polynomial.eval_X, sub_zero, add_zero, zero_add, mul_zero, zero_mul,
        Finset.sum_const_zero, zero_sub]
      have hprod_neg : (∏ i : Fin (2 * k + 1), (-r i)) = -(∏ i : Fin (2 * k + 1), r i) := by
        rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
        have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
        rw [hodd.neg_one_pow, neg_one_mul]
      rw [hprod_neg, mul_neg, neg_neg]
      have hden_ne : (∏ t : Fin (2 * k + 1), a t) ≠ 0 :=
        ne_of_gt (Finset.prod_pos fun t _ => ha_pos t)
      dsimp only [v0]
      field_simp [hden_ne]
      ring
    have hD_eval_at : ∀ t : Fin (2 * k + 1), D.eval (-a t) = 0 := by
      intro t
      simp only [D, P_L, P_R, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_neg, eval_sum_finset, Polynomial.eval_prod,
        Polynomial.eval_C, Polynomial.eval_X]
      have hterm1 : (∏ u : Fin (2 * k + 1), (a u + -a t)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t) (by ring)
      have hsum : (∑ u : Fin (2 * k + 1), (-A u / a u) * (-a t) *
          (∏ q ∈ Finset.univ.erase u, (a q + -a t))) =
          (-A t / a t) * (-a t) * (∏ q ∈ Finset.univ.erase t, (a q + -a t)) := by
        rw [Finset.sum_eq_single t]
        · intro u _ hut
          have h0 : (∏ q ∈ Finset.univ.erase u, (a q + -a t)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hut.symm, Finset.mem_univ t⟩) (by ring)
          rw [h0, mul_zero]
        · intro ht; exact absurd (Finset.mem_univ t) ht
      rw [hterm1, mul_zero, zero_add, hsum]
      have hprod_r : (∏ i : Fin (2 * k + 1), (-a t - r i)) =
          -(∏ i : Fin (2 * k + 1), (a t + r i)) := by
        have h1 : ∀ i : Fin (2 * k + 1), -a t - r i = -(a t + r i) := fun i => by ring
        simp_rw [h1, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
        have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
        rw [hodd.neg_one_pow, neg_one_mul]
      rw [hprod_r, mul_neg, neg_neg]
      have hden_ne : (∏ q ∈ Finset.univ.erase t, (a q - a t)) ≠ 0 := by
        rcases Nat.even_or_odd t.1 with hev | hodd
        · exact ne_of_gt ((hdenom_sign t).1 hev)
        · exact ne_of_lt ((hdenom_sign t).2 hodd)
      have hat_ne : a t ≠ 0 := ne_of_gt (ha_pos t)
      have hprod_eq : (∏ q ∈ Finset.univ.erase t, (a q + -a t)) =
          (∏ q ∈ Finset.univ.erase t, (a q - a t)) := by
        apply Finset.prod_congr rfl; intro q _; ring
      rw [hprod_eq]
      dsimp only [A]
      field_simp [hat_ne, hden_ne]
      ring
    have hD_deg : D.natDegree ≤ 2 * k + 1 := by
      have hR_monic : (∏ i : Fin (2 * k + 1), (Polynomial.X - Polynomial.C (r i))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (r i)
      have hR_deg : (∏ i : Fin (2 * k + 1), (Polynomial.X - Polynomial.C (r i))).natDegree =
          2 * k + 1 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (r i))]
        simp
      have hPR_monic :
          ((Polynomial.X + Polynomial.C s) *
            ∏ i : Fin (2 * k + 1), (Polynomial.X - Polynomial.C (r i))).Monic :=
        (Polynomial.monic_X_add_C s).mul hR_monic
      have hPR_deg :
          ((Polynomial.X + Polynomial.C s) *
            ∏ i : Fin (2 * k + 1), (Polynomial.X - Polynomial.C (r i))).natDegree =
          2 * k + 2 := by
        rw [Polynomial.natDegree_mul (Polynomial.monic_X_add_C s).ne_zero hR_monic.ne_zero,
          Polynomial.natDegree_X_add_C s, hR_deg]
        omega
      have hQ_monic : (∏ t : Fin (2 * k + 1), (Polynomial.C (a t) + Polynomial.X)).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun t _ => by
          simpa [add_comm] using Polynomial.monic_X_add_C (a t)
      have hQ_deg :
          (∏ t : Fin (2 * k + 1), (Polynomial.C (a t) + Polynomial.X)).natDegree = 2 * k + 1 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun t _ => by
          simpa [add_comm] using Polynomial.monic_X_add_C (a t))]
        simp
      have hD_split : D =
          Polynomial.C v0 * (∏ t : Fin (2 * k + 1), (Polynomial.C (a t) + Polynomial.X)) +
          (∑ t : Fin (2 * k + 1), Polynomial.C (-A t / a t) * Polynomial.X *
            (∏ u ∈ Finset.univ.erase t, (Polynomial.C (a u) + Polynomial.X))) +
          (((Polynomial.X + Polynomial.C s) *
              ∏ i : Fin (2 * k + 1), (Polynomial.X - Polynomial.C (r i))) -
            Polynomial.X * (∏ t : Fin (2 * k + 1), (Polynomial.C (a t) + Polynomial.X))) := by
        dsimp only [D, P_L, P_R]; ring
      rw [hD_split]
      have hd1 : (Polynomial.C v0 *
            ∏ t : Fin (2 * k + 1), (Polynomial.C (a t) + Polynomial.X)).natDegree ≤
          2 * k + 1 := by
        calc _ ≤ (Polynomial.C v0).natDegree +
                (∏ t : Fin (2 * k + 1), (Polynomial.C (a t) + Polynomial.X)).natDegree :=
                Polynomial.natDegree_mul_le
          _ = 2 * k + 1 := by simp [hQ_deg]
      have hd2 : (∑ t : Fin (2 * k + 1), Polynomial.C (-A t / a t) * Polynomial.X *
            (∏ u ∈ Finset.univ.erase t, (Polynomial.C (a u) + Polynomial.X))).natDegree ≤
          2 * k + 1 := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun t _ => ?_⟩
        have hQt_deg :
            (∏ u ∈ Finset.univ.erase t, (Polynomial.C (a u) + Polynomial.X)).natDegree = 2 * k := by
          rw [Polynomial.natDegree_prod_of_monic _ _ (fun u _ => by
            simpa [add_comm] using Polynomial.monic_X_add_C (a u))]
          simp [Finset.card_erase_of_mem (Finset.mem_univ t)]
        calc _ ≤ (Polynomial.C (-A t / a t) * Polynomial.X).natDegree +
                (∏ u ∈ Finset.univ.erase t, (Polynomial.C (a u) + Polynomial.X)).natDegree :=
                Polynomial.natDegree_mul_le
          _ ≤ ((Polynomial.C (-A t / a t)).natDegree + Polynomial.X.natDegree) + 2 * k := by
                rw [hQt_deg]; exact Nat.add_le_add_right Polynomial.natDegree_mul_le _
          _ ≤ 2 * k + 1 := by simp; omega
      have hd3 : (((Polynomial.X + Polynomial.C s) *
              ∏ i : Fin (2 * k + 1), (Polynomial.X - Polynomial.C (r i))) -
            Polynomial.X * (∏ t : Fin (2 * k + 1), (Polynomial.C (a t) + Polynomial.X))).natDegree ≤
          2 * k + 1 := by
        let p1 := (Polynomial.X + Polynomial.C s) *
          ∏ i : Fin (2 * k + 1), (Polynomial.X - Polynomial.C (r i))
        let p2 := Polynomial.X * (∏ t : Fin (2 * k + 1), (Polynomial.C (a t) + Polynomial.X))
        change (p1 - p2).natDegree ≤ 2 * k + 1
        have hp2_monic : p2.Monic := Polynomial.monic_X.mul hQ_monic
        have hp2_deg : p2.natDegree = 2 * k + 2 := by
          dsimp only [p2]
          rw [Polynomial.natDegree_X_mul hQ_monic.ne_zero, hQ_deg]
        by_cases hsub : p1 - p2 = 0
        · simp [hsub]
        · have hlt : (p1 - p2).natDegree < 2 * k + 2 := by
            have hle : (p1 - p2).natDegree ≤ 2 * k + 2 := by
              calc (p1 - p2).natDegree ≤ max p1.natDegree p2.natDegree :=
                    Polynomial.natDegree_sub_le _ _
                _ = 2 * k + 2 := by rw [hPR_deg, hp2_deg, max_self]
            refine lt_of_le_of_ne hle ?_
            intro heq
            have hlc : (p1 - p2).coeff (2 * k + 2) = 0 := by
              rw [Polynomial.coeff_sub, ← hPR_deg, Polynomial.coeff_natDegree,
                hPR_monic.leadingCoeff, hPR_deg, ← hp2_deg, Polynomial.coeff_natDegree,
                hp2_monic.leadingCoeff, sub_self]
            have hne0 : (p1 - p2).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hsub
            rw [Polynomial.leadingCoeff, heq] at hne0
            exact hne0 hlc
          omega
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le hd1 hd2)) hd3)
    have hD_zero : D = 0 := by
      by_contra hD_ne
      let S : Finset ℝ := insert 0 (Finset.univ.image (fun t : Fin (2 * k + 1) => -a t))
      have h0_not_mem : (0 : ℝ) ∉ Finset.univ.image (fun t : Fin (2 * k + 1) => -a t) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro t ht
        linarith [ha_pos t]
      have hS_card : S.card = 2 * k + 2 := by
        rw [Finset.card_insert_of_notMem h0_not_mem, Finset.card_image_of_injective]
        · simp
        · intro t1 t2 h
          exact ha_mono.injective (by linarith)
      have hS_sub : S.val ⊆ D.roots := by
        intro z hz
        rw [Polynomial.mem_roots hD_ne, Polynomial.IsRoot.def]
        have hz' : z ∈ S := hz
        simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hz'
        rcases hz' with rfl | ⟨t, rfl⟩
        · exact hD_eval0
        · exact hD_eval_at t
      have hcard_le : S.card ≤ D.roots.card := by
        have hnd : S.val.Nodup := S.nodup
        exact Multiset.card_le_card (Multiset.le_iff_subset hnd |>.mpr hS_sub)
      have hroots_le : D.roots.card ≤ D.natDegree := Polynomial.card_roots' D
      omega
    exact sub_eq_zero.mp hD_zero
  have hf_eq : ∀ x : ℝ, 0 < x →
      f x = -((x + s) * ∏ i : Fin (2 * k + 1), (x - r i)) /
        (∏ t : Fin (2 * k + 1), (a t + x)) := by
    intro x hx
    have hQ_pos : 0 < ∏ t : Fin (2 * k + 1), (a t + x) :=
      Finset.prod_pos fun t _ => add_pos (ha_pos t) hx
    have hQ_ne : (∏ t : Fin (2 * k + 1), (a t + x)) ≠ 0 := ne_of_gt hQ_pos
    have hsum_split : (∑ t : Fin (2 * k + 1), (-A t / a t) * x / (a t + x)) =
        (∑ j : Fin k, v j * x / (K j + x)) - (∑ j : Fin (k + 1), w j * x / (M j + x)) := by
      let e : Fin (k + 1) ⊕ Fin k ≃ Fin (2 * k + 1) :=
        { toFun := Sum.elim (fun j => ⟨2 * j.1, by omega⟩) (fun j => ⟨2 * j.1 + 1, by omega⟩)
          invFun := fun t => if h : t.1 % 2 = 0 then Sum.inl ⟨t.1 / 2, by omega⟩
                             else Sum.inr ⟨t.1 / 2, by omega⟩
          left_inv := fun q => by
            cases q with
            | inl j =>
              have hmod : (2 * j.1) % 2 = 0 := by omega
              simp [hmod]
            | inr j =>
              have hmod : (2 * j.1 + 1) % 2 ≠ 0 := by omega
              have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
              simp [hmod, hdiv]
          right_inv := fun t => by
            by_cases h : t.1 % 2 = 0
            · simp only [h, ↓reduceDIte, Sum.elim_inl]
              ext; dsimp; omega
            · simp only [h, ↓reduceDIte, Sum.elim_inr]
              ext; dsimp; omega }
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      have hL : (∑ j : Fin (k + 1),
            (-A ⟨2 * j.1, by omega⟩ / a ⟨2 * j.1, by omega⟩) * x /
              (a ⟨2 * j.1, by omega⟩ + x)) =
          -(∑ j : Fin (k + 1), w j * x / (M j + x)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [w, M]; ring
      have hR : (∑ j : Fin k,
            (-A ⟨2 * j.1 + 1, by omega⟩ / a ⟨2 * j.1 + 1, by omega⟩) * x /
              (a ⟨2 * j.1 + 1, by omega⟩ + x)) =
          ∑ j : Fin k, v j * x / (K j + x) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [v, K]; ring
      change (∑ j : Fin (k + 1),
          (-A ⟨2 * j.1, by omega⟩ / a ⟨2 * j.1, by omega⟩) * x /
            (a ⟨2 * j.1, by omega⟩ + x)) +
        (∑ j : Fin k,
          (-A ⟨2 * j.1 + 1, by omega⟩ / a ⟨2 * j.1 + 1, by omega⟩) * x /
            (a ⟨2 * j.1 + 1, by omega⟩ + x)) = _
      rw [hL, hR]; ring
    have hf_rewrite : f x = v0 - x + ∑ t : Fin (2 * k + 1), (-A t / a t) * x / (a t + x) := by
      dsimp only [f, d]
      rw [one_mul, hsum_split]
      ring
    rw [hf_rewrite, eq_div_iff hQ_ne]
    have hev := congrArg (Polynomial.eval x) hPL_eq_PR
    simp only [P_L, P_R, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_neg, eval_sum_finset, Polynomial.eval_prod,
      Polynomial.eval_C, Polynomial.eval_X] at hev
    rw [← hev, add_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    have hatx : a t + x ≠ 0 := by linarith [ha_pos t]
    have hsplit_prod : (∏ u : Fin (2 * k + 1), (a u + x)) =
        (a t + x) * (∏ q ∈ Finset.univ.erase t, (a q + x)) :=
      (Finset.mul_prod_erase Finset.univ (fun u => a u + x) (Finset.mem_univ t)).symm
    rw [hsplit_prod]
    field_simp [hatx]
  refine ⟨hf_eq, ?_, ?_⟩
  · intro x hx
    change f x = 0 ↔ ∃ i : Fin (2 * k + 1), x = r i
    rw [hf_eq x hx]
    have hQ_ne : (∏ t : Fin (2 * k + 1), (a t + x)) ≠ 0 :=
      ne_of_gt (Finset.prod_pos (s := Finset.univ) fun t _ => add_pos (ha_pos t) hx)
    have hxs_ne : x + s ≠ 0 := ne_of_gt (add_pos hx hs_pos)
    rw [div_eq_zero_iff, neg_eq_zero, mul_eq_zero, Finset.prod_eq_zero_iff]
    constructor
    · rintro ((hxs0 | ⟨i, _, hi⟩) | hQ0)
      · exact absurd hxs0 hxs_ne
      · exact ⟨i, sub_eq_zero.mp hi⟩
      · exact absurd hQ0 hQ_ne
    · rintro ⟨i, rfl⟩
      exact Or.inl (Or.inr ⟨i, Finset.mem_univ i, sub_self _⟩)
  · intro i
    let g : ℝ → ℝ := fun x =>
      -((x + s) * ∏ j : Fin (2 * k + 1), (x - r j)) / (∏ t : Fin (2 * k + 1), (a t + x))
    have hfg_nhds : f =ᶠ[nhds (r i)] g := by
      filter_upwards [lt_mem_nhds (hr_pos i)] with x hx
      exact hf_eq x hx
    rw [hfg_nhds.deriv_eq]
    let h : ℝ → ℝ := fun x =>
      -((x + s) * ∏ j ∈ Finset.univ.erase i, (x - r j)) / (∏ t : Fin (2 * k + 1), (a t + x))
    have hg_eq : g = fun x => (x - r i) * h x := by
      ext x
      dsimp only [g, h]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => x - r j) (Finset.mem_univ i)]
      ring
    have hQ_pos : 0 < ∏ t : Fin (2 * k + 1), (a t + r i) :=
      Finset.prod_pos (s := Finset.univ) fun t _ => add_pos (ha_pos t) (hr_pos i)
    have hh_cont : ContinuousAt h (r i) := by
      dsimp only [h]
      have hnum : ContinuousAt
          (fun x : ℝ => -((x + s) * ∏ j ∈ Finset.univ.erase i, (x - r j))) (r i) := by
        fun_prop
      have hden : ContinuousAt (fun x : ℝ => ∏ t : Fin (2 * k + 1), (a t + x)) (r i) := by
        fun_prop
      exact hnum.div hden (ne_of_gt hQ_pos)
    have hderiv_g : HasDerivAt g (h (r i)) (r i) := by
      rw [hg_eq]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hsim : (fun t : ℝ => t⁻¹ • (((r i + t - r i) * h (r i + t)) - (r i - r i) * h (r i))) =ᶠ[nhdsWithin 0 {(0 : ℝ)}ᶜ]
          fun t : ℝ => h (r i + t) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : t ≠ 0 := ht
        simp only [smul_eq_mul, add_sub_cancel_left, sub_self, zero_mul, sub_zero]
        field_simp [ht']
      rw [Filter.tendsto_congr' hsim]
      have hh0 : ContinuousAt h (r i + 0) := by simpa using hh_cont
      have hcomp : ContinuousAt (fun t : ℝ => h (r i + t)) 0 :=
        hh0.comp (by fun_prop : ContinuousAt (fun t : ℝ => r i + t) 0)
      simpa using hcomp.tendsto.mono_left nhdsWithin_le_nhds
    rw [hderiv_g.deriv]
    let Rlt : Finset (Fin (2 * k + 1)) := Finset.univ.filter (fun j => j < i)
    let Rgt : Finset (Fin (2 * k + 1)) := Finset.univ.filter (fun j => i < j)
    have hdisj : Disjoint Rlt Rgt := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Rlt, Rgt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact lt_asymm h1 h2
    have hunion : Finset.univ.erase i = Rlt ∪ Rgt := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Rlt, Rgt, Finset.mem_filter, true_and]
      exact ne_iff_lt_or_gt
    have hRlt_pos : 0 < ∏ j ∈ Rlt, (r i - r j) :=
      Finset.prod_pos fun j hj => by
        simp only [Rlt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact sub_pos.mpr (hr_mono hj)
    have hRgt_eq : ∏ j ∈ Rgt, (r i - r j) =
        (-1 : ℝ) ^ Rgt.card * ∏ j ∈ Rgt, (r j - r i) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro j _; ring
    have hRgt_abs_pos : 0 < ∏ j ∈ Rgt, (r j - r i) :=
      Finset.prod_pos fun j hj => by
        simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact sub_pos.mpr (hr_mono hj)
    have hRgt_card : Rgt.card = 2 * k - i.1 := by
      have hbij : Rgt.card = (Finset.range (2 * k - i.1)).card := by
        apply Finset.card_bij (fun j _ => j.1 - i.1 - 1)
        · intro j hj
          simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [Finset.mem_range]; omega
        · intro j1 hj1 j2 hj2 h
          simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          exact Fin.ext (by omega)
        · intro m hm
          rw [Finset.mem_range] at hm
          have hi2 := i.2
          refine ⟨⟨i.1 + m + 1, by omega⟩, ?_, by dsimp only; omega⟩
          simp only [Rgt, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Fin.mk_lt_mk.mpr (by omega)
      rw [hbij, Finset.card_range]
    have hris_pos : 0 < r i + s := add_pos (hr_pos i) hs_pos
    dsimp only [h]
    rw [hunion, Finset.prod_union hdisj, hRgt_eq, hRgt_card]
    constructor
    · intro hev
      have hi2 := i.2
      have hev' : Even (2 * k - i.1) := by
        rcases hev with ⟨m, hm⟩
        refine ⟨k - m, by omega⟩
      rw [hev'.neg_one_pow, one_mul]
      exact div_neg_of_neg_of_pos
        (neg_neg_of_pos (mul_pos hris_pos (mul_pos hRlt_pos hRgt_abs_pos))) hQ_pos
    · intro hodd
      have hi2 := i.2
      have hodd' : Odd (2 * k - i.1) := by
        rcases hodd with ⟨m, hm⟩
        refine ⟨k - m - 1, by omega⟩
      rw [hodd'.neg_one_pow]
      have hpos_num :
          0 < -((r i + s) * ((∏ j ∈ Rlt, (r i - r j)) * (-1 * ∏ j ∈ Rgt, (r j - r i)))) := by
        have := mul_pos hris_pos (mul_pos hRlt_pos hRgt_abs_pos)
        nlinarith
      exact div_pos hpos_num hQ_pos

/-- Unified exact realization of `μ_MM(m) = 2 * ⌊m/2⌋ + 1` for EVERY `m : ℕ` (both even and odd,
    including `m = 0` and `m = 1`), using `m` strictly active (`c_t ≠ 0`) Michaelis-Menten channels
    with alternating exponential stability (`⌊m/2⌋ + 1` stable, `⌊m/2⌋` unstable). Paired with
    `mm_1species_sharp_upper_bound`, this formally establishes `μ_MM(m) = 2 * ⌊m/2⌋ + 1` for all
    `m : ℕ`. -/
theorem mm_1species_exact_all_m (m : ℕ) :
    ∃ (v0 d : ℝ) (c K : Fin m → ℝ) (r : Fin (2 * (m / 2) + 1) → ℝ),
      0 < v0 ∧ 0 < d ∧ (∀ t, 0 < K t) ∧ (∀ t, c t ≠ 0) ∧
      (∀ i, 0 < r i) ∧ StrictMono r ∧
      (∀ x : ℝ, 0 < x → (mmRHS v0 d c K x = 0 ↔ ∃ i, x = r i)) ∧
      (∀ i : Fin (2 * (m / 2) + 1),
        (Even i.1 → deriv (mmRHS v0 d c K) (r i) < 0) ∧
        (Odd i.1 → 0 < deriv (mmRHS v0 d c K) (r i))) := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · -- Even `m = 2 * k`:
    have hkdiv : (2 * k) / 2 = k := by omega
    rw [hkdiv]
    cases k with
    | zero =>
      refine ⟨1, 1, Fin.elim0, Fin.elim0, fun _ => 1, by norm_num, by norm_num,
        fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun _ => by norm_num,
        fun i j h => by exfalso; have := i.2; have := j.2; have : i.1 < j.1 := h; omega, ?_, ?_⟩
      · intro x _
        simp only [mmRHS, Finset.univ_eq_empty, Finset.sum_empty, add_zero, one_mul]
        constructor
        · intro hx; exact ⟨⟨0, by omega⟩, by linarith⟩
        · rintro ⟨_, rfl⟩; norm_num
      · intro i
        have hf_eq : mmRHS (m := 0) 1 1 Fin.elim0 Fin.elim0 = fun x => 1 - x := by
          ext x
          simp only [mmRHS, Finset.univ_eq_empty, Finset.sum_empty, add_zero, one_mul]
        rw [hf_eq]
        constructor
        · intro _
          have hd : HasDerivAt (fun x : ℝ => 1 - x) (-1) 1 := by
            simpa using (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (1 : ℝ))
          rw [hd.deriv]; norm_num
        · rintro ⟨n, hn⟩
          have := i.2
          omega
    | succ k' =>
      let k : ℕ := k' + 1
      have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le k')
      let a : Fin (2 * k) → ℝ := fun t => (t.1 : ℝ) + 1
      let r : Fin (2 * k + 1) → ℝ := fun i => (i.1 : ℝ) + 1
      have ha_pos : ∀ t : Fin (2 * k), 0 < a t := fun t => by dsimp [a]; positivity
      have ha_mono : StrictMono a := fun t1 t2 h => by
        dsimp [a]; exact add_lt_add_right (Nat.cast_lt.mpr h) 1
      have hr_pos : ∀ i : Fin (2 * k + 1), 0 < r i := fun i => by dsimp [r]; positivity
      have hr_mono : StrictMono r := fun i1 i2 h => by
        dsimp [r]; exact add_lt_add_right (Nat.cast_lt.mpr h) 1
      rcases mm_1species_general_2k_plus_1 k hk a ha_pos ha_mono r hr_pos hr_mono with
        ⟨v0, d, v, w, hv0, hd, hv, hw, _, hroots, hderiv⟩
      let c : Fin (2 * k) → ℝ := fun t =>
        if h : t.1 % 2 = 0 then -w ⟨t.1 / 2, by omega⟩ else v ⟨t.1 / 2, by omega⟩
      have hc_ne : ∀ t : Fin (2 * k), c t ≠ 0 := by
        intro t
        dsimp only [c]
        split_ifs with h
        · exact ne_of_lt (neg_lt_zero.mpr (hw _))
        · exact ne_of_gt (hv _)
      have hfun_eq : mmRHS v0 d c a =
          fun x => v0 - d * x + (∑ j : Fin k, v j * x / (a ⟨2 * j.1 + 1, by omega⟩ + x)) -
            (∑ j : Fin k, w j * x / (a ⟨2 * j.1, by omega⟩ + x)) := by
        ext x
        dsimp only [mmRHS]
        let e : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
          { toFun := Sum.elim (fun j => ⟨2 * j.1, by omega⟩) (fun j => ⟨2 * j.1 + 1, by omega⟩)
            invFun := fun t => if h : t.1 % 2 = 0 then Sum.inl ⟨t.1 / 2, by omega⟩
                               else Sum.inr ⟨t.1 / 2, by omega⟩
            left_inv := fun q => by
              cases q with
              | inl j =>
                have hmod : (2 * j.1) % 2 = 0 := by omega
                simp [hmod]
              | inr j =>
                have hmod : (2 * j.1 + 1) % 2 ≠ 0 := by omega
                have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
                simp [hmod, hdiv]
            right_inv := fun t => by
              by_cases h : t.1 % 2 = 0
              · simp only [h, ↓reduceDIte, Sum.elim_inl]
                ext; dsimp; omega
              · simp only [h, ↓reduceDIte, Sum.elim_inr]
                ext; dsimp; omega }
        have hsum : (∑ t : Fin (2 * k), c t * x / (a t + x)) =
            (∑ j : Fin k, v j * x / (a ⟨2 * j.1 + 1, by omega⟩ + x)) -
              (∑ j : Fin k, w j * x / (a ⟨2 * j.1, by omega⟩ + x)) := by
          rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
          have hL : (∑ j : Fin k,
                c ⟨2 * j.1, by omega⟩ * x / (a ⟨2 * j.1, by omega⟩ + x)) =
              -(∑ j : Fin k, w j * x / (a ⟨2 * j.1, by omega⟩ + x)) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro j _
            have hmod : (2 * j.1) % 2 = 0 := by omega
            have hdiv : (2 * j.1) / 2 = j.1 := by omega
            dsimp only [c]
            simp only [hmod, ↓reduceDIte]
            have hidx : (⟨(2 * j.1) / 2, by omega⟩ : Fin k) = j := Fin.ext hdiv
            rw [hidx]; ring
          have hR : (∑ j : Fin k,
                c ⟨2 * j.1 + 1, by omega⟩ * x / (a ⟨2 * j.1 + 1, by omega⟩ + x)) =
              ∑ j : Fin k, v j * x / (a ⟨2 * j.1 + 1, by omega⟩ + x) := by
            apply Finset.sum_congr rfl
            intro j _
            have hmod : (2 * j.1 + 1) % 2 ≠ 0 := by omega
            have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
            dsimp only [c]
            simp only [hmod, ↓reduceDIte]
            have hidx : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin k) = j := Fin.ext hdiv
            rw [hidx]
          change (∑ j : Fin k, c ⟨2 * j.1, by omega⟩ * x / (a ⟨2 * j.1, by omega⟩ + x)) +
            (∑ j : Fin k, c ⟨2 * j.1 + 1, by omega⟩ * x / (a ⟨2 * j.1 + 1, by omega⟩ + x)) = _
          rw [hL, hR]; ring
        rw [hsum]; ring
      refine ⟨v0, d, c, a, r, hv0, hd, ha_pos, hc_ne, hr_pos, hr_mono, ?_, ?_⟩
      · intro x hx
        rw [hfun_eq]
        exact hroots x hx
      · intro i
        rw [hfun_eq]
        exact hderiv i
  · -- Odd `m = 2 * k + 1`:
    have hkdiv : (2 * k + 1) / 2 = k := by omega
    rw [hkdiv]
    let a : Fin (2 * k + 1) → ℝ := fun t => (t.1 : ℝ) + 1
    let r : Fin (2 * k + 1) → ℝ := fun i => (i.1 : ℝ) + 1
    let s : ℝ := (2 * k + 2 : ℝ)
    have ha_pos : ∀ t : Fin (2 * k + 1), 0 < a t := fun t => by dsimp [a]; positivity
    have ha_mono : StrictMono a := fun t1 t2 h => by
      dsimp [a]; exact add_lt_add_right (Nat.cast_lt.mpr h) 1
    have hr_pos : ∀ i : Fin (2 * k + 1), 0 < r i := fun i => by dsimp [r]; positivity
    have hr_mono : StrictMono r := fun i1 i2 h => by
      dsimp [r]; exact add_lt_add_right (Nat.cast_lt.mpr h) 1
    have hs : ∀ t : Fin (2 * k + 1), a t < s := fun t => by
      dsimp only [a, s]
      have ht : t.1 < 2 * k + 1 := t.2
      have hcast : (t.1 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr ht
      push_cast at hcast
      linarith
    rcases mm_1species_general_2k_plus_1_odd k a ha_pos ha_mono r hr_pos hr_mono s hs with
      ⟨v0, d, v, w, hv0, hd, hv, hw, _, hroots, hderiv⟩
    let c : Fin (2 * k + 1) → ℝ := fun t =>
      if h : t.1 % 2 = 0 then -w ⟨t.1 / 2, by omega⟩ else v ⟨t.1 / 2, by omega⟩
    have hc_ne : ∀ t : Fin (2 * k + 1), c t ≠ 0 := by
      intro t
      dsimp only [c]
      split_ifs with h
      · exact ne_of_lt (neg_lt_zero.mpr (hw _))
      · exact ne_of_gt (hv _)
    have hfun_eq : mmRHS v0 d c a =
        fun x => v0 - d * x + (∑ j : Fin k, v j * x / (a ⟨2 * j.1 + 1, by omega⟩ + x)) -
          (∑ j : Fin (k + 1), w j * x / (a ⟨2 * j.1, by omega⟩ + x)) := by
      ext x
      dsimp only [mmRHS]
      let e : Fin (k + 1) ⊕ Fin k ≃ Fin (2 * k + 1) :=
        { toFun := Sum.elim (fun j => ⟨2 * j.1, by omega⟩) (fun j => ⟨2 * j.1 + 1, by omega⟩)
          invFun := fun t => if h : t.1 % 2 = 0 then Sum.inl ⟨t.1 / 2, by omega⟩
                             else Sum.inr ⟨t.1 / 2, by omega⟩
          left_inv := fun q => by
            cases q with
            | inl j =>
              have hmod : (2 * j.1) % 2 = 0 := by omega
              simp [hmod]
            | inr j =>
              have hmod : (2 * j.1 + 1) % 2 ≠ 0 := by omega
              have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
              simp [hmod, hdiv]
          right_inv := fun t => by
            by_cases h : t.1 % 2 = 0
            · simp only [h, ↓reduceDIte, Sum.elim_inl]
              ext; dsimp; omega
            · simp only [h, ↓reduceDIte, Sum.elim_inr]
              ext; dsimp; omega }
      have hsum : (∑ t : Fin (2 * k + 1), c t * x / (a t + x)) =
          (∑ j : Fin k, v j * x / (a ⟨2 * j.1 + 1, by omega⟩ + x)) -
            (∑ j : Fin (k + 1), w j * x / (a ⟨2 * j.1, by omega⟩ + x)) := by
        rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
        have hL : (∑ j : Fin (k + 1),
              c ⟨2 * j.1, by omega⟩ * x / (a ⟨2 * j.1, by omega⟩ + x)) =
            -(∑ j : Fin (k + 1), w j * x / (a ⟨2 * j.1, by omega⟩ + x)) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro j _
          have hmod : (2 * j.1) % 2 = 0 := by omega
          have hdiv : (2 * j.1) / 2 = j.1 := by omega
          dsimp only [c]
          simp only [hmod, ↓reduceDIte]
          have hidx : (⟨(2 * j.1) / 2, by omega⟩ : Fin (k + 1)) = j := Fin.ext hdiv
          rw [hidx]; ring
        have hR : (∑ j : Fin k,
              c ⟨2 * j.1 + 1, by omega⟩ * x / (a ⟨2 * j.1 + 1, by omega⟩ + x)) =
            ∑ j : Fin k, v j * x / (a ⟨2 * j.1 + 1, by omega⟩ + x) := by
          apply Finset.sum_congr rfl
          intro j _
          have hmod : (2 * j.1 + 1) % 2 ≠ 0 := by omega
          have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
          dsimp only [c]
          simp only [hmod, ↓reduceDIte]
          have hidx : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin k) = j := Fin.ext hdiv
          rw [hidx]
        change (∑ j : Fin (k + 1), c ⟨2 * j.1, by omega⟩ * x / (a ⟨2 * j.1, by omega⟩ + x)) +
          (∑ j : Fin k, c ⟨2 * j.1 + 1, by omega⟩ * x / (a ⟨2 * j.1 + 1, by omega⟩ + x)) = _
        rw [hL, hR]; ring
      rw [hsum]; ring
    refine ⟨v0, d, c, a, r, hv0, hd, ha_pos, hc_ne, hr_pos, hr_mono, ?_, ?_⟩
    · intro x hx
      rw [hfun_eq]
      exact hroots x hx
    · intro i
      rw [hfun_eq]
      exact hderiv i

/-! ### 3. Minimal integer 4-channel tristable witness (`{1, 2, 3, 4, 5}`) + 4 exact folds -/

/-- Exact integer 4-channel Michaelis-Menten ODE (`v0` parameterized; default `v0 = 5`). -/
noncomputable def mm4RHS (v0 x : ℝ) : ℝ :=
  v0 - x - 120 * x / (1 + x) + 630 * x / (2 + x) - 1120 * x / (3 + x) + 630 * x / (4 + x)

lemma mm4RHS_five_factor {x : ℝ} (hx : 0 < x) :
    mm4RHS 5 x = -((x - 1) * (x - 2) * (x - 3) * (x - 4) * (x - 5)) /
      ((1 + x) * (2 + x) * (3 + x) * (4 + x)) := by
  have h1 : 1 + x ≠ 0 := by linarith
  have h2 : 2 + x ≠ 0 := by linarith
  have h3 : 3 + x ≠ 0 := by linarith
  have h4 : 4 + x ≠ 0 := by linarith
  unfold mm4RHS
  field_simp [h1, h2, h3, h4]
  ring

lemma hasDerivAt_mm4RHS (v0 : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (mm4RHS v0)
      (-1 - 120 / (1 + x) ^ 2 + 1260 / (2 + x) ^ 2 - 3360 / (3 + x) ^ 2 + 2520 / (4 + x) ^ 2) x := by
  have h1 : 1 + x ≠ 0 := by linarith
  have h2 : 2 + x ≠ 0 := by linarith
  have h3 : 3 + x ≠ 0 := by linarith
  have h4 : 4 + x ≠ 0 := by linarith
  have d_term : ∀ (c K : ℝ), K + x ≠ 0 →
      HasDerivAt (fun y : ℝ => c * y / (K + y)) (c * K / (K + x) ^ 2) x := by
    intro c K hK
    have hnum : HasDerivAt (fun y : ℝ => c * y) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have hden : HasDerivAt (fun y : ℝ => K + y) 1 x :=
      (hasDerivAt_id x).const_add K
    convert hnum.div hden hK using 1
    field_simp [hK]; ring
  have hd0 : HasDerivAt (fun y : ℝ => v0 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub v0
  have hd := (((hd0.sub (d_term 120 1 h1)).add (d_term 630 2 h2)).sub
    (d_term 1120 3 h3)).add (d_term 630 4 h4)
  convert hd using 1
  · ext y; unfold mm4RHS; simp
  · ring

lemma hasDerivAt_mm4RHS_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun y : ℝ => -1 - 120 / (1 + y) ^ 2 + 1260 / (2 + y) ^ 2 - 3360 / (3 + y) ^ 2 + 2520 / (4 + y) ^ 2)
      (240 / (1 + x) ^ 3 - 2520 / (2 + x) ^ 3 + 6720 / (3 + x) ^ 3 - 5040 / (4 + x) ^ 3) x := by
  have h1 : 1 + x ≠ 0 := by linarith
  have h2 : 2 + x ≠ 0 := by linarith
  have h3 : 3 + x ≠ 0 := by linarith
  have h4 : 4 + x ≠ 0 := by linarith
  have d_inv2 : ∀ (c K : ℝ), K + x ≠ 0 →
      HasDerivAt (fun y : ℝ => c / (K + y) ^ 2) (-2 * c / (K + x) ^ 3) x := by
    intro c K hK
    have hlin : HasDerivAt (fun y : ℝ => K + y) 1 x := by
      simpa using (hasDerivAt_id x).const_add K
    have hsq : HasDerivAt (fun y : ℝ => (K + y) ^ 2) (2 * (K + x)) x :=
      ((hasDerivAt_pow 2 (K + x)).comp x hlin).congr_deriv (by ring)
    have hq := (hasDerivAt_const x c).div hsq (pow_ne_zero 2 hK)
    exact hq.congr_deriv (by field_simp [hK]; ring)
  have hd := ((((hasDerivAt_const x (-1 : ℝ)).sub (d_inv2 120 1 h1)).add
    (d_inv2 1260 2 h2)).sub (d_inv2 3360 3 h3)).add (d_inv2 2520 4 h4)
  exact hd.congr_deriv (by field_simp [h1, h2, h3, h4]; ring)

lemma hasDerivAt_mm4RHS_param (x v0 : ℝ) :
    HasDerivAt (fun s : ℝ => mm4RHS s x) 1 v0 := by
  have h := (hasDerivAt_id v0).add_const
    (-x - 120 * x / (1 + x) + 630 * x / (2 + x) - 1120 * x / (3 + x) + 630 * x / (4 + x))
  have hfun : (fun s : ℝ => mm4RHS s x) =
      fun s => s + (-x - 120 * x / (1 + x) + 630 * x / (2 + x) - 1120 * x / (3 + x) + 630 * x / (4 + x)) := by
    ext s; unfold mm4RHS; ring
  rw [hfun]; exact h

private def mm4g1Q (y : ℚ) : ℚ :=
  -1 - 120 / (1 + y) ^ 2 + 1260 / (2 + y) ^ 2 - 3360 / (3 + y) ^ 2 + 2520 / (4 + y) ^ 2

private def mm4g2LoQ (a b : ℚ) : ℚ :=
  240 / (1 + b) ^ 3 - 2520 / (2 + a) ^ 3 + 6720 / (3 + b) ^ 3 - 5040 / (4 + a) ^ 3

private def mm4g2HiQ (a b : ℚ) : ℚ :=
  240 / (1 + a) ^ 3 - 2520 / (2 + b) ^ 3 + 6720 / (3 + a) ^ 3 - 5040 / (4 + b) ^ 3

private def checkMM4Fold (L R a b : ℚ) (inc : Bool) : Bool :=
  decide (1 ≤ L ∧ L < a ∧ a < b ∧ b < R ∧ R ≤ 5) &&
  if inc then decide (mm4g1Q a < 0 ∧ 0 < mm4g1Q b ∧ 0 < mm4g2LoQ a b)
  else decide (0 < mm4g1Q a ∧ mm4g1Q b < 0 ∧ mm4g2HiQ a b < 0)

private lemma mm4_v_pos {x : ℝ} (h1 : 1 ≤ x) (h5 : x ≤ 5) : 0 < 5 - mm4RHS 5 x := by
  have hx_pos : 0 < x := by linarith
  rw [mm4RHS_five_factor hx_pos]
  have hden_ge : (120 : ℝ) ≤ (1 + x) * (2 + x) * (3 + x) * (4 + x) := by
    have ha : (2 : ℝ) ≤ 1 + x := by linarith
    have hb : (3 : ℝ) ≤ 2 + x := by linarith
    have hc : (4 : ℝ) ≤ 3 + x := by linarith
    have hd : (5 : ℝ) ≤ 4 + x := by linarith
    have hab : (6 : ℝ) ≤ (1 + x) * (2 + x) := by nlinarith
    have hcd : (20 : ℝ) ≤ (3 + x) * (4 + x) := by nlinarith
    nlinarith
  have hnum_le : |(x - 1) * (x - 2) * (x - 3) * (x - 4) * (x - 5)| ≤ 288 := by
    have ha : |x - 1| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hb : |x - 2| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hc : |x - 3| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hd : |x - 4| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    have he : |x - 5| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    have p12 : |x - 1| * |x - 2| ≤ 12 := by nlinarith [abs_nonneg (x - 1), abs_nonneg (x - 2)]
    have p123 : |x - 1| * |x - 2| * |x - 3| ≤ 24 := by
      nlinarith [abs_nonneg (x - 3), mul_nonneg (abs_nonneg (x - 1)) (abs_nonneg (x - 2))]
    have p45 : |x - 4| * |x - 5| ≤ 12 := by nlinarith [abs_nonneg (x - 4), abs_nonneg (x - 5)]
    nlinarith [mul_nonneg (abs_nonneg (x - 4)) (abs_nonneg (x - 5)),
      mul_nonneg (mul_nonneg (abs_nonneg (x - 1)) (abs_nonneg (x - 2))) (abs_nonneg (x - 3))]
  have hnum_bound : -((x - 1) * (x - 2) * (x - 3) * (x - 4) * (x - 5)) ≤ 288 := by
    have := (abs_le.mp hnum_le).1; linarith
  have hfrac_le : -((x - 1) * (x - 2) * (x - 3) * (x - 4) * (x - 5)) /
      ((1 + x) * (2 + x) * (3 + x) * (4 + x)) ≤ 288 / 120 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    calc -((x - 1) * (x - 2) * (x - 3) * (x - 4) * (x - 5)) * 120
        ≤ 288 * 120 := by linarith [hnum_bound]
      _ ≤ 288 * ((1 + x) * (2 + x) * (3 + x) * (4 + x)) := by linarith [hden_ge]
  linarith

private lemma mm4_fold_of_check {L R a b : ℚ} {inc : Bool}
    (hok : checkMM4Fold L R a b inc = true) :
    ∃ x v : ℝ, (L : ℝ) < x ∧ x < (R : ℝ) ∧ 0 < v ∧ mm4RHS v x = 0 ∧
      deriv (mm4RHS v) x = 0 ∧ deriv (deriv (mm4RHS v)) x ≠ 0 ∧
      deriv (fun s => mm4RHS s x) v = 1 := by
  unfold checkMM4Fold at hok
  rw [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hL1q, hLaq, habq, hbRq, hR5q⟩, hcond⟩
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1q
  have hLa : (L : ℝ) < (a : ℝ) := by exact_mod_cast hLaq
  have hab : (a : ℝ) < (b : ℝ) := by exact_mod_cast habq
  have hbR : (b : ℝ) < (R : ℝ) := by exact_mod_cast hbRq
  have hR5 : (R : ℝ) ≤ 5 := by exact_mod_cast hR5q
  let g1 : ℝ → ℝ := fun y =>
    -1 - 120 / (1 + y) ^ 2 + 1260 / (2 + y) ^ 2 - 3360 / (3 + y) ^ 2 + 2520 / (4 + y) ^ 2
  let g2 : ℝ → ℝ := fun y =>
    240 / (1 + y) ^ 3 - 2520 / (2 + y) ^ 3 + 6720 / (3 + y) ^ 3 - 5040 / (4 + y) ^ 3
  have hg1_cast : ∀ q : ℚ, g1 (q : ℝ) = ((mm4g1Q q : ℚ) : ℝ) := by
    intro q; dsimp [g1, mm4g1Q]; push_cast; rfl
  have hg2Lo_cast :
      240 / (1 + (b : ℝ)) ^ 3 - 2520 / (2 + (a : ℝ)) ^ 3 +
      6720 / (3 + (b : ℝ)) ^ 3 - 5040 / (4 + (a : ℝ)) ^ 3 = ((mm4g2LoQ a b : ℚ) : ℝ) := by
    dsimp [mm4g2LoQ]; push_cast; rfl
  have hg2Hi_cast :
      240 / (1 + (a : ℝ)) ^ 3 - 2520 / (2 + (b : ℝ)) ^ 3 +
      6720 / (3 + (a : ℝ)) ^ 3 - 5040 / (4 + (b : ℝ)) ^ 3 = ((mm4g2HiQ a b : ℚ) : ℝ) := by
    dsimp [mm4g2HiQ]; push_cast; rfl
  have hcont : ContinuousOn g1 (Set.Icc (a : ℝ) (b : ℝ)) := fun y hy =>
    (hasDerivAt_mm4RHS_deriv (by linarith [hy.1])).continuousAt.continuousWithinAt
  have hex : ∃ x ∈ Set.Icc (a : ℝ) (b : ℝ), g1 x = 0 := by
    cases inc with
    | true =>
      simp only [↓reduceIte, decide_eq_true_eq] at hcond
      have ha_neg : g1 (a : ℝ) < 0 := by rw [hg1_cast]; exact_mod_cast hcond.1
      have hb_pos : 0 < g1 (b : ℝ) := by rw [hg1_cast]; exact_mod_cast hcond.2.1
      exact intermediate_value_Icc (le_of_lt hab) hcont ⟨le_of_lt ha_neg, le_of_lt hb_pos⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcond
      have ha_pos : 0 < g1 (a : ℝ) := by rw [hg1_cast]; exact_mod_cast hcond.1
      have hb_neg : g1 (b : ℝ) < 0 := by rw [hg1_cast]; exact_mod_cast hcond.2.1
      exact intermediate_value_Icc' (le_of_lt hab) hcont ⟨le_of_lt hb_neg, le_of_lt ha_pos⟩
  rcases hex with ⟨x, ⟨hax, hxb⟩, hg1x⟩
  have hx_pos : 0 < x := by linarith
  let v : ℝ := 5 - mm4RHS 5 x
  have hv_eq : mm4RHS v x = 0 := by
    dsimp only [v, mm4RHS]; ring
  have hv_deriv_fn : deriv (mm4RHS v) =ᶠ[nhds x] g1 := by
    filter_upwards [lt_mem_nhds hx_pos] with y hy
    exact (hasDerivAt_mm4RHS v hy).deriv
  have hv_deriv : deriv (mm4RHS v) x = 0 := by
    rw [hv_deriv_fn.eq_of_nhds, hg1x]
  have hv_d2 : deriv (deriv (mm4RHS v)) x = g2 x := by
    rw [hv_deriv_fn.deriv_eq, (hasDerivAt_mm4RHS_deriv hx_pos).deriv]
  have hinv3_mono : ∀ (K u w : ℝ), 0 < K → 0 < u → u ≤ w → 1 / (K + w) ^ 3 ≤ 1 / (K + u) ^ 3 := by
    intro K u w hK hu huw
    have h1 : 0 < K + u := by linarith
    have h2 : K + u ≤ K + w := by linarith
    have h3 : (K + u) ^ 3 ≤ (K + w) ^ 3 := pow_le_pow_left₀ (le_of_lt h1) h2 3
    exact one_div_le_one_div_of_le (pow_pos h1 3) h3
  have hd2_ne : deriv (deriv (mm4RHS v)) x ≠ 0 := by
    rw [hv_d2]
    have h1a := hinv3_mono 1 (a : ℝ) x (by norm_num) (by linarith) hax
    have h1b := hinv3_mono 1 x (b : ℝ) (by norm_num) hx_pos hxb
    have h2a := hinv3_mono 2 (a : ℝ) x (by norm_num) (by linarith) hax
    have h2b := hinv3_mono 2 x (b : ℝ) (by norm_num) hx_pos hxb
    have h3a := hinv3_mono 3 (a : ℝ) x (by norm_num) (by linarith) hax
    have h3b := hinv3_mono 3 x (b : ℝ) (by norm_num) hx_pos hxb
    have h4a := hinv3_mono 4 (a : ℝ) x (by norm_num) (by linarith) hax
    have h4b := hinv3_mono 4 x (b : ℝ) (by norm_num) hx_pos hxb
    have hlo : 240 / (1 + (b : ℝ)) ^ 3 - 2520 / (2 + (a : ℝ)) ^ 3 +
        6720 / (3 + (b : ℝ)) ^ 3 - 5040 / (4 + (a : ℝ)) ^ 3 ≤ g2 x := by
      dsimp only [g2]; simp only [div_eq_mul_inv, one_mul] at *; linarith
    have hhi : g2 x ≤ 240 / (1 + (a : ℝ)) ^ 3 - 2520 / (2 + (b : ℝ)) ^ 3 +
        6720 / (3 + (a : ℝ)) ^ 3 - 5040 / (4 + (b : ℝ)) ^ 3 := by
      dsimp only [g2]; simp only [div_eq_mul_inv, one_mul] at *; linarith
    cases inc with
    | true =>
      simp only [↓reduceIte, decide_eq_true_eq] at hcond
      have hpos_lo : (0 : ℝ) < ((mm4g2LoQ a b : ℚ) : ℝ) := by exact_mod_cast hcond.2.2
      rw [← hg2Lo_cast] at hpos_lo
      exact ne_of_gt (lt_of_lt_of_le hpos_lo hlo)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcond
      have hneg_hi : ((mm4g2HiQ a b : ℚ) : ℝ) < 0 := by exact_mod_cast hcond.2.2
      rw [← hg2Hi_cast] at hneg_hi
      exact ne_of_lt (lt_of_le_of_lt hhi hneg_hi)
  have hv_pos : 0 < v := mm4_v_pos (by linarith) (by linarith)
  exact ⟨x, v, by linarith, by linarith, hv_pos, hv_eq, hv_deriv, hd2_ne,
    (hasDerivAt_mm4RHS_param x v).deriv⟩

private lemma cert_mm4_F1 : checkMM4Fold 1 2 (633 / 500) (1267 / 1000) true = true := by decide +kernel
private lemma cert_mm4_F2 : checkMM4Fold 2 3 (23683 / 10000) (5921 / 2500) false = true := by decide +kernel
private lemma cert_mm4_F3 : checkMM4Fold 3 4 (1387 / 400) (8669 / 2500) true = true := by decide +kernel
private lemma cert_mm4_F4 : checkMM4Fold 4 5 (2293 / 500) (4587 / 1000) false = true := by decide +kernel

/-- Sharp minimal `m = 4` tristable witness (`v0 = 5`): exact positive steady-state set
    `{1, 2, 3, 4, 5}`, alternating stability (`1, 3, 5` stable; `2, 4` unstable), and 4 certified
    nondegenerate 1D saddle-node (fold) bifurcations `(x_j^*, v_{0,j}^*)` in `(1,2), (2,3),
    (3,4), (4,5)` with `v_{0,j}^* > 0`, `f = 0`, `f_x = 0`, `f_xx ≠ 0`, and `f_{v0} = 1 ≠ 0`. -/
theorem mm_1species_m4_tristable_5_and_folds :
    (∀ x : ℝ, 0 < x → (mm4RHS 5 x = 0 ↔ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5)) ∧
    deriv (mm4RHS 5) 1 = -1 / 5 ∧
    deriv (mm4RHS 5) 2 = 1 / 60 ∧
    deriv (mm4RHS 5) 3 = -1 / 210 ∧
    deriv (mm4RHS 5) 4 = 1 / 280 ∧
    deriv (mm4RHS 5) 5 = -1 / 126 ∧
    (∃ x1 v1, 1 < x1 ∧ x1 < 2 ∧ 0 < v1 ∧ mm4RHS v1 x1 = 0 ∧ deriv (mm4RHS v1) x1 = 0 ∧
      deriv (deriv (mm4RHS v1)) x1 ≠ 0 ∧ deriv (fun s => mm4RHS s x1) v1 = 1) ∧
    (∃ x2 v2, 2 < x2 ∧ x2 < 3 ∧ 0 < v2 ∧ mm4RHS v2 x2 = 0 ∧ deriv (mm4RHS v2) x2 = 0 ∧
      deriv (deriv (mm4RHS v2)) x2 ≠ 0 ∧ deriv (fun s => mm4RHS s x2) v2 = 1) ∧
    (∃ x3 v3, 3 < x3 ∧ x3 < 4 ∧ 0 < v3 ∧ mm4RHS v3 x3 = 0 ∧ deriv (mm4RHS v3) x3 = 0 ∧
      deriv (deriv (mm4RHS v3)) x3 ≠ 0 ∧ deriv (fun s => mm4RHS s x3) v3 = 1) ∧
    (∃ x4 v4, 4 < x4 ∧ x4 < 5 ∧ 0 < v4 ∧ mm4RHS v4 x4 = 0 ∧ deriv (mm4RHS v4) x4 = 0 ∧
      deriv (deriv (mm4RHS v4)) x4 ≠ 0 ∧ deriv (fun s => mm4RHS s x4) v4 = 1) := by
  have hroots : ∀ x : ℝ, 0 < x → (mm4RHS 5 x = 0 ↔ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) := by
    intro x hx
    rw [mm4RHS_five_factor hx]
    have hden : (1 + x) * (2 + x) * (3 + x) * (4 + x) ≠ 0 := by positivity
    rw [div_eq_zero_iff, or_iff_left hden, neg_eq_zero]
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h1234 | h5
      · rcases mul_eq_zero.mp h1234 with h123 | h4
        · rcases mul_eq_zero.mp h123 with h12 | h3
          · rcases mul_eq_zero.mp h12 with h1 | h2
            · exact Or.inl (by linarith)
            · exact Or.inr (Or.inl (by linarith))
          · exact Or.inr (Or.inr (Or.inl (by linarith)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> ring
  have hd1 : deriv (mm4RHS 5) 1 = -1 / 5 := by
    rw [(hasDerivAt_mm4RHS 5 (by norm_num)).deriv]; norm_num
  have hd2 : deriv (mm4RHS 5) 2 = 1 / 60 := by
    rw [(hasDerivAt_mm4RHS 5 (by norm_num)).deriv]; norm_num
  have hd3 : deriv (mm4RHS 5) 3 = -1 / 210 := by
    rw [(hasDerivAt_mm4RHS 5 (by norm_num)).deriv]; norm_num
  have hd4 : deriv (mm4RHS 5) 4 = 1 / 280 := by
    rw [(hasDerivAt_mm4RHS 5 (by norm_num)).deriv]; norm_num
  have hd5 : deriv (mm4RHS 5) 5 = -1 / 126 := by
    rw [(hasDerivAt_mm4RHS 5 (by norm_num)).deriv]; norm_num
  refine ⟨hroots, hd1, hd2, hd3, hd4, hd5,
    by simpa using mm4_fold_of_check cert_mm4_F1,
    by simpa using mm4_fold_of_check cert_mm4_F2,
    by simpa using mm4_fold_of_check cert_mm4_F3,
    by simpa using mm4_fold_of_check cert_mm4_F4⟩

/-! ### 4. Minimal integer 6-channel tetrastable witness (`{1, 2, 3, 4, 5, 6, 7}`) -/

/-- Exact integer 6-channel Michaelis-Menten ODE realizing tetrastability (7 steady states). -/
noncomputable def mm6RHS (x : ℝ) : ℝ :=
  7 - x - 336 * x / (1 + x) + 3780 * x / (2 + x) - 16800 * x / (3 + x) +
    34650 * x / (4 + x) - 33264 * x / (5 + x) + 12012 * x / (6 + x)

lemma mm6RHS_factor {x : ℝ} (hx : 0 < x) :
    mm6RHS x = -((x - 1) * (x - 2) * (x - 3) * (x - 4) * (x - 5) * (x - 6) * (x - 7)) /
      ((1 + x) * (2 + x) * (3 + x) * (4 + x) * (5 + x) * (6 + x)) := by
  have h1 : 1 + x ≠ 0 := by linarith
  have h2 : 2 + x ≠ 0 := by linarith
  have h3 : 3 + x ≠ 0 := by linarith
  have h4 : 4 + x ≠ 0 := by linarith
  have h5 : 5 + x ≠ 0 := by linarith
  have h6 : 6 + x ≠ 0 := by linarith
  unfold mm6RHS
  field_simp [h1, h2, h3, h4, h5, h6]
  ring

lemma hasDerivAt_mm6RHS {x : ℝ} (hx : 0 < x) :
    HasDerivAt mm6RHS
      (-1 - 336 / (1 + x) ^ 2 + 7560 / (2 + x) ^ 2 - 50400 / (3 + x) ^ 2 +
        138600 / (4 + x) ^ 2 - 166320 / (5 + x) ^ 2 + 72072 / (6 + x) ^ 2) x := by
  have h1 : 1 + x ≠ 0 := by linarith
  have h2 : 2 + x ≠ 0 := by linarith
  have h3 : 3 + x ≠ 0 := by linarith
  have h4 : 4 + x ≠ 0 := by linarith
  have h5 : 5 + x ≠ 0 := by linarith
  have h6 : 6 + x ≠ 0 := by linarith
  have d_term : ∀ (c K : ℝ), K + x ≠ 0 →
      HasDerivAt (fun y : ℝ => c * y / (K + y)) (c * K / (K + x) ^ 2) x := by
    intro c K hK
    have hnum : HasDerivAt (fun y : ℝ => c * y) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have hden : HasDerivAt (fun y : ℝ => K + y) 1 x :=
      (hasDerivAt_id x).const_add K
    convert hnum.div hden hK using 1
    field_simp [hK]; ring
  have hd0 : HasDerivAt (fun y : ℝ => (7 : ℝ) - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (7 : ℝ)
  have hd := (((((hd0.sub (d_term 336 1 h1)).add (d_term 3780 2 h2)).sub
    (d_term 16800 3 h3)).add (d_term 34650 4 h4)).sub
    (d_term 33264 5 h5)).add (d_term 12012 6 h6)
  convert hd using 1
  · ext y; unfold mm6RHS; simp
  · ring

/-- Sharp minimal `m = 6` tetrastable witness: exact positive steady-state set `{1, ..., 7}`
    with 4 exponentially stable states (`1, 3, 5, 7`) and 3 unstable states (`2, 4, 6`). -/
theorem mm_1species_m6_tetrastable_7 :
    (∀ x : ℝ, 0 < x →
      (mm6RHS x = 0 ↔ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7)) ∧
    deriv mm6RHS 1 < 0 ∧ 0 < deriv mm6RHS 2 ∧ deriv mm6RHS 3 < 0 ∧
    0 < deriv mm6RHS 4 ∧ deriv mm6RHS 5 < 0 ∧ 0 < deriv mm6RHS 6 ∧ deriv mm6RHS 7 < 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [mm6RHS_factor hx]
    have hden : (1 + x) * (2 + x) * (3 + x) * (4 + x) * (5 + x) * (6 + x) ≠ 0 := by positivity
    rw [div_eq_zero_iff, or_iff_left hden, neg_eq_zero]
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h16 | h7
      · rcases mul_eq_zero.mp h16 with h15 | h6
        · rcases mul_eq_zero.mp h15 with h14 | h5
          · rcases mul_eq_zero.mp h14 with h13 | h4
            · rcases mul_eq_zero.mp h13 with h12 | h3
              · rcases mul_eq_zero.mp h12 with h1 | h2
                · exact Or.inl (by linarith)
                · exact Or.inr (Or.inl (by linarith))
              · exact Or.inr (Or.inr (Or.inl (by linarith)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> ring
  · rw [(hasDerivAt_mm6RHS (by norm_num)).deriv]; norm_num
  · rw [(hasDerivAt_mm6RHS (by norm_num)).deriv]; norm_num
  · rw [(hasDerivAt_mm6RHS (by norm_num)).deriv]; norm_num
  · rw [(hasDerivAt_mm6RHS (by norm_num)).deriv]; norm_num
  · rw [(hasDerivAt_mm6RHS (by norm_num)).deriv]; norm_num
  · rw [(hasDerivAt_mm6RHS (by norm_num)).deriv]; norm_num
  · rw [(hasDerivAt_mm6RHS (by norm_num)).deriv]; norm_num

end CRNTNonMass.MichaelisMenten
