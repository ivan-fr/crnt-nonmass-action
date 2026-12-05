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

/-- Sharp minimal `m = 4` tristable witness (`v0 = 5`): exact positive steady-state set
    `{1, 2, 3, 4, 5}`, alternating stability (`1, 3, 5` stable; `2, 4` unstable), and 4 exact
    fold bifurcations `(x_j^*, v_{0,j}^*)` in `(1,2), (2,3), (3,4), (4,5)` with `v_{0,j}^* > 0`. -/
theorem mm_1species_m4_tristable_5_and_folds :
    (∀ x : ℝ, 0 < x → (mm4RHS 5 x = 0 ↔ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5)) ∧
    deriv (mm4RHS 5) 1 = -1 / 5 ∧
    deriv (mm4RHS 5) 2 = 1 / 60 ∧
    deriv (mm4RHS 5) 3 = -1 / 210 ∧
    deriv (mm4RHS 5) 4 = 1 / 280 ∧
    deriv (mm4RHS 5) 5 = -1 / 126 ∧
    (∃ x1 v1, 1 < x1 ∧ x1 < 2 ∧ 0 < v1 ∧ mm4RHS v1 x1 = 0 ∧ deriv (mm4RHS v1) x1 = 0) ∧
    (∃ x2 v2, 2 < x2 ∧ x2 < 3 ∧ 0 < v2 ∧ mm4RHS v2 x2 = 0 ∧ deriv (mm4RHS v2) x2 = 0) ∧
    (∃ x3 v3, 3 < x3 ∧ x3 < 4 ∧ 0 < v3 ∧ mm4RHS v3 x3 = 0 ∧ deriv (mm4RHS v3) x3 = 0) ∧
    (∃ x4 v4, 4 < x4 ∧ x4 < 5 ∧ 0 < v4 ∧ mm4RHS v4 x4 = 0 ∧ deriv (mm4RHS v4) x4 = 0) := by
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
  -- Helper producing an exact fold in `(a, b) ⊆ [1, 5]` by Rolle's theorem:
  have mkFold : ∀ a b : ℝ, 1 ≤ a → a < b → b ≤ 5 →
      mm4RHS 5 a = 0 → mm4RHS 5 b = 0 →
      ∃ x v, a < x ∧ x < b ∧ 0 < v ∧ mm4RHS v x = 0 ∧ deriv (mm4RHS v) x = 0 := by
    intro a b ha1 hab hb5 hfa hfb
    have hcont : ContinuousOn (mm4RHS 5) (Set.Icc a b) := fun x hx =>
      (hasDerivAt_mm4RHS 5 (by linarith [hx.1])).continuousAt.continuousWithinAt
    rcases exists_deriv_eq_zero hab hcont (by rw [hfa, hfb]) with ⟨x, ⟨hax, hxb⟩, hdx⟩
    have hx_pos : 0 < x := by linarith
    let v : ℝ := 5 - mm4RHS 5 x
    have hv_eq : mm4RHS v x = 0 := by
      dsimp only [v, mm4RHS]; ring
    have hv_deriv : deriv (mm4RHS v) x = 0 := by
      rw [(hasDerivAt_mm4RHS v hx_pos).deriv]
      rw [(hasDerivAt_mm4RHS 5 hx_pos).deriv] at hdx
      exact hdx
    have hv_pos : 0 < v := by
      dsimp only [v]
      rw [mm4RHS_five_factor hx_pos]
      have hden_ge : (120 : ℝ) ≤ (1 + x) * (2 + x) * (3 + x) * (4 + x) := by
        have h1 : (2 : ℝ) ≤ 1 + x := by linarith
        have h2 : (3 : ℝ) ≤ 2 + x := by linarith
        have h3 : (4 : ℝ) ≤ 3 + x := by linarith
        have h4 : (5 : ℝ) ≤ 4 + x := by linarith
        have h12 : (6 : ℝ) ≤ (1 + x) * (2 + x) := by nlinarith
        have h34 : (20 : ℝ) ≤ (3 + x) * (4 + x) := by nlinarith
        nlinarith
      have hnum_le : |(x - 1) * (x - 2) * (x - 3) * (x - 4) * (x - 5)| ≤ 288 := by
        have h1 : |x - 1| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
        have h2 : |x - 2| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
        have h3 : |x - 3| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have h4 : |x - 4| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
        have h5 : |x - 5| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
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
        nlinarith [hden_ge, hnum_bound]
      linarith
    exact ⟨x, v, hax, hxb, hv_pos, hv_eq, hv_deriv⟩
  refine ⟨hroots, hd1, hd2, hd3, hd4, hd5,
    mkFold 1 2 (by norm_num) (by norm_num) (by norm_num) ((hroots 1 (by norm_num)).mpr (Or.inl rfl))
      ((hroots 2 (by norm_num)).mpr (Or.inr (Or.inl rfl))),
    mkFold 2 3 (by norm_num) (by norm_num) (by norm_num) ((hroots 2 (by norm_num)).mpr (Or.inr (Or.inl rfl)))
      ((hroots 3 (by norm_num)).mpr (Or.inr (Or.inr (Or.inl rfl)))),
    mkFold 3 4 (by norm_num) (by norm_num) (by norm_num) ((hroots 3 (by norm_num)).mpr (Or.inr (Or.inr (Or.inl rfl))))
      ((hroots 4 (by norm_num)).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    mkFold 4 5 (by norm_num) (by norm_num) (by norm_num) ((hroots 4 (by norm_num)).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      ((hroots 5 (by norm_num)).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩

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
