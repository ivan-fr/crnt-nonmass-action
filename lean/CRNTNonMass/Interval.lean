import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic

/-!
# Certified Rational Interval Arithmetic, Routh-Hurwitz Criteria, and 2D Krawczyk

This module provides the shared certified analysis infrastructure for non-mass-action CRNT:
1. Bounded-denominator rational interval arithmetic `QIv` (`D = 2^64`), including a
   kernel-computable, proven-sound enclosure `QIv.expNeg` for `Real.exp (-x)`.
2. Exact 2x2, 3x3, and 4x4 Routh-Hurwitz exponential stability and instability criteria
   for real matrices via their complex characteristic polynomials.
3. A proven 2D `l_infinity`-Krawczyk existence theorem on closed boxes in `ℝ × ℝ`.
-/

namespace CRNTNonMass

/-! ### 1. Bounded-denominator rational interval arithmetic -/

/-- Dyadic rounding scale `2^64` preventing denominator blowup during kernel evaluation. -/
def qScale : ℕ := 2 ^ 64

/-- Outward downward rounding of a rational number to denominator `2^64`. -/
def rdown (q : ℚ) : ℚ :=
  ((Int.ediv (q.num * (qScale : ℤ)) (q.den : ℤ) : ℤ) : ℚ) / (qScale : ℚ)

/-- Outward upward rounding of a rational number to denominator `2^64`. -/
def rup (q : ℚ) : ℚ := -rdown (-q)

lemma rdown_le (q : ℚ) : rdown q ≤ q := by
  unfold rdown
  have hden_pos : (0 : ℤ) < (q.den : ℤ) := Int.natCast_pos.mpr q.pos
  have hden_ne : (q.den : ℤ) ≠ 0 := ne_of_gt hden_pos
  have hdiv : Int.ediv (q.num * (qScale : ℤ)) (q.den : ℤ) * (q.den : ℤ) ≤
      q.num * (qScale : ℤ) :=
    Int.ediv_mul_le (q.num * (qScale : ℤ)) hden_ne
  have hdivQ : ((Int.ediv (q.num * (qScale : ℤ)) (q.den : ℤ) : ℤ) : ℚ) * (q.den : ℚ) ≤
      (q.num : ℚ) * (qScale : ℚ) := by
    exact_mod_cast hdiv
  have hS : (0 : ℚ) < (qScale : ℚ) := by unfold qScale; positivity
  have hD : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.pos
  rw [div_le_iff₀ hS]
  have hq : q * (q.den : ℚ) = (q.num : ℚ) :=
    calc q * (q.den : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := by rw [Rat.num_div_den q]
      _ = (q.num : ℚ) := div_mul_cancel₀ _ (ne_of_gt hD)
  nlinarith

lemma le_rup (q : ℚ) : q ≤ rup q := by
  unfold rup
  have h := rdown_le (-q)
  linarith

lemma rdown_nonneg {q : ℚ} (hq : 0 ≤ q) : 0 ≤ rdown q := by
  unfold rdown
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hden : (0 : ℤ) ≤ (q.den : ℤ) := Int.natCast_nonneg q.den
  have h1 : 0 ≤ Int.ediv (q.num * (qScale : ℤ)) (q.den : ℤ) :=
    Int.ediv_nonneg (mul_nonneg hnum (Int.natCast_nonneg qScale)) hden
  have h1Q : (0 : ℚ) ≤ ((Int.ediv (q.num * (qScale : ℤ)) (q.den : ℤ) : ℤ) : ℚ) := by
    exact_mod_cast h1
  have hS : (0 : ℚ) < (qScale : ℚ) := by unfold qScale; positivity
  exact div_nonneg h1Q (le_of_lt hS)

/-- Closed rational interval `[lo, hi]`. -/
structure QIv where
  lo : ℚ
  hi : ℚ

/-- Membership of a real number in a rational interval. -/
def QIv.mem (I : QIv) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

def QIv.const (q : ℚ) : QIv := ⟨q, q⟩
def QIv.round (I : QIv) : QIv := ⟨rdown I.lo, rup I.hi⟩
def QIv.neg (I : QIv) : QIv := ⟨-I.hi, -I.lo⟩
def QIv.add (I J : QIv) : QIv := (⟨I.lo + J.lo, I.hi + J.hi⟩ : QIv).round
def QIv.sub (I J : QIv) : QIv := (⟨I.lo - J.hi, I.hi - J.lo⟩ : QIv).round

def QIv.mul (I J : QIv) : QIv :=
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  (⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4)⟩ : QIv).round

def QIv.invPos (I : QIv) : QIv := (⟨I.hi⁻¹, I.lo⁻¹⟩ : QIv).round
def QIv.divPos (I J : QIv) : QIv := QIv.mul I (QIv.invPos J)

lemma QIv.mem_const (q : ℚ) : (QIv.const q).mem (q : ℝ) := ⟨le_rfl, le_rfl⟩

lemma QIv.mem_round {I : QIv} {x : ℝ} (h : I.mem x) : I.round.mem x := by
  refine ⟨?_, ?_⟩
  · have h1 : (rdown I.lo : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast rdown_le I.lo
    exact le_trans h1 h.1
  · have h2 : (I.hi : ℝ) ≤ (rup I.hi : ℝ) := by exact_mod_cast le_rup I.hi
    exact le_trans h.2 h2

lemma QIv.mem_neg {I : QIv} {x : ℝ} (h : I.mem x) : (QIv.neg I).mem (-x) := by
  simp only [QIv.mem, QIv.neg, Rat.cast_neg]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

lemma QIv.mem_add {I J : QIv} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (QIv.add I J).mem (x + y) := by
  apply QIv.mem_round
  simp only [QIv.mem, Rat.cast_add]
  exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩

lemma QIv.mem_sub {I J : QIv} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (QIv.sub I J).mem (x - y) := by
  apply QIv.mem_round
  simp only [QIv.mem, Rat.cast_sub]
  exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

lemma QIv.mem_mul {I J : QIv} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (QIv.mul I J).mem (x * y) := by
  apply QIv.mem_round
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  have h1 : (0 : ℝ) ≤ (x - I.lo) * (y - J.lo) := mul_nonneg (by linarith) (by linarith)
  have h2 : (0 : ℝ) ≤ (I.hi - x) * (J.hi - y) := mul_nonneg (by linarith) (by linarith)
  have h3 : (0 : ℝ) ≤ (x - I.lo) * (J.hi - y) := mul_nonneg (by linarith) (by linarith)
  have h4 : (0 : ℝ) ≤ (I.hi - x) * (y - J.lo) := mul_nonneg (by linarith) (by linarith)
  constructor
  · simp only [QIv.mem, Rat.cast_min, Rat.cast_mul]
    by_cases hy0 : (0 : ℝ) ≤ y
    · by_cases hx0 : (0 : ℝ) ≤ I.lo
      · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by nlinarith))
      · exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (by nlinarith))
    · by_cases hx0 : (0 : ℝ) ≤ I.hi
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by nlinarith))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by nlinarith))
  · simp only [QIv.mem, Rat.cast_max, Rat.cast_mul]
    by_cases hy0 : (0 : ℝ) ≤ y
    · by_cases hx0 : (0 : ℝ) ≤ I.hi
      · exact le_trans (by nlinarith) (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_trans (by nlinarith) (le_trans (le_max_left _ _) (le_max_right _ _))
    · by_cases hx0 : (0 : ℝ) ≤ I.lo
      · exact le_trans (by nlinarith) (le_trans (le_max_right _ _) (le_max_left _ _))
      · exact le_trans (by nlinarith) (le_trans (le_max_left _ _) (le_max_left _ _))

lemma QIv.mem_invPos {I : QIv} {x : ℝ} (hx : I.mem x) (hI : 0 < I.lo) :
    (QIv.invPos I).mem x⁻¹ := by
  apply QIv.mem_round
  have hIlo : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hI
  have hx_pos : 0 < x := lt_of_lt_of_le hIlo hx.1
  have hIhi : (0 : ℝ) < (I.hi : ℝ) := lt_of_lt_of_le hx_pos hx.2
  refine ⟨?_, ?_⟩
  · simp only [Rat.cast_inv]
    exact (inv_le_inv₀ hIhi hx_pos).mpr hx.2
  · simp only [Rat.cast_inv]
    exact (inv_le_inv₀ hx_pos hIlo).mpr hx.1

lemma QIv.mem_divPos {I J : QIv} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) (hJ : 0 < J.lo) :
    (QIv.divPos I J).mem (x / y) := by
  rw [div_eq_mul_inv]
  exact QIv.mem_mul hx (QIv.mem_invPos hy hJ)

lemma QIv.pos_of_lo_pos {I : QIv} {x : ℝ} (h : I.mem x) (hlo : 0 < I.lo) : 0 < x :=
  lt_of_lt_of_le (by exact_mod_cast hlo) h.1

lemma QIv.neg_of_hi_neg {I : QIv} {x : ℝ} (h : I.mem x) (hhi : I.hi < 0) : x < 0 :=
  lt_of_le_of_lt h.2 (by exact_mod_cast hhi)

lemma QIv.abs_le_max {I : QIv} {x : ℝ} (h : I.mem x) :
    |x| ≤ (max |I.lo| |I.hi| : ℚ) := by
  rw [abs_le]
  have hlo : -(max |I.lo| |I.hi| : ℝ) ≤ (I.lo : ℝ) := by
    have : -|I.lo| ≤ I.lo := neg_abs_le I.lo
    have h1 : |I.lo| ≤ max |I.lo| |I.hi| := le_max_left _ _
    exact_mod_cast (by linarith : -(max |I.lo| |I.hi|) ≤ I.lo)
  have hhi : (I.hi : ℝ) ≤ (max |I.lo| |I.hi| : ℝ) := by
    have : I.hi ≤ |I.hi| := le_abs_self I.hi
    have h2 : |I.hi| ≤ max |I.lo| |I.hi| := le_max_right _ _
    exact_mod_cast (by linarith : I.hi ≤ max |I.lo| |I.hi|)
  exact ⟨le_trans (by simpa using hlo) h.1, le_trans h.2 (by simpa using hhi)⟩

/-! ### 2. Proven-sound rational interval enclosure for `Real.exp (-x)` -/

private lemma exp_neg_taylor_bounds {y : ℝ} (hy : 0 ≤ y) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 ≤ Real.exp (-y) ∧
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 - t ≤ Real.exp (-t) := by
    intro t _
    linarith [Real.add_one_le_exp (-t)]
  have hd_exp : ∀ s : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-s)) s := by
    intro s
    have h := (hasDerivAt_neg s).exp
    convert h using 1
    ring
  have h2 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
    intro t ht
    let f : ℝ → ℝ := fun s => 1 - s + s ^ 2 / 2 - Real.exp (-s)
    have hf : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt f (-1 + s + Real.exp (-s)) s := by
      intro s _
      have hd1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + s) s := by
        have := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
          ((hasDerivAt_pow 2 s).div_const 2)
        convert this using 1
        · ext x; simp
        · norm_num; ring
      convert hd1.sub (hd_exp s) using 1; ring
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hf s (interior_subset hs)).deriv]
          linarith [h1 s (interior_subset hs)])
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    simp only [f] at h0; norm_num at h0; linarith
  have h3 : ∀ t : ℝ, 0 ≤ t → 1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := by
    intro t ht
    let f : ℝ → ℝ := fun s => Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6)
    have hf : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt f (-Real.exp (-s) + 1 - s + s ^ 2 / 2) s := by
      intro s _
      have hd2 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2 - s ^ 3 / 6) (-1 + s - s ^ 2 / 2) s := by
        have := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
          ((hasDerivAt_pow 2 s).div_const 2)).sub ((hasDerivAt_pow 3 s).div_const 6)
        convert this using 1
        · ext x; simp
        · norm_num; ring
      convert (hd_exp s).sub hd2 using 1; ring
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hf s (interior_subset hs)).deriv]
          linarith [h2 s (interior_subset hs)])
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    simp only [f] at h0; norm_num at h0; linarith
  have h4 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 := by
    intro t ht
    let f : ℝ → ℝ := fun s => (1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24) - Real.exp (-s)
    have hf : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivAt f (Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6)) s := by
      intro s _
      have hd1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24)
          (-1 + s - s ^ 2 / 2 + s ^ 3 / 6) s := by
        have := ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
          ((hasDerivAt_pow 2 s).div_const 2)).sub ((hasDerivAt_pow 3 s).div_const 6)).add
          ((hasDerivAt_pow 4 s).div_const 24)
        convert this using 1
        · ext x; simp
        · norm_num; ring
      convert hd1.sub (hd_exp s) using 1; ring
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hf s (interior_subset hs)).deriv]
          linarith [h3 s (interior_subset hs)])
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    simp only [f] at h0; norm_num at h0; linarith
  have h5 : ∀ t : ℝ, 0 ≤ t →
      1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 ≤ Real.exp (-t) := by
    intro t ht
    let f : ℝ → ℝ := fun s =>
      Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24 - s ^ 5 / 120)
    have hf : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivAt f ((1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24) - Real.exp (-s)) s := by
      intro s _
      have hd2 : HasDerivAt
          (fun s : ℝ => 1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24 - s ^ 5 / 120)
          (-1 + s - s ^ 2 / 2 + s ^ 3 / 6 - s ^ 4 / 24) s := by
        have := (((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
          ((hasDerivAt_pow 2 s).div_const 2)).sub ((hasDerivAt_pow 3 s).div_const 6)).add
          ((hasDerivAt_pow 4 s).div_const 24)).sub ((hasDerivAt_pow 5 s).div_const 120)
        convert this using 1
        · ext x; simp
        · norm_num; ring
      convert (hd_exp s).sub hd2 using 1; ring
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hf s (interior_subset hs)).deriv]
          linarith [h4 s (interior_subset hs)])
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    simp only [f] at h0; norm_num at h0; linarith
  exact ⟨h5 y hy, h4 y hy⟩

/-- Repeated outward-rounded squaring of a nonnegative rational interval `k` times. -/
def squareLoop (k : ℕ) (lo hi : ℚ) : QIv :=
  match k with
  | 0 => ⟨lo, hi⟩
  | n + 1 => squareLoop n (rdown (lo * lo)) (rup (hi * hi))

lemma mem_squareLoop (k : ℕ) {lo hi : ℚ} {z : ℝ}
    (hlo0 : 0 ≤ lo) (hlo : (lo : ℝ) ≤ z) (hhi : z ≤ (hi : ℝ)) :
    (squareLoop k lo hi).mem (z ^ (2 ^ k)) := by
  induction k generalizing lo hi z with
  | zero =>
    simpa [squareLoop, QIv.mem] using ⟨hlo, hhi⟩
  | succ n ih =>
    simp only [squareLoop]
    have hz0 : 0 ≤ z := le_trans (by exact_mod_cast hlo0) hlo
    have hlo0' : 0 ≤ rdown (lo * lo) := rdown_nonneg (mul_nonneg hlo0 hlo0)
    have hlo' : (rdown (lo * lo) : ℝ) ≤ z ^ 2 := by
      have h1 : (rdown (lo * lo) : ℝ) ≤ ((lo * lo : ℚ) : ℝ) := by
        exact_mod_cast rdown_le (lo * lo)
      have h2 : (lo : ℝ) * (lo : ℝ) ≤ z * z :=
        mul_le_mul hlo hlo (by exact_mod_cast hlo0) hz0
      simpa [Rat.cast_mul, sq] using le_trans h1 h2
    have hhi' : z ^ 2 ≤ (rup (hi * hi) : ℝ) := by
      have h1 : ((hi * hi : ℚ) : ℝ) ≤ (rup (hi * hi) : ℝ) := by
        exact_mod_cast le_rup (hi * hi)
      have hhi0 : 0 ≤ (hi : ℝ) := le_trans hz0 hhi
      have h2 : z * z ≤ (hi : ℝ) * (hi : ℝ) := mul_le_mul hhi hhi hz0 hhi0
      simpa [Rat.cast_mul, sq] using le_trans h2 h1
    have hpow : z ^ (2 ^ (n + 1)) = (z ^ 2) ^ (2 ^ n) := by
      rw [← pow_mul, mul_comm, ← pow_succ]
    rw [hpow]
    exact ih hlo0' hlo' hhi'

/-- Kernel-computable rational interval enclosure for `Real.exp (-x)` on `x ∈ I` (`I.lo ≥ 0`),
    using `2^k` argument halving and 5-term alternating Taylor bounds. -/
def QIv.expNeg (k : ℕ) (I : QIv) : QIv :=
  let n : ℚ := (2 ^ k : ℕ)
  let yHi := I.hi / n
  let yLo := I.lo / n
  let tLo := 1 - yHi + yHi ^ 2 / 2 - yHi ^ 3 / 6 + yHi ^ 4 / 24 - yHi ^ 5 / 120
  let tHi := 1 - yLo + yLo ^ 2 / 2 - yLo ^ 3 / 6 + yLo ^ 4 / 24
  squareLoop k (max 0 (rdown tLo)) (rup tHi)

lemma QIv.mem_expNeg (k : ℕ) {I : QIv} {x : ℝ} (hx : I.mem x) (hI : 0 ≤ I.lo) :
    (QIv.expNeg k I).mem (Real.exp (-x)) := by
  unfold QIv.expNeg
  have hn_pos : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
  have hIloR : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hI
  have hx0 : 0 ≤ x := le_trans hIloR hx.1
  have hIhiR : (0 : ℝ) ≤ (I.hi : ℝ) := le_trans hx0 hx.2
  set z : ℝ := Real.exp (-(x / (2 ^ k : ℕ)))
  have hz_eq : z ^ (2 ^ k) = Real.exp (-x) := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [ne_of_gt hn_pos]
  rw [← hz_eq]
  have hyHi_nonneg : (0 : ℝ) ≤ (I.hi : ℝ) / (2 ^ k : ℕ) := div_nonneg hIhiR (le_of_lt hn_pos)
  have hyLo_nonneg : (0 : ℝ) ≤ (I.lo : ℝ) / (2 ^ k : ℕ) := div_nonneg hIloR (le_of_lt hn_pos)
  have hlo_taylor := (exp_neg_taylor_bounds hyHi_nonneg).1
  have hhi_taylor := (exp_neg_taylor_bounds hyLo_nonneg).2
  have hmono_lo : Real.exp (-((I.hi : ℝ) / (2 ^ k : ℕ))) ≤ z := by
    apply Real.exp_le_exp.mpr
    have : x / (2 ^ k : ℕ) ≤ (I.hi : ℝ) / (2 ^ k : ℕ) :=
      div_le_div_of_nonneg_right hx.2 (le_of_lt hn_pos)
    linarith
  have hmono_hi : z ≤ Real.exp (-((I.lo : ℝ) / (2 ^ k : ℕ))) := by
    apply Real.exp_le_exp.mpr
    have : (I.lo : ℝ) / (2 ^ k : ℕ) ≤ x / (2 ^ k : ℕ) :=
      div_le_div_of_nonneg_right hx.1 (le_of_lt hn_pos)
    linarith
  let yHiQ : ℚ := I.hi / (2 ^ k : ℕ)
  let yLoQ : ℚ := I.lo / (2 ^ k : ℕ)
  let tLoQ : ℚ := 1 - yHiQ + yHiQ ^ 2 / 2 - yHiQ ^ 3 / 6 + yHiQ ^ 4 / 24 - yHiQ ^ 5 / 120
  let tHiQ : ℚ := 1 - yLoQ + yLoQ ^ 2 / 2 - yLoQ ^ 3 / 6 + yLoQ ^ 4 / 24
  apply mem_squareLoop k (le_max_left 0 _)
  · rw [Rat.cast_max, Rat.cast_zero]
    apply max_le (le_of_lt (Real.exp_pos _))
    have hr : (rdown tLoQ : ℝ) ≤ (tLoQ : ℝ) := by exact_mod_cast rdown_le tLoQ
    have htLoR : (tLoQ : ℝ) = 1 - (I.hi : ℝ) / (2 ^ k : ℕ) + ((I.hi : ℝ) / (2 ^ k : ℕ)) ^ 2 / 2 -
        ((I.hi : ℝ) / (2 ^ k : ℕ)) ^ 3 / 6 + ((I.hi : ℝ) / (2 ^ k : ℕ)) ^ 4 / 24 -
        ((I.hi : ℝ) / (2 ^ k : ℕ)) ^ 5 / 120 := by
      dsimp only [tLoQ, yHiQ]; push_cast; rfl
    rw [htLoR] at hr
    exact le_trans hr (le_trans hlo_taylor hmono_lo)
  · have hr : (tHiQ : ℝ) ≤ (rup tHiQ : ℝ) := by exact_mod_cast le_rup tHiQ
    have htHiR : (tHiQ : ℝ) = 1 - (I.lo : ℝ) / (2 ^ k : ℕ) + ((I.lo : ℝ) / (2 ^ k : ℕ)) ^ 2 / 2 -
        ((I.lo : ℝ) / (2 ^ k : ℕ)) ^ 3 / 6 + ((I.lo : ℝ) / (2 ^ k : ℕ)) ^ 4 / 24 := by
      dsimp only [tHiQ, yLoQ]; push_cast; rfl
    rw [htHiR] at hr
    exact le_trans (le_trans hmono_hi hhi_taylor) hr

/-! ### 3. Exact 2x2, 3x3, and 4x4 Routh-Hurwitz Stability and Instability Criteria -/

/-- Matrix of Mathlib's Fréchet derivative `fderiv ℝ F x` in the standard basis of `Fin n → ℝ`. -/
noncomputable def fderivMatrix {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap

/-- Exponential stability of an equilibrium: every complex eigenvalue of `fderivMatrix F x`
    has strictly negative real part. -/
def IsExpStable {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : Prop :=
  ∀ μ : ℂ, (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - (fderivMatrix F x).map Complex.ofReal).det = 0 →
    μ.re < 0

/-- Instability of an equilibrium: `fderivMatrix F x` admits a complex eigenvalue with
    strictly positive real part. -/
def IsUnstable {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : Prop :=
  ∃ μ : ℂ, (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - (fderivMatrix F x).map Complex.ofReal).det = 0 ∧
    0 < μ.re

/-! #### 2x2 criteria -/

def tr2 (J : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := J 0 0 + J 1 1
def det2 (J : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := J 0 0 * J 1 1 - J 0 1 * J 1 0

lemma det2_eq (J : Matrix (Fin 2) (Fin 2) ℝ) : J.det = det2 J := by
  simp [det2, Matrix.det_fin_two]

lemma det_char_eq_quad (J : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℂ) :
    (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J.map Complex.ofReal).det =
      μ ^ 2 - (tr2 J : ℂ) * μ + (det2 J : ℂ) := by
  simp only [tr2, det2, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.map_apply, smul_eq_mul, Fin.isValue]
  norm_num
  ring

theorem routh_hurwitz_stable_2x2 (J : Matrix (Fin 2) (Fin 2) ℝ)
    (htr : tr2 J < 0) (hdet : 0 < det2 J) :
    J.det ≠ 0 ∧
      ∀ μ : ℂ, (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J.map Complex.ofReal).det = 0 →
        μ.re < 0 := by
  refine ⟨by rw [det2_eq]; linarith, ?_⟩
  intro μ hμ
  rw [det_char_eq_quad] at hμ
  have hre : (μ ^ 2 - (tr2 J : ℂ) * μ + (det2 J : ℂ)).re = 0 := by rw [hμ]; simp
  have him : (μ ^ 2 - (tr2 J : ℂ) * μ + (det2 J : ℂ)).im = 0 := by rw [hμ]; simp
  set u : ℝ := μ.re
  set v : ℝ := μ.im
  have hre' : u ^ 2 - v ^ 2 - tr2 J * u + det2 J = 0 := by
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, sq] at hre
    linarith
  have him' : v * (2 * u - tr2 J) = 0 := by
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, sq] at him
    linarith
  by_contra hu
  push Not at hu
  rcases mul_eq_zero.mp him' with hv | h2u
  · rw [hv] at hre'
    nlinarith [sq_nonneg u]
  · linarith

theorem unstable_2x2_of_det_neg (J : Matrix (Fin 2) (Fin 2) ℝ) (hdet : det2 J < 0) :
    J.det ≠ 0 ∧
      ∃ μ : ℂ, (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J.map Complex.ofReal).det = 0 ∧
        0 < μ.re := by
  refine ⟨by rw [det2_eq]; linarith, ?_⟩
  let D : ℝ := (tr2 J) ^ 2 - 4 * det2 J
  have hD : 0 < D := by dsimp [D]; nlinarith [sq_nonneg (tr2 J)]
  let r : ℝ := (tr2 J + Real.sqrt D) / 2
  have hr_pos : 0 < r := by
    dsimp [r]
    have hsq : |tr2 J| < Real.sqrt D := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by dsimp [D]; linarith)
    linarith [neg_abs_le (tr2 J)]
  refine ⟨(r : ℂ), ?_, by simpa using hr_pos⟩
  rw [det_char_eq_quad]
  have hroot : r ^ 2 - tr2 J * r + det2 J = 0 := by
    dsimp [r]
    have hs : Real.sqrt D ^ 2 = D := Real.sq_sqrt (le_of_lt hD)
    dsimp [D] at hs
    nlinarith
  exact_mod_cast hroot

theorem unstable_2x2_of_tr_pos_det_pos (J : Matrix (Fin 2) (Fin 2) ℝ)
    (htr : 0 < tr2 J) (hdet : 0 < det2 J) :
    J.det ≠ 0 ∧
      ∃ μ : ℂ, (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J.map Complex.ofReal).det = 0 ∧
        0 < μ.re := by
  refine ⟨by rw [det2_eq]; linarith, ?_⟩
  let D : ℝ := (tr2 J) ^ 2 - 4 * det2 J
  by_cases hD : 0 ≤ D
  · let r : ℝ := (tr2 J + Real.sqrt D) / 2
    have hr_pos : 0 < r := by
      dsimp [r]; linarith [Real.sqrt_nonneg D]
    refine ⟨(r : ℂ), ?_, by simpa using hr_pos⟩
    rw [det_char_eq_quad]
    have hroot : r ^ 2 - tr2 J * r + det2 J = 0 := by
      dsimp [r]
      have hs : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD
      dsimp [D] at hs
      nlinarith
    exact_mod_cast hroot
  · push Not at hD
    let u : ℝ := tr2 J / 2
    let v : ℝ := Real.sqrt (-D) / 2
    refine ⟨⟨u, v⟩, ?_, by simp [u]; linarith⟩
    rw [det_char_eq_quad]
    have hs : Real.sqrt (-D) ^ 2 = -D := Real.sq_sqrt (by linarith)
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_re, sq]
      dsimp [u, v, D] at hs ⊢
      nlinarith
    · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_im, sq]
      dsimp [u, v]
      ring

/-! #### 3x3 criteria -/

def rh3C1 (J : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := -(J 0 0 + J 1 1 + J 2 2)

def rh3C2 (J : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (J 0 0 * J 1 1 - J 0 1 * J 1 0) +
  (J 0 0 * J 2 2 - J 0 2 * J 2 0) +
  (J 1 1 * J 2 2 - J 1 2 * J 2 1)

def rh3C3 (J : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := -J.det

lemma det_char_eq_cubic (J : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℂ) :
    (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J.map Complex.ofReal).det =
      μ ^ 3 + (rh3C1 J : ℂ) * μ ^ 2 + (rh3C2 J : ℂ) * μ + (rh3C3 J : ℂ) := by
  simp only [rh3C1, rh3C2, rh3C3, Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.map_apply, smul_eq_mul, Fin.isValue]
  norm_num
  ring

theorem routh_hurwitz_stable_3x3 (J : Matrix (Fin 3) (Fin 3) ℝ)
    (hc1 : 0 < rh3C1 J) (hc3 : 0 < rh3C3 J) (hH2 : 0 < rh3C1 J * rh3C2 J - rh3C3 J) :
    J.det ≠ 0 ∧
      ∀ μ : ℂ, (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J.map Complex.ofReal).det = 0 →
        μ.re < 0 := by
  refine ⟨by unfold rh3C3 at hc3; linarith, ?_⟩
  intro μ hμ
  rw [det_char_eq_cubic] at hμ
  have hre : (μ ^ 3 + (rh3C1 J : ℂ) * μ ^ 2 + (rh3C2 J : ℂ) * μ + (rh3C3 J : ℂ)).re = 0 := by
    rw [hμ]; simp
  have him : (μ ^ 3 + (rh3C1 J : ℂ) * μ ^ 2 + (rh3C2 J : ℂ) * μ + (rh3C3 J : ℂ)).im = 0 := by
    rw [hμ]; simp
  set u : ℝ := μ.re
  set v : ℝ := μ.im
  set c1 : ℝ := rh3C1 J
  set c2 : ℝ := rh3C2 J
  set c3 : ℝ := rh3C3 J
  have hre' : u ^ 3 - 3 * u * v ^ 2 + c1 * (u ^ 2 - v ^ 2) + c2 * u + c3 = 0 := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      pow_succ, pow_zero, Complex.one_re, Complex.one_im, Complex.mul_im] at hre
    linarith
  have him' : v * (3 * u ^ 2 - v ^ 2 + 2 * c1 * u + c2) = 0 := by
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      pow_succ, pow_zero, Complex.one_re, Complex.one_im] at him
    linarith
  have hc2 : 0 < c2 := by nlinarith
  by_contra hu
  push Not at hu
  rcases mul_eq_zero.mp him' with hv | hv2
  · rw [hv] at hre'
    nlinarith [sq_nonneg u]
  · have hcomb : -8 * u ^ 3 - 8 * c1 * u ^ 2 - 2 * (c1 ^ 2 + c2) * u - (c1 * c2 - c3) = 0 := by
      nlinarith
    have h1 : 0 ≤ u ^ 3 := by positivity
    have h2 : 0 ≤ c1 * u ^ 2 := by positivity
    have h3 : 0 ≤ (c1 ^ 2 + c2) * u := by positivity
    nlinarith

theorem unstable_3x3_of_det_pos (J : Matrix (Fin 3) (Fin 3) ℝ) (hdet : 0 < J.det) :
    J.det ≠ 0 ∧
      ∃ μ : ℂ, (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J.map Complex.ofReal).det = 0 ∧
        0 < μ.re := by
  refine ⟨ne_of_gt hdet, ?_⟩
  let c1 := rh3C1 J; let c2 := rh3C2 J; let c3 := rh3C3 J
  let p : ℝ → ℝ := fun r => r ^ 3 + c1 * r ^ 2 + c2 * r + c3
  have hp_cont : Continuous p := by fun_prop
  have hp0 : p 0 < 0 := by simp [p, c3, rh3C3]; linarith
  let R : ℝ := |c1| + |c2| + |c3| + 1
  have hR_ge1 : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg c1, abs_nonneg c2, abs_nonneg c3]
  have hpR : 0 < p R := by
    dsimp [p]
    have h1 : -|c1| * R ^ 2 ≤ c1 * R ^ 2 := by nlinarith [neg_abs_le c1, sq_nonneg R]
    have h2 : -|c2| * R ≤ c2 * R := by nlinarith [neg_abs_le c2]
    have h3 : -|c3| ≤ c3 := neg_abs_le c3
    have hR2 : R ≤ R ^ 2 := by nlinarith
    have hR2_1 : 1 ≤ R ^ 2 := by nlinarith
    nlinarith [abs_nonneg c1, abs_nonneg c2, abs_nonneg c3]
  rcases intermediate_value_Icc (by linarith : (0 : ℝ) ≤ R) hp_cont.continuousOn
      ⟨le_of_lt hp0, le_of_lt hpR⟩ with ⟨r, ⟨hr0, _⟩, hpr⟩
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 (fun h => by rw [← h] at hpr; linarith)
  refine ⟨(r : ℂ), ?_, by simpa using hr_pos⟩
  rw [det_char_eq_cubic]
  have hcast : ((p r : ℝ) : ℂ) = 0 := by rw [hpr]; simp
  simpa [p, c1, c2, c3] using hcast

/-! #### 4x4 criteria -/

/-- Helper 3x3 principal minor of a 4x4 matrix `M` on indices `(i, j, k)`. -/
def minor3 {α : Type*} [CommRing α] (M : Matrix (Fin 4) (Fin 4) α) (i j k : Fin 4) : α :=
  M i i * (M j j * M k k - M j k * M k j) -
  M i j * (M j i * M k k - M j k * M k i) +
  M i k * (M j i * M k j - M j j * M k i)

/-- Helper 2x2 principal minor of a 4x4 matrix `M` on indices `(i, j)`. -/
def minor2 {α : Type*} [CommRing α] (M : Matrix (Fin 4) (Fin 4) α) (i j : Fin 4) : α :=
  M i i * M j j - M i j * M j i

/-- Exact determinant expansion of a 4x4 matrix along row 0. -/
lemma det_fin_four {α : Type*} [CommRing α] (M : Matrix (Fin 4) (Fin 4) α) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove, Fin.isValue]
  norm_num
  ring

def rh4C1 (J : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  let M := -J
  M 0 0 + M 1 1 + M 2 2 + M 3 3

def rh4C2 (J : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  let M := -J
  minor2 M 0 1 + minor2 M 0 2 + minor2 M 0 3 + minor2 M 1 2 + minor2 M 1 3 + minor2 M 2 3

def rh4C3 (J : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  let M := -J
  minor3 M 0 1 2 + minor3 M 0 1 3 + minor3 M 0 2 3 + minor3 M 1 2 3

def rh4C4 (J : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := J.det

lemma det_char_eq_quartic (J : Matrix (Fin 4) (Fin 4) ℝ) (μ : ℂ) :
    (μ • (1 : Matrix (Fin 4) (Fin 4) ℂ) - J.map Complex.ofReal).det =
      μ ^ 4 + (rh4C1 J : ℂ) * μ ^ 3 + (rh4C2 J : ℂ) * μ ^ 2 +
        (rh4C3 J : ℂ) * μ + (rh4C4 J : ℂ) := by
  rw [det_fin_four]
  simp only [rh4C1, rh4C2, rh4C3, rh4C4, det_fin_four, minor2, minor3, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, Matrix.neg_apply,
    smul_eq_mul, Fin.isValue]
  norm_num
  ring

/-- Exact 4x4 Routh-Hurwitz exponential stability theorem via a single SOS-style polynomial
    positivity identity (zero complex analysis required). -/
theorem routh_hurwitz_stable_4x4 (J : Matrix (Fin 4) (Fin 4) ℝ)
    (hc1 : 0 < rh4C1 J) (hc3 : 0 < rh4C3 J) (hc4 : 0 < rh4C4 J)
    (hH2 : 0 < rh4C1 J * rh4C2 J - rh4C3 J)
    (hH3 : 0 < rh4C3 J * (rh4C1 J * rh4C2 J - rh4C3 J) - (rh4C1 J) ^ 2 * rh4C4 J) :
    J.det ≠ 0 ∧
      ∀ μ : ℂ, (μ • (1 : Matrix (Fin 4) (Fin 4) ℂ) - J.map Complex.ofReal).det = 0 →
        μ.re < 0 := by
  refine ⟨by unfold rh4C4 at hc4; linarith, ?_⟩
  intro μ hμ
  rw [det_char_eq_quartic] at hμ
  have hre : (μ ^ 4 + (rh4C1 J : ℂ) * μ ^ 3 + (rh4C2 J : ℂ) * μ ^ 2 +
      (rh4C3 J : ℂ) * μ + (rh4C4 J : ℂ)).re = 0 := by rw [hμ]; simp
  have him : (μ ^ 4 + (rh4C1 J : ℂ) * μ ^ 3 + (rh4C2 J : ℂ) * μ ^ 2 +
      (rh4C3 J : ℂ) * μ + (rh4C4 J : ℂ)).im = 0 := by rw [hμ]; simp
  set u : ℝ := μ.re
  set v : ℝ := μ.im
  set c1 : ℝ := rh4C1 J
  set c2 : ℝ := rh4C2 J
  set c3 : ℝ := rh4C3 J
  set c4 : ℝ := rh4C4 J
  set H2 : ℝ := c1 * c2 - c3
  set H3 : ℝ := c3 * H2 - c1 ^ 2 * c4
  have hc2 : 0 < c2 := by nlinarith
  have hre' : u ^ 4 - 6 * u ^ 2 * v ^ 2 + v ^ 4 + c1 * (u ^ 3 - 3 * u * v ^ 2) +
      c2 * (u ^ 2 - v ^ 2) + c3 * u + c4 = 0 := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      pow_succ, pow_zero, Complex.one_re, Complex.one_im, Complex.mul_im] at hre
    linarith
  have him' : v * (4 * u ^ 3 - 4 * u * v ^ 2 + c1 * (3 * u ^ 2 - v ^ 2) + 2 * c2 * u + c3) = 0 := by
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      pow_succ, pow_zero, Complex.one_re, Complex.one_im] at him
    linarith
  by_contra hu
  push Not at hu
  rcases mul_eq_zero.mp him' with hv | hv2
  · rw [hv] at hre'
    have h1 : 0 ≤ u ^ 4 := by positivity
    have h2 : 0 ≤ c1 * u ^ 3 := by positivity
    have h3 : 0 ≤ c2 * u ^ 2 := by positivity
    have h4 : 0 ≤ c3 * u := by positivity
    linarith
  · set D : ℝ := 4 * u + c1
    set N : ℝ := 4 * u ^ 3 + 3 * c1 * u ^ 2 + 2 * c2 * u + c3
    have hDv2 : D * v ^ 2 = N := by dsimp [D, N]; linarith
    have hP0 : D ^ 2 * (u ^ 4 + c1 * u ^ 3 + c2 * u ^ 2 + c3 * u + c4) -
        D * N * (6 * u ^ 2 + 3 * c1 * u + c2) + N ^ 2 = 0 := by
      have hmul : D ^ 2 * (u ^ 4 - 6 * u ^ 2 * v ^ 2 + v ^ 4 + c1 * (u ^ 3 - 3 * u * v ^ 2) +
          c2 * (u ^ 2 - v ^ 2) + c3 * u + c4) = 0 := by rw [hre', mul_zero]
      have hsub : D ^ 2 * (u ^ 4 + c1 * u ^ 3 + c2 * u ^ 2 + c3 * u + c4) -
          D * N * (6 * u ^ 2 + 3 * c1 * u + c2) + N ^ 2 =
          D ^ 2 * (u ^ 4 - 6 * u ^ 2 * v ^ 2 + v ^ 4 + c1 * (u ^ 3 - 3 * u * v ^ 2) +
            c2 * (u ^ 2 - v ^ 2) + c3 * u + c4) +
          (N - D * v ^ 2) * (N + D * v ^ 2 - D * (6 * u ^ 2 + 3 * c1 * u + c2)) := by ring
      rw [hsub, hmul, hDv2, sub_self, zero_mul, add_zero]
    have hid : -c1 ^ 2 * (D ^ 2 * (u ^ 4 + c1 * u ^ 3 + c2 * u ^ 2 + c3 * u + c4) -
        D * N * (6 * u ^ 2 + 3 * c1 * u + c2) + N ^ 2) =
        64 * c1 ^ 2 * u ^ 6 + 96 * c1 ^ 3 * u ^ 5 + 16 * c1 * (2 * H2 + 3 * c1 ^ 3 + 2 * c3) * u ^ 4 +
        8 * c1 ^ 2 * (4 * H2 + c1 ^ 3 + 4 * c3) * u ^ 3 +
        4 * ((H2 - c3) ^ 2 + 4 * H3 + 2 * H2 * c1 ^ 3 + 3 * c1 ^ 3 * c3) * u ^ 2 +
        2 * c1 * ((H2 - c3) ^ 2 + 4 * H3 + c1 ^ 3 * c3) * u +
        c1 ^ 2 * H3 := by
      dsimp [D, N, H2, H3]
      ring
    rw [hP0, mul_zero] at hid
    have ht1 : 0 ≤ 64 * c1 ^ 2 * u ^ 6 := by positivity
    have ht2 : 0 ≤ 96 * c1 ^ 3 * u ^ 5 := by positivity
    have ht3 : 0 ≤ 16 * c1 * (2 * H2 + 3 * c1 ^ 3 + 2 * c3) * u ^ 4 := by positivity
    have ht4 : 0 ≤ 8 * c1 ^ 2 * (4 * H2 + c1 ^ 3 + 4 * c3) * u ^ 3 := by positivity
    have ht5 : 0 ≤ 4 * ((H2 - c3) ^ 2 + 4 * H3 + 2 * H2 * c1 ^ 3 + 3 * c1 ^ 3 * c3) * u ^ 2 := by
      positivity
    have ht6 : 0 ≤ 2 * c1 * ((H2 - c3) ^ 2 + 4 * H3 + c1 ^ 3 * c3) * u := by positivity
    have ht7 : 0 < c1 ^ 2 * H3 := by positivity
    linarith

/-- 4x4 instability criterion: if `det(J) < 0`, then `J` has a strictly positive real eigenvalue. -/
theorem unstable_4x4_of_det_neg (J : Matrix (Fin 4) (Fin 4) ℝ) (hdet : J.det < 0) :
    J.det ≠ 0 ∧
      ∃ μ : ℂ, (μ • (1 : Matrix (Fin 4) (Fin 4) ℂ) - J.map Complex.ofReal).det = 0 ∧
        0 < μ.re := by
  refine ⟨ne_of_lt hdet, ?_⟩
  let c1 := rh4C1 J; let c2 := rh4C2 J; let c3 := rh4C3 J; let c4 := rh4C4 J
  let p : ℝ → ℝ := fun r => r ^ 4 + c1 * r ^ 3 + c2 * r ^ 2 + c3 * r + c4
  have hp_cont : Continuous p := by fun_prop
  have hp0 : p 0 < 0 := by simp [p, c4, rh4C4]; linarith
  let R : ℝ := |c1| + |c2| + |c3| + |c4| + 1
  have hR_ge1 : 1 ≤ R := by
    dsimp [R]; linarith [abs_nonneg c1, abs_nonneg c2, abs_nonneg c3, abs_nonneg c4]
  have hpR : 0 < p R := by
    dsimp [p]
    have hR0 : 0 ≤ R := by linarith
    have h1 : -|c1| * R ^ 3 ≤ c1 * R ^ 3 := by
      have := neg_abs_le c1; exact mul_le_mul_of_nonneg_right this (by positivity)
    have h2 : -|c2| * R ^ 2 ≤ c2 * R ^ 2 := by
      have := neg_abs_le c2; exact mul_le_mul_of_nonneg_right this (by positivity)
    have h3 : -|c3| * R ≤ c3 * R := by
      have := neg_abs_le c3; exact mul_le_mul_of_nonneg_right this hR0
    have h4 : -|c4| ≤ c4 := neg_abs_le c4
    have hR2 : R ≤ R ^ 2 := by nlinarith
    have hR3 : R ^ 2 ≤ R ^ 3 := by nlinarith
    have hR3_1 : 1 ≤ R ^ 3 := by nlinarith
    have hR3_R : R ≤ R ^ 3 := le_trans hR2 hR3
    have hsum : (|c1| + |c2| + |c3| + |c4|) * R ^ 3 =
        |c1| * R ^ 3 + |c2| * R ^ 3 + |c3| * R ^ 3 + |c4| * R ^ 3 := by ring
    have hb2 : |c2| * R ^ 2 ≤ |c2| * R ^ 3 := mul_le_mul_of_nonneg_left hR3 (abs_nonneg c2)
    have hb3 : |c3| * R ≤ |c3| * R ^ 3 := mul_le_mul_of_nonneg_left hR3_R (abs_nonneg c3)
    have hb4 : |c4| ≤ |c4| * R ^ 3 := by
      simpa using mul_le_mul_of_nonneg_left hR3_1 (abs_nonneg c4)
    have hR4 : R ^ 4 = (|c1| + |c2| + |c3| + |c4| + 1) * R ^ 3 := by dsimp [R]; ring
    nlinarith
  rcases intermediate_value_Icc (by linarith : (0 : ℝ) ≤ R) hp_cont.continuousOn
      ⟨le_of_lt hp0, le_of_lt hpR⟩ with ⟨r, ⟨hr0, _⟩, hpr⟩
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 (fun h => by rw [← h] at hpr; linarith)
  refine ⟨(r : ℂ), ?_, by simpa using hr_pos⟩
  rw [det_char_eq_quartic]
  have hcast : ((p r : ℝ) : ℂ) = 0 := by rw [hpr]; simp
  simpa [p, c1, c2, c3, c4] using hcast

/-! ### 4. Proven 2D `l_infinity`-Krawczyk Existence Theorem -/

/-- Closed `l_infinity` box `[uc - δ, uc + δ] × [vc - δ, vc + δ]` in `ℝ × ℝ`. -/
def box2D (uc vc δ : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1 - uc| ≤ δ ∧ |p.2 - vc| ≤ δ}

lemma box2D_eq_closedBall (uc vc δ : ℝ) :
    box2D uc vc δ = Metric.closedBall (uc, vc) δ := by
  ext ⟨u, v⟩
  simp [box2D, Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq]

/-- 2D `l_infinity`-Krawczyk theorem: if `F = (f1, f2)` is differentiable on the closed box
    `box2D uc vc δ`, the preconditioned Jacobian defect `‖I - B J(p)‖_∞ ≤ q < 1` uniformly on
    the box, `det B ≠ 0`, and `‖B F(uc, vc)‖_∞ + q δ ≤ δ`, then `F` has a zero inside the box. -/
theorem krawczyk_2d_exists
    {f1 f2 : ℝ × ℝ → ℝ}
    {j11 j12 j21 j22 : ℝ × ℝ → ℝ}
    {uc vc δ b11 b12 b21 b22 q : ℝ}
    (hδ : 0 < δ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hdetB : b11 * b22 - b12 * b21 ≠ 0)
    (hderiv : ∀ p ∈ box2D uc vc δ, ∀ d : ℝ × ℝ,
      HasDerivAt (fun t : ℝ => f1 (p.1 + t * d.1, p.2 + t * d.2))
        (j11 p * d.1 + j12 p * d.2) 0 ∧
      HasDerivAt (fun t : ℝ => f2 (p.1 + t * d.1, p.2 + t * d.2))
        (j21 p * d.1 + j22 p * d.2) 0)
    (hcontr : ∀ p ∈ box2D uc vc δ,
      |1 - (b11 * j11 p + b12 * j21 p)| + |b11 * j12 p + b12 * j22 p| ≤ q ∧
      |b21 * j11 p + b22 * j21 p| + |1 - (b21 * j12 p + b22 * j22 p)| ≤ q)
    (hstep0 :
      |b11 * f1 (uc, vc) + b12 * f2 (uc, vc)| + q * δ ≤ δ ∧
      |b21 * f1 (uc, vc) + b22 * f2 (uc, vc)| + q * δ ≤ δ) :
    ∃ p ∈ box2D uc vc δ, f1 p = 0 ∧ f2 p = 0 := by
  let S := box2D uc vc δ
  let G : ℝ × ℝ → ℝ × ℝ := fun p =>
    (p.1 - (b11 * f1 p + b12 * f2 p), p.2 - (b21 * f1 p + b22 * f2 p))
  have hS_conv : ∀ p ∈ S, ∀ p' ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (p.1 + t * (p'.1 - p.1), p.2 + t * (p'.2 - p.2)) ∈ S := by
    intro p hp p' hp' t ⟨ht0, ht1⟩
    have h1 : |p.1 + t * (p'.1 - p.1) - uc| ≤ δ := by
      have eq1 : p.1 + t * (p'.1 - p.1) - uc = (1 - t) * (p.1 - uc) + t * (p'.1 - uc) := by ring
      rw [eq1]
      calc |(1 - t) * (p.1 - uc) + t * (p'.1 - uc)|
          ≤ |(1 - t) * (p.1 - uc)| + |t * (p'.1 - uc)| := abs_add_le _ _
        _ = (1 - t) * |p.1 - uc| + t * |p'.1 - uc| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
        _ ≤ (1 - t) * δ + t * δ := by nlinarith [hp.1, hp'.1]
        _ = δ := by ring
    have h2 : |p.2 + t * (p'.2 - p.2) - vc| ≤ δ := by
      have eq2 : p.2 + t * (p'.2 - p.2) - vc = (1 - t) * (p.2 - vc) + t * (p'.2 - vc) := by ring
      rw [eq2]
      calc |(1 - t) * (p.2 - vc) + t * (p'.2 - vc)|
          ≤ |(1 - t) * (p.2 - vc)| + |t * (p'.2 - vc)| := abs_add_le _ _
        _ = (1 - t) * |p.2 - vc| + t * |p'.2 - vc| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
        _ ≤ (1 - t) * δ + t * δ := by nlinarith [hp.2, hp'.2]
        _ = δ := by ring
    exact ⟨h1, h2⟩
  have hLip : ∀ p ∈ S, ∀ p' ∈ S, dist (G p') (G p) ≤ q * dist p' p := by
    intro p hp p' hp'
    set d : ℝ × ℝ := (p'.1 - p.1, p'.2 - p.2)
    let γ : ℝ → ℝ × ℝ := fun t => (p.1 + t * d.1, p.2 + t * d.2)
    have hγ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s => f1 (γ s)) (j11 (γ t) * d.1 + j12 (γ t) * d.2) t ∧
        HasDerivAt (fun s => f2 (γ s)) (j21 (γ t) * d.1 + j22 (γ t) * d.2) t := by
      intro t ht
      have hmem := hS_conv p hp p' hp' t ht
      have ⟨hd1, hd2⟩ := hderiv (γ t) hmem d
      have hshift : ∀ s : ℝ, (γ t).1 + (s - t) * d.1 = (γ s).1 ∧
          (γ t).2 + (s - t) * d.2 = (γ s).2 := by
        intro s; simp [γ]; constructor <;> ring
      have hsub : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
      have hd1' : HasDerivAt (fun u : ℝ => f1 ((γ t).1 + u * d.1, (γ t).2 + u * d.2))
          (j11 (γ t) * d.1 + j12 (γ t) * d.2) (t - t) := by
        rw [sub_self]; exact hd1
      have hd2' : HasDerivAt (fun u : ℝ => f2 ((γ t).1 + u * d.1, (γ t).2 + u * d.2))
          (j21 (γ t) * d.1 + j22 (γ t) * d.2) (t - t) := by
        rw [sub_self]; exact hd2
      have hc1 : HasDerivAt (fun s : ℝ => f1 ((γ t).1 + (s - t) * d.1, (γ t).2 + (s - t) * d.2))
          (j11 (γ t) * d.1 + j12 (γ t) * d.2) t := by
        simpa [Function.comp_def] using HasDerivAt.comp (h := fun s : ℝ => s - t) t hd1' hsub
      have hc2 : HasDerivAt (fun s : ℝ => f2 ((γ t).1 + (s - t) * d.1, (γ t).2 + (s - t) * d.2))
          (j21 (γ t) * d.1 + j22 (γ t) * d.2) t := by
        simpa [Function.comp_def] using HasDerivAt.comp (h := fun s : ℝ => s - t) t hd2' hsub
      refine ⟨?_, ?_⟩
      · convert hc1 using 1; ext s; rw [(hshift s).1, (hshift s).2]
      · convert hc2 using 1; ext s; rw [(hshift s).1, (hshift s).2]
    let g1 : ℝ → ℝ := fun t => (G (γ t)).1
    let g2 : ℝ → ℝ := fun t => (G (γ t)).2
    have hg1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g1
        ((1 - (b11 * j11 (γ t) + b12 * j21 (γ t))) * d.1 -
          (b11 * j12 (γ t) + b12 * j22 (γ t)) * d.2) t := by
      intro t ht
      have ⟨hd1, hd2⟩ := hγ_deriv t ht
      have hlin : HasDerivAt (fun s => p.1 + s * d.1) d.1 t := by
        simpa using ((hasDerivAt_id t).mul_const d.1).const_add p.1
      have hcomb := hlin.sub ((hd1.const_mul b11).add (hd2.const_mul b12))
      convert hcomb using 1; ring
    have hg2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g2
        (-(b21 * j11 (γ t) + b22 * j21 (γ t)) * d.1 +
          (1 - (b21 * j12 (γ t) + b22 * j22 (γ t))) * d.2) t := by
      intro t ht
      have ⟨hd1, hd2⟩ := hγ_deriv t ht
      have hlin : HasDerivAt (fun s => p.2 + s * d.2) d.2 t := by
        simpa using ((hasDerivAt_id t).mul_const d.2).const_add p.2
      have hcomb := hlin.sub ((hd1.const_mul b21).add (hd2.const_mul b22))
      convert hcomb using 1; ring
    have hM1 : |g1 1 - g1 0| ≤ q * dist p' p := by
      have hmvt := exists_hasDerivAt_eq_slope g1
        (fun t => (1 - (b11 * j11 (γ t) + b12 * j21 (γ t))) * d.1 -
          (b11 * j12 (γ t) + b12 * j22 (γ t)) * d.2)
        (by norm_num : (0 : ℝ) < 1)
        (fun t ht => (hg1 t ht).continuousAt.continuousWithinAt)
        (fun t ht => hg1 t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
      rcases hmvt with ⟨c, ⟨hc0, hc1⟩, hslope⟩
      have hmem := hS_conv p hp p' hp' c ⟨le_of_lt hc0, le_of_lt hc1⟩
      have hq := (hcontr (γ c) hmem).1
      have hdiff : g1 1 - g1 0 = (1 - (b11 * j11 (γ c) + b12 * j21 (γ c))) * d.1 -
          (b11 * j12 (γ c) + b12 * j22 (γ c)) * d.2 := by
        simpa using hslope.symm
      rw [hdiff]
      have hd1_le : |d.1| ≤ dist p' p := by
        simp [d, Prod.dist_eq, Real.dist_eq]
      have hd2_le : |d.2| ≤ dist p' p := by
        simp [d, Prod.dist_eq, Real.dist_eq]
      calc |(1 - (b11 * j11 (γ c) + b12 * j21 (γ c))) * d.1 -
            (b11 * j12 (γ c) + b12 * j22 (γ c)) * d.2|
          ≤ |(1 - (b11 * j11 (γ c) + b12 * j21 (γ c))) * d.1| +
            |(b11 * j12 (γ c) + b12 * j22 (γ c)) * d.2| := abs_sub _ _
        _ = |1 - (b11 * j11 (γ c) + b12 * j21 (γ c))| * |d.1| +
            |b11 * j12 (γ c) + b12 * j22 (γ c)| * |d.2| := by rw [abs_mul, abs_mul]
        _ ≤ |1 - (b11 * j11 (γ c) + b12 * j21 (γ c))| * dist p' p +
            |b11 * j12 (γ c) + b12 * j22 (γ c)| * dist p' p := by
            gcongr
        _ = (|1 - (b11 * j11 (γ c) + b12 * j21 (γ c))| +
            |b11 * j12 (γ c) + b12 * j22 (γ c)|) * dist p' p := by ring
        _ ≤ q * dist p' p := by gcongr
    have hM2 : |g2 1 - g2 0| ≤ q * dist p' p := by
      have hmvt := exists_hasDerivAt_eq_slope g2
        (fun t => -(b21 * j11 (γ t) + b22 * j21 (γ t)) * d.1 +
          (1 - (b21 * j12 (γ t) + b22 * j22 (γ t))) * d.2)
        (by norm_num : (0 : ℝ) < 1)
        (fun t ht => (hg2 t ht).continuousAt.continuousWithinAt)
        (fun t ht => hg2 t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
      rcases hmvt with ⟨c, ⟨hc0, hc1⟩, hslope⟩
      have hmem := hS_conv p hp p' hp' c ⟨le_of_lt hc0, le_of_lt hc1⟩
      have hq := (hcontr (γ c) hmem).2
      have hdiff : g2 1 - g2 0 = -(b21 * j11 (γ c) + b22 * j21 (γ c)) * d.1 +
          (1 - (b21 * j12 (γ c) + b22 * j22 (γ c))) * d.2 := by
        simpa using hslope.symm
      rw [hdiff]
      have hd1_le : |d.1| ≤ dist p' p := by
        simp [d, Prod.dist_eq, Real.dist_eq]
      have hd2_le : |d.2| ≤ dist p' p := by
        simp [d, Prod.dist_eq, Real.dist_eq]
      calc |-(b21 * j11 (γ c) + b22 * j21 (γ c)) * d.1 +
            (1 - (b21 * j12 (γ c) + b22 * j22 (γ c))) * d.2|
          ≤ |-(b21 * j11 (γ c) + b22 * j21 (γ c)) * d.1| +
            |(1 - (b21 * j12 (γ c) + b22 * j22 (γ c))) * d.2| := abs_add_le _ _
        _ = |b21 * j11 (γ c) + b22 * j21 (γ c)| * |d.1| +
            |1 - (b21 * j12 (γ c) + b22 * j22 (γ c))| * |d.2| := by
            rw [abs_mul, abs_neg, abs_mul]
        _ ≤ |b21 * j11 (γ c) + b22 * j21 (γ c)| * dist p' p +
            |1 - (b21 * j12 (γ c) + b22 * j22 (γ c))| * dist p' p := by
            gcongr
        _ = (|b21 * j11 (γ c) + b22 * j21 (γ c)| +
            |1 - (b21 * j12 (γ c) + b22 * j22 (γ c))|) * dist p' p := by ring
        _ ≤ q * dist p' p := by gcongr
    have hγ0 : γ 0 = p := by simp [γ]
    have hγ1 : γ 1 = p' := by simp [γ, d]
    rw [Prod.dist_eq]
    simpa [g1, g2, hγ0, hγ1, Real.dist_eq] using max_le hM1 hM2
  -- G maps S into S:
  have hc_mem : (uc, vc) ∈ S := by simp [S, box2D, le_of_lt hδ]
  have hGc_dist : dist (G (uc, vc)) (uc, vc) + q * δ ≤ δ := by
    have hmax : dist (G (uc, vc)) (uc, vc) ≤ δ - q * δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [G, sub_sub_cancel_left, abs_neg]
      exact max_le (by linarith [hstep0.1]) (by linarith [hstep0.2])
    linarith
  have hG_maps : ∀ p ∈ S, G p ∈ S := by
    intro p hp
    have hpS : p ∈ S := hp
    rw [show S = Metric.closedBall (uc, vc) δ from box2D_eq_closedBall uc vc δ] at hp ⊢
    rw [Metric.mem_closedBall] at hp ⊢
    calc dist (G p) (uc, vc)
        ≤ dist (G p) (G (uc, vc)) + dist (G (uc, vc)) (uc, vc) := dist_triangle _ _ _
      _ ≤ q * dist p (uc, vc) + dist (G (uc, vc)) (uc, vc) := by
          linarith [hLip (uc, vc) hc_mem p hpS]
      _ ≤ q * δ + dist (G (uc, vc)) (uc, vc) := by gcongr
      _ ≤ δ := by linarith
  -- Iterate G from c = (uc, vc):
  let seq : ℕ → ℝ × ℝ := fun n => G^[n] (uc, vc)
  have hseq_mem : ∀ n, seq n ∈ S := by
    intro n
    induction n with
    | zero => exact hc_mem
    | succ k ih => simpa [seq, Function.iterate_succ_apply'] using hG_maps (seq k) ih
  have hseq_step : ∀ n, dist (seq n) (seq (n + 1)) ≤ dist (seq 0) (seq 1) * q ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have h1 : seq (k + 1) = G (seq k) := Function.iterate_succ_apply' G k (uc, vc)
      have h2 : seq (k + 2) = G (seq (k + 1)) := Function.iterate_succ_apply' G (k + 1) (uc, vc)
      calc dist (seq (k + 1)) (seq (k + 2))
          = dist (G (seq (k + 1))) (G (seq k)) := by rw [h2, dist_comm]; congr 1
        _ ≤ q * dist (seq (k + 1)) (seq k) := hLip (seq k) (hseq_mem k) (seq (k + 1)) (hseq_mem (k + 1))
        _ = q * dist (seq k) (seq (k + 1)) := by rw [dist_comm]
        _ ≤ q * (dist (seq 0) (seq 1) * q ^ k) := mul_le_mul_of_nonneg_left ih hq0
        _ = dist (seq 0) (seq 1) * q ^ (k + 1) := by ring
  have hcauchy : CauchySeq seq :=
    cauchySeq_of_le_geometric q (dist (seq 0) (seq 1)) hq1 hseq_step
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨p, hp⟩
  have hS_closed : IsClosed S := by
    rw [show S = Metric.closedBall (uc, vc) δ from box2D_eq_closedBall uc vc δ]
    exact Metric.isClosed_closedBall
  have hp_mem : p ∈ S := hS_closed.mem_of_tendsto hp (Filter.Eventually.of_forall hseq_mem)
  have hGp_tend : Filter.Tendsto (fun n => G (seq n)) Filter.atTop (nhds (G p)) := by
    rw [Metric.tendsto_atTop] at hp ⊢
    intro ε hε
    rcases hp ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    calc dist (G (seq n)) (G p)
        ≤ q * dist (seq n) p := hLip p hp_mem (seq n) (hseq_mem n)
      _ ≤ 1 * dist (seq n) p := mul_le_mul_of_nonneg_right (le_of_lt hq1) dist_nonneg
      _ = dist (seq n) p := one_mul _
      _ < ε := hN n hn
  have hshift_tend : Filter.Tendsto (fun n => G (seq n)) Filter.atTop (nhds p) := by
    have h := hp.comp (Filter.tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, seq, Function.iterate_succ_apply'] using h
  have hfix : G p = p := tendsto_nhds_unique hGp_tend hshift_tend
  have hBf1 : b11 * f1 p + b12 * f2 p = 0 := by
    have h1 := congrArg Prod.fst hfix
    dsimp [G] at h1
    linarith
  have hBf2 : b21 * f1 p + b22 * f2 p = 0 := by
    have h2 := congrArg Prod.snd hfix
    dsimp [G] at h2
    linarith
  have hf1 : f1 p = 0 := by
    have h : (b11 * b22 - b12 * b21) * f1 p = 0 := by linear_combination b22 * hBf1 - b12 * hBf2
    exact (mul_eq_zero.mp h).resolve_left hdetB
  have hf2 : f2 p = 0 := by
    have h : (b11 * b22 - b12 * b21) * f2 p = 0 := by linear_combination -b21 * hBf1 + b11 * hBf2
    exact (mul_eq_zero.mp h).resolve_left hdetB
  exact ⟨p, hp_mem, hf1, hf2⟩

end CRNTNonMass
