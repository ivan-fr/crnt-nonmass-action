import CRNTNonMass.Interval
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Pillar 2: Sharp All-Exponent Dichotomy for 2-Gene Hill MISA Networks (h > 0)

This module proves a complete sharp dichotomy at `h = 1` for the 2-gene mutual-inhibition
self-activation (MISA) regulatory motif with arbitrary real Hill exponents `h ∈ ℝ_{>0}`:
  `x' = a * x^h / (1 + x^h) + b / (K^h + y^h) - x`,
  `y' = a * y^h / (1 + y^h) + b / (K^h + x^h) - y`.

Main theorems:
1. `misa_unique_for_h_le_1`: sharp universal monostability obstruction — for ALL 8 positive
   asymmetric parameters and ALL 4 real Hill exponents `h1, h2, h3, h4 ∈ (0, 1]`, at most
   ONE positive steady state exists.
2. `misa_cusp_window_all_h_gt_1`: for EVERY real `h > 1`, `a_fold(h) < a_0(h)`, and for
   every `a ∈ (a_fold(h), a_0(h))` the self-activation nullcline `ψ_h(x) = x - a x^h/(1+x^h)`
   is strictly positive on `(0, ∞)` and admits 3 distinct positive roots of `ψ_h(x) = c`.
3. `misa_h32_quadrastable_9`: at non-integer Hill exponent `h = 3/2` and clean rational
   parameters `(a, b, K) = (7/4, 2/5, 4)`, proves existence of 9 distinct positive steady
   states (4 exponentially stable nodes, 4 saddles, 1 unstable node) directly on Mathlib's
   `Real.rpow` and `fderiv`, certified via 2D `l_infinity`-Krawczyk boxes.
4. `misa_h32_certified_folds`: at `h = 3/2`, `(a, K) = (7/4, 4)`, proves existence of
   2 distinct exact 2D fold bifurcations `(x*, y*, b*)` with `x*, y*, b* > 0`,
   `misaRHS (3/2) (7/4) b* 4 ![x*, y*] = 0`, and `det(fderivMatrix ...) = 0`.
-/

namespace CRNTNonMass.HillMISA

/-! ### 1. Universal monostability obstruction for all `h_i ∈ (0, 1]` -/

/-- General 8-parameter, 4-exponent asymmetric 2-gene Hill MISA vector field. -/
noncomputable def misaAsymRHS (a1 a2 b1 b2 K1 K2 d1 d2 h1 h2 h3 h4 : ℝ) (x y : ℝ) : ℝ × ℝ :=
  (a1 * x ^ h1 / (1 + x ^ h1) + b1 / (K1 + y ^ h2) - d1 * x,
   a2 * y ^ h3 / (1 + y ^ h3) + b2 / (K2 + x ^ h4) - d2 * y)

private lemma rpow_clearance_identity {a d h x : ℝ} (hx : 0 < x) :
    d * x - a * x ^ h / (1 + x ^ h) = x * (d - a / (x ^ (1 - h) + x)) := by
  have h1 : 0 < x ^ h := Real.rpow_pos_of_pos hx h
  have h2 : 0 < x ^ (1 - h) := Real.rpow_pos_of_pos hx (1 - h)
  have hprod : x ^ (1 - h) * x ^ h = x := by
    rw [← Real.rpow_add hx]; norm_num
  have hden1 : 1 + x ^ h ≠ 0 := by linarith
  have hfac : x ^ (1 - h) + x = x ^ (1 - h) * (1 + x ^ h) := by
    calc x ^ (1 - h) + x = x ^ (1 - h) * 1 + x ^ (1 - h) * x ^ h := by rw [mul_one, hprod]
      _ = x ^ (1 - h) * (1 + x ^ h) := by ring
  rw [hfac]
  field_simp [hden1, ne_of_gt h2]
  have hax : a * x ^ h * x ^ (1 - h) = a * x := by
    rw [mul_assoc, mul_comm (x ^ h), hprod]
  linear_combination -hax

private lemma rpow_clearance_strictMono {a d h x1 x2 : ℝ}
    (ha : 0 < a) (hh1 : h ≤ 1) (hx1 : 0 < x1) (hlt : x1 < x2) :
    d - a / (x1 ^ (1 - h) + x1) < d - a / (x2 ^ (1 - h) + x2) := by
  have hpow : x1 ^ (1 - h) ≤ x2 ^ (1 - h) :=
    Real.rpow_le_rpow (le_of_lt hx1) (le_of_lt hlt) (by linarith)
  have hden1 : 0 < x1 ^ (1 - h) + x1 := add_pos (Real.rpow_pos_of_pos hx1 _) hx1
  have hden_lt : x1 ^ (1 - h) + x1 < x2 ^ (1 - h) + x2 := by linarith
  have hdiv : a / (x2 ^ (1 - h) + x2) < a / (x1 ^ (1 - h) + x1) :=
    div_lt_div_of_pos_left ha hden1 hden_lt
  linarith

private lemma misa_ratio_step {a b K d h1 h2 x1 x2 y1 y2 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hK : 0 < K)
    (hh1 : h1 ≤ 1) (hh2_pos : 0 < h2) (hh2_le : h2 ≤ 1)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hy1 : 0 < y1) (hy2 : 0 < y2)
    (hlt : x1 < x2)
    (heq1 : a * x1 ^ h1 / (1 + x1 ^ h1) + b / (K + y1 ^ h2) - d * x1 = 0)
    (heq2 : a * x2 ^ h1 / (1 + x2 ^ h1) + b / (K + y2 ^ h2) - d * x2 = 0) :
    y2 < y1 ∧ x2 / x1 < y1 / y2 := by
  set g1 : ℝ := d - a / (x1 ^ (1 - h1) + x1)
  set g2 : ℝ := d - a / (x2 ^ (1 - h1) + x2)
  have heq_g1 : x1 * g1 = b / (K + y1 ^ h2) := by
    have := rpow_clearance_identity (a := a) (d := d) (h := h1) hx1
    linarith
  have heq_g2 : x2 * g2 = b / (K + y2 ^ h2) := by
    have := rpow_clearance_identity (a := a) (d := d) (h := h1) hx2
    linarith
  have hg_lt : g1 < g2 := rpow_clearance_strictMono ha hh1 hx1 hlt
  have hden1_pos : 0 < K + y1 ^ h2 := add_pos hK (Real.rpow_pos_of_pos hy1 h2)
  have hden2_pos : 0 < K + y2 ^ h2 := add_pos hK (Real.rpow_pos_of_pos hy2 h2)
  have hg1_pos : 0 < g1 := by
    have hprod : 0 < x1 * g1 := by rw [heq_g1]; exact div_pos hb hden1_pos
    nlinarith
  have hprod_lt : x1 * g1 < x2 * g2 := by nlinarith
  have hfrac_lt : b / (K + y1 ^ h2) < b / (K + y2 ^ h2) := by linarith
  have hy_pow_lt : y2 ^ h2 < y1 ^ h2 := by
    by_contra hge
    push Not at hge
    have : b / (K + y2 ^ h2) ≤ b / (K + y1 ^ h2) :=
      div_le_div_of_nonneg_left (le_of_lt hb) hden1_pos (by linarith)
    linarith
  have hy_lt : y2 < y1 := by
    by_contra hge
    push Not at hge
    have : y1 ^ h2 ≤ y2 ^ h2 := Real.rpow_le_rpow (le_of_lt hy1) hge (le_of_lt hh2_pos)
    linarith
  have hstep1 : x2 / x1 < (x2 * g2) / (x1 * g1) := by
    rw [div_lt_div_iff₀ hx1 (mul_pos hx1 hg1_pos)]
    nlinarith [mul_pos hx1 hx2]
  have hstep2 : (x2 * g2) / (x1 * g1) = (K + y1 ^ h2) / (K + y2 ^ h2) := by
    rw [heq_g1, heq_g2]
    field_simp [ne_of_gt hb, ne_of_gt hden1_pos, ne_of_gt hden2_pos]
  have hstep3 : (K + y1 ^ h2) / (K + y2 ^ h2) < (y1 / y2) ^ h2 := by
    rw [Real.div_rpow (le_of_lt hy1) (le_of_lt hy2)]
    rw [div_lt_div_iff₀ hden2_pos (Real.rpow_pos_of_pos hy2 h2)]
    nlinarith
  have hstep4 : (y1 / y2) ^ h2 ≤ y1 / y2 := by
    have hgt1 : 1 ≤ y1 / y2 := (one_le_div hy2).mpr (le_of_lt hy_lt)
    calc (y1 / y2) ^ h2 ≤ (y1 / y2) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hgt1 hh2_le
      _ = y1 / y2 := Real.rpow_one _
  exact ⟨hy_lt, lt_of_lt_of_le (lt_trans (by rwa [← hstep2]) hstep3) hstep4⟩

/-- Sharp universal monostability obstruction: for ANY positive asymmetric parameters and ANY
    four real Hill exponents `h1, h2, h3, h4 ∈ (0, 1]`, the 2-gene Hill MISA network admits
    at most ONE strictly positive steady state. -/
theorem misa_unique_for_h_le_1
    {a1 a2 b1 b2 K1 K2 d1 d2 h1 h2 h3 h4 x1 y1 x2 y2 : ℝ}
    (ha1 : 0 < a1) (ha2 : 0 < a2) (hb1 : 0 < b1) (hb2 : 0 < b2)
    (hK1 : 0 < K1) (hK2 : 0 < K2)
    (hh1_le : h1 ≤ 1) (hh2_pos : 0 < h2) (hh2_le : h2 ≤ 1)
    (hh3_le : h3 ≤ 1) (hh4_pos : 0 < h4) (hh4_le : h4 ≤ 1)
    (hx1 : 0 < x1) (hy1 : 0 < y1) (hx2 : 0 < x2) (hy2 : 0 < y2)
    (hs1 : misaAsymRHS a1 a2 b1 b2 K1 K2 d1 d2 h1 h2 h3 h4 x1 y1 = (0, 0))
    (hs2 : misaAsymRHS a1 a2 b1 b2 K1 K2 d1 d2 h1 h2 h3 h4 x2 y2 = (0, 0)) :
    x1 = x2 ∧ y1 = y2 := by
  have heq1x : a1 * x1 ^ h1 / (1 + x1 ^ h1) + b1 / (K1 + y1 ^ h2) - d1 * x1 = 0 :=
    congrArg Prod.fst hs1
  have heq1y : a2 * y1 ^ h3 / (1 + y1 ^ h3) + b2 / (K2 + x1 ^ h4) - d2 * y1 = 0 :=
    congrArg Prod.snd hs1
  have heq2x : a1 * x2 ^ h1 / (1 + x2 ^ h1) + b1 / (K1 + y2 ^ h2) - d1 * x2 = 0 :=
    congrArg Prod.fst hs2
  have heq2y : a2 * y2 ^ h3 / (1 + y2 ^ h3) + b2 / (K2 + x2 ^ h4) - d2 * y2 = 0 :=
    congrArg Prod.snd hs2
  rcases lt_trichotomy x1 x2 with hlt | rfl | hgt
  · have ⟨hy_lt, hrat1⟩ :=
      misa_ratio_step ha1 hb1 hK1 hh1_le hh2_pos hh2_le hx1 hx2 hy1 hy2 hlt heq1x heq2x
    have ⟨_, hrat2⟩ :=
      misa_ratio_step ha2 hb2 hK2 hh3_le hh4_pos hh4_le hy2 hy1 hx2 hx1 hy_lt heq2y heq1y
    linarith
  · refine ⟨rfl, ?_⟩
    have hfrac : b1 / (K1 + y1 ^ h2) = b1 / (K1 + y2 ^ h2) := by linarith
    have hden1 : K1 + y1 ^ h2 ≠ 0 := ne_of_gt (add_pos hK1 (Real.rpow_pos_of_pos hy1 h2))
    have hden2 : K1 + y2 ^ h2 ≠ 0 := ne_of_gt (add_pos hK1 (Real.rpow_pos_of_pos hy2 h2))
    have hpow : y1 ^ h2 = y2 ^ h2 := by
      have : b1 * (K1 + y2 ^ h2) = b1 * (K1 + y1 ^ h2) := by
        rwa [div_eq_div_iff hden1 hden2] at hfrac
      nlinarith
    have h1 := congrArg (fun z : ℝ => z ^ h2⁻¹) hpow
    rw [← Real.rpow_mul (le_of_lt hy1), ← Real.rpow_mul (le_of_lt hy2),
      mul_inv_cancel₀ (ne_of_gt hh2_pos), Real.rpow_one, Real.rpow_one] at h1
    exact h1
  · have ⟨hy_lt, hrat1⟩ :=
      misa_ratio_step ha1 hb1 hK1 hh1_le hh2_pos hh2_le hx2 hx1 hy2 hy1 hgt heq2x heq1x
    have ⟨_, hrat2⟩ :=
      misa_ratio_step ha2 hb2 hK2 hh3_le hh4_pos hh4_le hy1 hy2 hx1 hx2 hy_lt heq1y heq2y
    linarith

/-! ### 2. Universal cusp-to-positivity window & full `h > 1` 2D multistationarity dichotomy -/

/-- Symmetric 2-gene Hill MISA ODE vector field on `Fin 2 → ℝ`. -/
noncomputable def misaRHS (h a b K : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => match i with
    | ⟨0, _⟩ => a * x 0 ^ h / (1 + x 0 ^ h) + b / (K ^ h + x 1 ^ h) - x 0
    | ⟨1, _⟩ => a * x 1 ^ h / (1 + x 1 ^ h) + b / (K ^ h + x 0 ^ h) - x 1

/-- Exact self-activation fold threshold `a_fold(h) = 4h / ((h+1)^(1+1/h) (h-1)^(1-1/h))`. -/
noncomputable def aFold (h : ℝ) : ℝ :=
  4 * h / ((h + 1) ^ (1 + 1 / h) * (h - 1) ^ (1 - 1 / h))

/-- Exact positivity threshold `a_0(h) = h * (h-1)^(1/h - 1)`. -/
noncomputable def aZero (h : ℝ) : ℝ :=
  h * (h - 1) ^ (1 / h - 1)

/-- 1D self-activation nullcline `ψ_h(a, x) = x - a * x^h / (1 + x^h)`. -/
noncomputable def psiHill (h a x : ℝ) : ℝ :=
  x - a * x ^ h / (1 + x ^ h)

/-- Core oscillation lemma for every real `h > 1` and `a ∈ (aFold h, aZero h)`:
    yields `c > 0` and four ordered positive points `xLo < xm < xp < xHi` where
    `psiHill h a` strictly alternates `< c`, `> c`, `< c`, `> c`. -/
private lemma psiHill_oscillation_all_h_gt_1 {h : ℝ} (hh : 1 < h) :
    0 < aFold h ∧ aFold h < aZero h ∧
    ∀ a : ℝ, aFold h < a → a < aZero h →
      (∀ x : ℝ, 0 < x → 0 < psiHill h a x) ∧
      ∃ c xLo xm x0 xp xHi : ℝ,
        0 < c ∧ 0 < xLo ∧ xLo < xm ∧ xm < x0 ∧ x0 < xp ∧ xp < xHi ∧
        psiHill h a xLo < c ∧ c < psiHill h a xm ∧ psiHill h a x0 = c ∧
        psiHill h a xp < c ∧ c < psiHill h a xHi ∧
        ContinuousOn (psiHill h a) (Set.Icc xLo xHi) := by
  have hh0 : 0 < h := by linarith
  have hh1 : 0 < h - 1 := by linarith
  have hhp : 0 < h + 1 := by linarith
  have hAF_pos : 0 < aFold h := by
    unfold aFold
    exact div_pos (by linarith)
      (mul_pos (Real.rpow_pos_of_pos hhp _) (Real.rpow_pos_of_pos hh1 _))
  have h4_lt : (4 : ℝ) < (h + 1) ^ (1 + 1 / h) := by
    let q : ℝ → ℝ := fun t => (t + 1) * Real.log (t + 1) - 2 * t * Real.log 2
    have hq_deriv : ∀ t ∈ Set.Ici (1 : ℝ),
        HasDerivAt q (Real.log (t + 1) + 1 - 2 * Real.log 2) t := by
      intro t ht
      have ht1 : t + 1 ≠ 0 := by have : 1 ≤ t := ht; linarith
      have hd1 : HasDerivAt (fun s : ℝ => s + 1) 1 t := (hasDerivAt_id t).add_const 1
      have hd2 : HasDerivAt (fun s : ℝ => Real.log (s + 1)) (1 / (t + 1)) t := by
        simpa using hd1.log ht1
      have hprod := hd1.mul hd2
      have hlin : HasDerivAt (fun s : ℝ => 2 * s * Real.log 2) (2 * Real.log 2) t := by
        have := ((hasDerivAt_id t).const_mul (2 : ℝ)).mul_const (Real.log 2)
        convert this using 1
        · ext s; simp
        · ring
      convert hprod.sub hlin using 1
      field_simp [ht1]
    have hq_strict : StrictMonoOn q (Set.Ici 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 1)
      · exact fun t ht => (hq_deriv t ht).continuousAt.continuousWithinAt
      · intro t ht
        have ht1 : 1 < t := by simpa [interior_Ici] using ht
        rw [(hq_deriv t (le_of_lt ht1)).deriv]
        have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hlt4 : (4 : ℝ) < Real.exp 1 * (t + 1) := by nlinarith
        have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 4) hlt4
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow,
          Real.log_mul (ne_of_gt (Real.exp_pos 1)) (by linarith), Real.log_exp] at hlog
        push_cast at hlog
        linarith
    have hq_pos : 0 < q h := by
      have h1 := hq_strict (Set.mem_Ici.mpr le_rfl) (le_of_lt hh) hh
      have hq1 : q 1 = 0 := by dsimp [q]; norm_num
      linarith
    have hlog_lt : Real.log 4 < (1 + 1 / h) * Real.log (h + 1) := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      rw [h4]
      dsimp [q] at hq_pos
      have : (1 + 1 / h) * Real.log (h + 1) = ((h + 1) * Real.log (h + 1)) / h := by
        field_simp [ne_of_gt hh0]
      rw [this, lt_div_iff₀ hh0]
      linarith
    have hexp := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 4)] at hexp
    rw [Real.rpow_def_of_pos hhp, mul_comm]
    exact hexp
  have hAF_lt_AZ : aFold h < aZero h := by
    unfold aFold aZero
    have h1 : 0 < (h + 1) ^ (1 + 1 / h) := Real.rpow_pos_of_pos hhp _
    have h2 : 0 < (h - 1) ^ (1 - 1 / h) := Real.rpow_pos_of_pos hh1 _
    rw [div_lt_iff₀ (mul_pos h1 h2)]
    have hmul : (h - 1) ^ (1 / h - 1) * (h - 1) ^ (1 - 1 / h) = 1 := by
      rw [← Real.rpow_add hh1]; norm_num
    calc 4 * h < (h + 1) ^ (1 + 1 / h) * h := by nlinarith
      _ = h * ((h - 1) ^ (1 / h - 1) * (h - 1) ^ (1 - 1 / h)) * (h + 1) ^ (1 + 1 / h) := by
            rw [hmul]; ring
      _ = h * (h - 1) ^ (1 / h - 1) * ((h + 1) ^ (1 + 1 / h) * (h - 1) ^ (1 - 1 / h)) := by ring
  refine ⟨hAF_pos, hAF_lt_AZ, ?_⟩
  intro a ha_lo ha_hi
  have ha_pos : 0 < a := lt_trans hAF_pos ha_lo
  have hpsi_pos : ∀ x : ℝ, 0 < x → 0 < psiHill h a x := by
    intro x hx
    unfold psiHill
    have hxh : 0 < x ^ h := Real.rpow_pos_of_pos hx h
    have hden : 0 < 1 + x ^ h := by linarith
    have hw1 : 0 ≤ 1 / h := by positivity
    have hw2 : 0 ≤ 1 - 1 / h := by
      have : 1 / h < 1 := (div_lt_one hh0).mpr hh
      linarith
    have hsum : 1 / h + (1 - 1 / h) = 1 := by ring
    have hyoung := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
      (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt (div_pos hxh hh1)) hsum
    rw [Real.one_rpow, one_mul, Real.div_rpow (le_of_lt hxh) (le_of_lt hh1),
      ← Real.rpow_mul (le_of_lt hx)] at hyoung
    have hexp : h * (1 - 1 / h) = h - 1 := by field_simp [ne_of_gt hh0]
    rw [hexp] at hyoung
    have hrhs : 1 / h * 1 + (1 - 1 / h) * (x ^ h / (h - 1)) = (1 + x ^ h) / h := by
      field_simp [ne_of_gt hh0, ne_of_gt hh1]
    rw [hrhs] at hyoung
    have hbound : x ^ (h - 1) / (1 + x ^ h) ≤ 1 / aZero h := by
      unfold aZero
      have hpow_pos : 0 < (h - 1) ^ (1 - 1 / h) := Real.rpow_pos_of_pos hh1 _
      have hinv : (h - 1) ^ (1 / h - 1) = ((h - 1) ^ (1 - 1 / h))⁻¹ := by
        rw [← Real.rpow_neg (le_of_lt hh1)]; congr 1; ring
      rw [hinv, div_le_div_iff₀ hden (mul_pos hh0 (inv_pos.mpr hpow_pos))]
      rw [div_le_div_iff₀ hpow_pos hh0] at hyoung
      have h1 : x ^ (h - 1) * (h * ((h - 1) ^ (1 - 1 / h))⁻¹) =
          (x ^ (h - 1) * h) / (h - 1) ^ (1 - 1 / h) := by ring
      rw [h1, one_mul, div_le_iff₀ hpow_pos]
      exact hyoung
    have hmul_x : a * x ^ h / (1 + x ^ h) < x := by
      have hxpow : x ^ h = x * x ^ (h - 1) := by
        conv_lhs => rw [show h = 1 + (h - 1) by ring]
        rw [Real.rpow_add hx, Real.rpow_one]
      have hrew : a * x ^ h = x * (a * x ^ (h - 1)) := by rw [hxpow]; ring
      rw [hrew, show x * (a * x ^ (h - 1)) / (1 + x ^ h) =
          x * (a * (x ^ (h - 1) / (1 + x ^ h))) by ring]
      have hratio : a * (x ^ (h - 1) / (1 + x ^ h)) < 1 := by
        calc a * (x ^ (h - 1) / (1 + x ^ h))
            ≤ a * (1 / aZero h) := mul_le_mul_of_nonneg_left hbound (le_of_lt ha_pos)
          _ = a / aZero h := by ring
          _ < 1 := (div_lt_one (lt_trans hAF_pos hAF_lt_AZ)).mpr ha_hi
      nlinarith
    linarith
  refine ⟨hpsi_pos, ?_⟩
  let x0 : ℝ := ((h - 1) / (h + 1)) ^ (1 / h)
  have hx0_pos : 0 < x0 := Real.rpow_pos_of_pos (div_pos hh1 hhp) _
  let c : ℝ := psiHill h a x0
  have hc_pos : 0 < c := hpsi_pos x0 hx0_pos
  have hpsi_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt (psiHill h a) (1 - a * h * x ^ (h - 1) / (1 + x ^ h) ^ 2) x := by
    intro x hx
    have hxh : 0 < x ^ h := Real.rpow_pos_of_pos hx h
    have hden : 1 + x ^ h ≠ 0 := by linarith
    have hp : HasDerivAt (fun t : ℝ => t ^ h) (h * x ^ (h - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
    have hnum : HasDerivAt (fun t : ℝ => a * t ^ h) (a * (h * x ^ (h - 1))) x := hp.const_mul a
    have hden_d : HasDerivAt (fun t : ℝ => 1 + t ^ h) (h * x ^ (h - 1)) x := hp.const_add 1
    have hq := (hasDerivAt_id x).sub (hnum.div hden_d hden)
    convert hq using 1
    · ext s; simp [psiHill]
    · field_simp [hden]; ring
  set d0 : ℝ := 1 - a * h * x0 ^ (h - 1) / (1 + x0 ^ h) ^ 2
  have hd_x0_neg : d0 < 0 := by
    have hx0_h : x0 ^ h = (h - 1) / (h + 1) := by
      dsimp only [x0]
      rw [← Real.rpow_mul (le_of_lt (div_pos hh1 hhp)), one_div_mul_cancel (ne_of_gt hh0),
        Real.rpow_one]
    have hx0_hm1 : x0 ^ (h - 1) = (h - 1) ^ (1 - 1 / h) / (h + 1) ^ (1 - 1 / h) := by
      dsimp only [x0]
      rw [← Real.rpow_mul (le_of_lt (div_pos hh1 hhp)),
        show 1 / h * (h - 1) = 1 - 1 / h by field_simp [ne_of_gt hh0],
        Real.div_rpow (le_of_lt hh1) (le_of_lt hhp)]
    have h1x0 : 1 + x0 ^ h = 2 * h / (h + 1) := by
      rw [hx0_h]; field_simp [ne_of_gt hhp]; ring
    have hval : h * x0 ^ (h - 1) / (1 + x0 ^ h) ^ 2 = 1 / aFold h := by
      rw [hx0_hm1, h1x0]
      unfold aFold
      have hpow_comb : (h + 1) ^ (1 - 1 / h) * (h + 1) ^ (1 + 1 / h) = (h + 1) ^ 2 := by
        rw [← Real.rpow_add hhp]; norm_num
      have h1 : (h + 1) ^ (1 - 1 / h) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hhp _)
      have h2 : (h + 1) ^ (1 + 1 / h) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hhp _)
      have h3 : (h - 1) ^ (1 - 1 / h) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hh1 _)
      have h4 : (h + 1 : ℝ) ≠ 0 := ne_of_gt hhp
      have h5 : (h : ℝ) ≠ 0 := ne_of_gt hh0
      have hsq : ((2 * h / (h + 1)) ^ 2) = 4 * h ^ 2 / ((h + 1) ^ (1 - 1 / h) * (h + 1) ^ (1 + 1 / h)) := by
        rw [hpow_comb]; field_simp [h4]; norm_num
      rw [hsq]
      field_simp [h1, h2, h3, h4, h5]
    dsimp only [d0]
    have h1 : a * h * x0 ^ (h - 1) / (1 + x0 ^ h) ^ 2 = a * (h * x0 ^ (h - 1) / (1 + x0 ^ h) ^ 2) := by
      ring
    rw [h1, hval, mul_one_div]
    have hlt1 : 1 < a / aFold h := (one_lt_div hAF_pos).mpr ha_lo
    linarith
  -- Extract `x_minus < x0 < x_plus` with `psiHill(x_minus) > c > psiHill(x_plus)`:
  have htend := (hasDerivAt_iff_tendsto_slope_zero.mp (hpsi_deriv x0 hx0_pos))
  rw [Metric.tendsto_nhdsWithin_nhds] at htend
  rcases htend (-d0 / 2) (by linarith) with ⟨δ, hδ_pos, hδ⟩
  set t : ℝ := min (δ / 2) (x0 / 2)
  have ht_pos : 0 < t := lt_min (by linarith) (by linarith)
  have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht_lt_x0 : t < x0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hneg_t : c < psiHill h a (x0 - t) := by
    have hdist := hδ (x := -t) (by simp [ne_of_gt ht_pos])
      (by simp [Real.dist_eq, abs_of_pos ht_pos, ht_lt_δ])
    rw [Real.dist_eq, abs_lt] at hdist
    simp only [smul_eq_mul] at hdist
    have hlt : (-t)⁻¹ * (psiHill h a (x0 + -t) - c) < d0 / 2 := by linarith [hdist.2]
    have hmul : (-t) * ((-t)⁻¹ * (psiHill h a (x0 - t) - c)) > (-t) * (d0 / 2) := by
      have : x0 + -t = x0 - t := by ring
      rw [this] at hlt
      exact mul_lt_mul_of_neg_left hlt (by linarith)
    rw [mul_inv_cancel_left₀ (by linarith : (-t : ℝ) ≠ 0)] at hmul
    nlinarith
  have hpos_t : psiHill h a (x0 + t) < c := by
    have hdist := hδ (x := t) (by simp [ne_of_gt ht_pos])
      (by simp [Real.dist_eq, abs_of_pos ht_pos, ht_lt_δ])
    rw [Real.dist_eq, abs_lt] at hdist
    simp only [smul_eq_mul] at hdist
    have hlt : t⁻¹ * (psiHill h a (x0 + t) - c) < d0 / 2 := by linarith [hdist.2]
    have hmul : t * (t⁻¹ * (psiHill h a (x0 + t) - c)) < t * (d0 / 2) :=
      mul_lt_mul_of_pos_left hlt ht_pos
    rw [mul_inv_cancel_left₀ (ne_of_gt ht_pos)] at hmul
    nlinarith
  -- Left root `r1 ∈ (0, x0 - t)` via IVT:
  set xLo : ℝ := min ((x0 - t) / 2) (c / 2)
  have hxLo_pos : 0 < xLo := lt_min (by linarith) (by linarith)
  have hxLo_lt_xm : xLo < x0 - t := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hpsi_xLo : psiHill h a xLo < c := by
    unfold psiHill
    have hterm : 0 < a * xLo ^ h / (1 + xLo ^ h) :=
      div_pos (mul_pos ha_pos (Real.rpow_pos_of_pos hxLo_pos h))
        (add_pos zero_lt_one (Real.rpow_pos_of_pos hxLo_pos h))
    have : xLo ≤ c / 2 := min_le_right _ _
    linarith
  have hcont_left : ContinuousOn (psiHill h a) (Set.Icc xLo (x0 - t)) := fun x hx =>
    (hpsi_deriv x (lt_of_lt_of_le hxLo_pos hx.1)).continuousAt.continuousWithinAt
  rcases intermediate_value_Icc (le_of_lt hxLo_lt_xm) hcont_left
      ⟨le_of_lt hpsi_xLo, le_of_lt hneg_t⟩ with ⟨r1, ⟨hr1_lo, hr1_hi⟩, hr1_eq⟩
  have hr1_lt : r1 < x0 := lt_of_le_of_lt hr1_hi (by linarith)
  -- Right root `r3 ∈ (x0 + t, xHi)` via IVT:
  set xHi : ℝ := max (x0 + t + 1) (c + a + 1)
  have hxp_lt_xHi : x0 + t < xHi := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hxHi_pos : 0 < xHi := by linarith
  have hpsi_xHi : c < psiHill h a xHi := by
    unfold psiHill
    have hxh : 0 < xHi ^ h := Real.rpow_pos_of_pos hxHi_pos h
    have hterm : a * xHi ^ h / (1 + xHi ^ h) < a := by
      rw [div_lt_iff₀ (by linarith : 0 < 1 + xHi ^ h)]; nlinarith
    have : c + a + 1 ≤ xHi := le_max_right _ _
    linarith
  have hcont_all : ContinuousOn (psiHill h a) (Set.Icc xLo xHi) := fun x hx =>
    (hpsi_deriv x (lt_of_lt_of_le hxLo_pos hx.1)).continuousAt.continuousWithinAt
  exact ⟨c, xLo, x0 - t, x0, x0 + t, xHi, hc_pos, hxLo_pos, hxLo_lt_xm, by linarith, by linarith,
    hxp_lt_xHi, hpsi_xLo, hneg_t, rfl, hpos_t, hpsi_xHi, hcont_all⟩

/-- For EVERY real `h > 1`, `0 < aFold h < aZero h`, and for EVERY `a ∈ (aFold h, aZero h)`,
    the self-activation curve `ψ_h(a, x)` is strictly positive on `(0, ∞)` and achieves
    3 distinct positive solutions of `ψ_h(a, x) = c` for `c = ψ_h(a, x_inf) > 0`. -/
theorem misa_cusp_window_all_h_gt_1 {h : ℝ} (hh : 1 < h) :
    0 < aFold h ∧ aFold h < aZero h ∧
    ∀ a : ℝ, aFold h < a → a < aZero h →
      (∀ x : ℝ, 0 < x → 0 < psiHill h a x) ∧
      ∃ c r1 r2 r3 : ℝ, 0 < c ∧ 0 < r1 ∧ r1 < r2 ∧ r2 < r3 ∧
        psiHill h a r1 = c ∧ psiHill h a r2 = c ∧ psiHill h a r3 = c := by
  rcases psiHill_oscillation_all_h_gt_1 hh with ⟨hAF_pos, hAF_lt, hwin⟩
  refine ⟨hAF_pos, hAF_lt, fun a ha_lo ha_hi => ?_⟩
  rcases hwin a ha_lo ha_hi with ⟨hpsi_pos, c, xLo, xm, x0, xp, xHi, hc_pos, hxLo_pos,
    hxLo_xm, hxm_x0, hx0_xp, hxp_xHi, hlo, hxm, hx0, hxp, hhi, hcont⟩
  refine ⟨hpsi_pos, ?_⟩
  rcases intermediate_value_Icc (le_of_lt hxLo_xm)
      (hcont.mono (Set.Icc_subset_Icc le_rfl (by linarith)))
      ⟨le_of_lt hlo, le_of_lt hxm⟩ with ⟨r1, ⟨hr1_lo, hr1_hi⟩, hr1_eq⟩
  rcases intermediate_value_Icc (le_of_lt hxp_xHi)
      (hcont.mono (Set.Icc_subset_Icc (by linarith) le_rfl))
      ⟨le_of_lt hxp, le_of_lt hhi⟩ with ⟨r3, ⟨hr3_lo, _⟩, hr3_eq⟩
  exact ⟨c, r1, x0, r3, hc_pos, lt_of_lt_of_le hxLo_pos hr1_lo,
    lt_of_le_of_lt hr1_hi hxm_x0, lt_of_lt_of_le hx0_xp hr3_lo, hr1_eq, hx0, hr3_eq⟩

/-- Universal multistationarity for EVERY real Hill exponent `h > 1`: there exist strictly
    positive parameters `(a, b, K)` such that the actual 2D Hill MISA ODE `misaRHS h a b K`
    admits at least 3 pairwise-distinct strictly positive steady states. -/
theorem misa_multistationary_all_h_gt_1 {h : ℝ} (hh : 1 < h) :
    ∃ a b K : ℝ, 0 < a ∧ 0 < b ∧ 0 < K ∧
      ∃ s1 s2 s3 : ℝ, 0 < s1 ∧ s1 < s2 ∧ s2 < s3 ∧
        misaRHS h a b K ![s1, s1] = 0 ∧
        misaRHS h a b K ![s2, s2] = 0 ∧
        misaRHS h a b K ![s3, s3] = 0 := by
  have hh0 : 0 < h := by linarith
  rcases psiHill_oscillation_all_h_gt_1 hh with ⟨hAF_pos, hAF_lt, hwin⟩
  let a : ℝ := (aFold h + aZero h) / 2
  have ha_lo : aFold h < a := by dsimp [a]; linarith
  have ha_hi : a < aZero h := by dsimp [a]; linarith
  have ha_pos : 0 < a := lt_trans hAF_pos ha_lo
  rcases hwin a ha_lo ha_hi with ⟨hpsi_pos, c, xLo, xm, x0, xp, xHi, hc_pos, hxLo_pos,
    hxLo_xm, hxm_x0, hx0_xp, hxp_xHi, hlo, hxm, _, hxp, hhi, hcont⟩
  have hxm_pos : 0 < xm := lt_trans hxLo_pos hxLo_xm
  have hxp_pos : 0 < xp := by linarith
  have hxHi_pos : 0 < xHi := lt_trans hxp_pos hxp_xHi
  let m : ℝ := max (psiHill h a xLo) (psiHill h a xp)
  have hm_pos : 0 < m := lt_of_lt_of_le (hpsi_pos xLo hxLo_pos) (le_max_left _ _)
  have hm_lt_c : m < c := max_lt hlo hxp
  have hcm_pos : 0 < c - m := by linarith
  have hfac_pos : 0 < m / (c - m) + 1 := by positivity
  let K : ℝ := (m / (c - m) + 1) ^ (1 / h) * xp
  have hK_pos : 0 < K := mul_pos (Real.rpow_pos_of_pos hfac_pos _) hxp_pos
  let b : ℝ := c * K ^ h
  have hb_pos : 0 < b := mul_pos hc_pos (Real.rpow_pos_of_pos hK_pos h)
  have hKh_eq : K ^ h = (m / (c - m) + 1) * xp ^ h := by
    dsimp only [K]
    rw [Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos hfac_pos _)) (le_of_lt hxp_pos),
      ← Real.rpow_mul (le_of_lt hfac_pos), one_div_mul_cancel (ne_of_gt hh0), Real.rpow_one]
  let H : ℝ → ℝ := fun x => b / (K ^ h + x ^ h) - psiHill h a x
  have hgt_m : m < c * K ^ h / (K ^ h + xp ^ h) := by
    have hxph : 0 < xp ^ h := Real.rpow_pos_of_pos hxp_pos h
    have hden_pos : 0 < K ^ h + xp ^ h := add_pos (Real.rpow_pos_of_pos hK_pos h) hxph
    rw [lt_div_iff₀ hden_pos, hKh_eq]
    have h1 : m * ((m / (c - m) + 1) * xp ^ h + xp ^ h) =
        (m * (2 * c - m) / (c - m)) * xp ^ h := by
      field_simp [ne_of_gt hcm_pos]; ring
    have h2 : c * ((m / (c - m) + 1) * xp ^ h) =
        (c ^ 2 / (c - m)) * xp ^ h := by
      field_simp [ne_of_gt hcm_pos]; ring
    rw [h1, h2]
    have hsq : m * (2 * c - m) < c ^ 2 := by nlinarith
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hsq hcm_pos) hxph
  have hH_xp : 0 < H xp := by
    dsimp only [H, b]
    have hle_m : psiHill h a xp ≤ m := le_max_right _ _
    linarith
  have hH_xLo : 0 < H xLo := by
    dsimp only [H, b]
    have hxLoh_lt : xLo ^ h < xp ^ h :=
      Real.rpow_lt_rpow (le_of_lt hxLo_pos) (by linarith) hh0
    have hdenLo : 0 < K ^ h + xLo ^ h :=
      add_pos (Real.rpow_pos_of_pos hK_pos h) (Real.rpow_pos_of_pos hxLo_pos h)
    have hfrac : c * K ^ h / (K ^ h + xp ^ h) < c * K ^ h / (K ^ h + xLo ^ h) :=
      div_lt_div_of_pos_left hb_pos hdenLo (by linarith)
    have hle_m : psiHill h a xLo ≤ m := le_max_left _ _
    linarith
  have hH_xm : H xm < 0 := by
    dsimp only [H, b]
    have hKh_pos : 0 < K ^ h := Real.rpow_pos_of_pos hK_pos h
    have hxmh_pos : 0 < xm ^ h := Real.rpow_pos_of_pos hxm_pos h
    have hfrac_lt : c * K ^ h / (K ^ h + xm ^ h) < c := by
      rw [div_lt_iff₀ (by linarith : 0 < K ^ h + xm ^ h)]; nlinarith
    linarith
  have hH_xHi : H xHi < 0 := by
    dsimp only [H, b]
    have hKh_pos : 0 < K ^ h := Real.rpow_pos_of_pos hK_pos h
    have hxHih_pos : 0 < xHi ^ h := Real.rpow_pos_of_pos hxHi_pos h
    have hfrac_lt : c * K ^ h / (K ^ h + xHi ^ h) < c := by
      rw [div_lt_iff₀ (by linarith : 0 < K ^ h + xHi ^ h)]; nlinarith
    linarith
  have hcontH : ContinuousOn H (Set.Icc xLo xHi) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hxLo_pos hx.1
    have hden : K ^ h + x ^ h ≠ 0 := by
      have := Real.rpow_pos_of_pos hK_pos h
      have := Real.rpow_pos_of_pos hx_pos h
      linarith
    have hpow : ContinuousAt (fun t : ℝ => t ^ h) x :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx_pos))).continuousAt
    have hfrac : ContinuousAt (fun t : ℝ => b / (K ^ h + t ^ h)) x :=
      continuousAt_const.div (continuousAt_const.add hpow) hden
    exact hfrac.continuousWithinAt.sub (hcont x hx)
  rcases intermediate_value_Icc' (le_of_lt hxLo_xm)
      (hcontH.mono (Set.Icc_subset_Icc le_rfl (by linarith)))
      ⟨le_of_lt hH_xm, le_of_lt hH_xLo⟩ with ⟨s1, ⟨hs1_lo, hs1_hi⟩, hs1_eq⟩
  rcases intermediate_value_Icc (by linarith : xm ≤ xp)
      (hcontH.mono (Set.Icc_subset_Icc (le_of_lt hxLo_xm) (le_of_lt hxp_xHi)))
      ⟨le_of_lt hH_xm, le_of_lt hH_xp⟩ with ⟨s2, ⟨hs2_lo, hs2_hi⟩, hs2_eq⟩
  rcases intermediate_value_Icc' (le_of_lt hxp_xHi)
      (hcontH.mono (Set.Icc_subset_Icc (by linarith) le_rfl))
      ⟨le_of_lt hH_xHi, le_of_lt hH_xp⟩ with ⟨s3, ⟨hs3_lo, _⟩, hs3_eq⟩
  have hs1_lt_s2 : s1 < s2 := by
    have hne : s1 ≠ xm := fun h => by rw [h] at hs1_eq; linarith
    exact lt_of_lt_of_le (lt_of_le_of_ne hs1_hi hne) hs2_lo
  have hs2_lt_s3 : s2 < s3 := by
    have hne : s2 ≠ xp := fun h => by rw [h] at hs2_eq; linarith
    exact lt_of_lt_of_le (lt_of_le_of_ne hs2_hi hne) hs3_lo
  have hRHS_of_H : ∀ s : ℝ, H s = 0 → misaRHS h a b K ![s, s] = 0 := by
    intro s hHs
    ext i
    fin_cases i
    · change a * s ^ h / (1 + s ^ h) + b / (K ^ h + s ^ h) - s = 0
      dsimp only [H, psiHill] at hHs; linarith
    · change a * s ^ h / (1 + s ^ h) + b / (K ^ h + s ^ h) - s = 0
      dsimp only [H, psiHill] at hHs; linarith
  exact ⟨a, b, K, ha_pos, hb_pos, hK_pos, s1, s2, s3,
    lt_of_lt_of_le hxLo_pos hs1_lo, hs1_lt_s2, hs2_lt_s3,
    hRHS_of_H s1 hs1_eq, hRHS_of_H s2 hs2_eq, hRHS_of_H s3 hs3_eq⟩

/-- Sharp all-exponent if-and-only-if dichotomy at `h = 1` for the 2-gene Hill MISA ODE:
    for any real exponent `h > 0`, `misaRHS h a b K` admits multiple distinct positive
    steady states for some `(a, b, K) ∈ ℝ_{>0}^3` if and only if `h > 1`. -/
theorem misa_sharp_dichotomy_h_eq_1 {h : ℝ} (hh : 0 < h) :
    (∃ a b K : ℝ, 0 < a ∧ 0 < b ∧ 0 < K ∧
      ∃ x y : Fin 2 → ℝ, (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧ x ≠ y ∧
        misaRHS h a b K x = 0 ∧ misaRHS h a b K y = 0) ↔ 1 < h := by
  constructor
  · rintro ⟨a, b, K, ha, hb, hK, x, y, hx, hy, hne, hrx, hry⟩
    by_contra hle
    push Not at hle
    have hKh : 0 < K ^ h := Real.rpow_pos_of_pos hK h
    have hs1 : misaAsymRHS a a b b (K ^ h) (K ^ h) 1 1 h h h h (x 0) (x 1) = (0, 0) := by
      have h0 := congrFun hrx 0
      have h1 := congrFun hrx 1
      ext <;> dsimp [misaAsymRHS] <;> simp only [one_mul]
      · exact h0
      · exact h1
    have hs2 : misaAsymRHS a a b b (K ^ h) (K ^ h) 1 1 h h h h (y 0) (y 1) = (0, 0) := by
      have h0 := congrFun hry 0
      have h1 := congrFun hry 1
      ext <;> dsimp [misaAsymRHS] <;> simp only [one_mul]
      · exact h0
      · exact h1
    have ⟨heq0, heq1⟩ := misa_unique_for_h_le_1 ha ha hb hb hKh hKh hle hh hle hle hh hle
      (hx 0) (hx 1) (hy 0) (hy 1) hs1 hs2
    apply hne
    ext i
    fin_cases i
    · exact heq0
    · exact heq1
  · intro hgt
    rcases misa_multistationary_all_h_gt_1 hgt with ⟨a, b, K, ha, hb, hK, s1, s2, _, hs1, h12, _, hz1, hz2, _⟩
    refine ⟨a, b, K, ha, hb, hK, ![s1, s1], ![s2, s2], ?_, ?_, ?_, hz1, hz2⟩
    · intro i; fin_cases i <;> exact hs1
    · intro i; fin_cases i <;> exact lt_trans hs1 h12
    · intro heq; have := congrFun heq 0; simp at this; linarith

/-! ### 3. Certified 9-equilibrium quadrastability at non-integer `h = 3/2` -/

/-- Exact rationalized coordinates `(u, v) = (√x, √y)` for `h = 3/2`, `(a, K) = (7/4, 4)`. -/
noncomputable def misa32UV1 (b : ℝ) (p : ℝ × ℝ) : ℝ :=
  (7 / 4 : ℝ) * p.1 ^ 3 / (1 + p.1 ^ 3) + b / (8 + p.2 ^ 3) - p.1 ^ 2

noncomputable def misa32UV2 (b : ℝ) (p : ℝ × ℝ) : ℝ :=
  (7 / 4 : ℝ) * p.2 ^ 3 / (1 + p.2 ^ 3) + b / (8 + p.1 ^ 3) - p.2 ^ 2

/-- Explicit 2x2 Jacobian of `misaRHS (3/2) (7/4) b 4` at `(u^2, v^2)` (`u, v > 0`). -/
noncomputable def misa32JacXY (b u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(21 / 8 : ℝ) * u / (1 + u ^ 3) ^ 2 - 1, -(3 / 2 : ℝ) * b * v / (8 + v ^ 3) ^ 2;
     -(3 / 2 : ℝ) * b * u / (8 + u ^ 3) ^ 2, (21 / 8 : ℝ) * v / (1 + v ^ 3) ^ 2 - 1]

lemma rpow_three_halves_sq {u : ℝ} (hu : 0 < u) : (u ^ 2 : ℝ) ^ ((3 : ℝ) / 2) = u ^ 3 := by
  have hu2 : (u ^ 2 : ℝ) = u ^ (2 : ℝ) := (Real.rpow_two u).symm
  rw [hu2, ← Real.rpow_mul (le_of_lt hu)]
  norm_num

lemma rpow_one_half_sq {u : ℝ} (hu : 0 < u) : (u ^ 2 : ℝ) ^ ((3 : ℝ) / 2 - 1) = u := by
  have hu2 : (u ^ 2 : ℝ) = u ^ (2 : ℝ) := (Real.rpow_two u).symm
  rw [hu2, ← Real.rpow_mul (le_of_lt hu)]
  norm_num

lemma four_rpow_three_halves : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, rpow_three_halves_sq (by norm_num)]
  norm_num

/-- `misaRHS (3/2) (7/4) b 4 ![u^2, v^2]` agrees identically with `(misa32UV1 b (u,v), misa32UV2 b (u,v))`. -/
lemma misaRHS_32_sq {b u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    misaRHS (3 / 2) (7 / 4) b 4 ![u ^ 2, v ^ 2] 0 = misa32UV1 b (u, v) ∧
    misaRHS (3 / 2) (7 / 4) b 4 ![u ^ 2, v ^ 2] 1 = misa32UV2 b (u, v) := by
  simp [misaRHS, misa32UV1, misa32UV2, rpow_three_halves_sq hu, rpow_three_halves_sq hv,
    four_rpow_three_halves]

private lemma hasFDerivAt_comp_proj {n : ℕ} {g : ℝ → ℝ} {g' : ℝ} {x : Fin n → ℝ} (i : Fin n)
    (hg : HasDerivAt g g' (x i)) :
    HasFDerivAt (fun y : Fin n → ℝ => g (y i))
      (g' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x :=
  HasDerivAt.comp_hasFDerivAt (f := fun y : Fin n → ℝ => y i) (h₂ := g) x hg
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt

/-- Mathlib's Fréchet derivative matrix `fderivMatrix (misaRHS (3/2) (7/4) b 4) ![u^2, v^2]`
    coincides identically with `misa32JacXY b u v` for all `u, v > 0`. -/
theorem fderivMatrix_misa32_eq {b u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    fderivMatrix (misaRHS (3 / 2) (7 / 4) b 4) ![u ^ 2, v ^ 2] = misa32JacXY b u v := by
  let x : Fin 2 → ℝ := ![u ^ 2, v ^ 2]
  have hx0 : 0 < x 0 := by simp [x]; positivity
  have hx1 : 0 < x 1 := by simp [x]; positivity
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1
  have hact : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s : ℝ => (7 / 4 : ℝ) * s ^ ((3 : ℝ) / 2) / (1 + s ^ ((3 : ℝ) / 2)) - s)
        ((21 / 8 : ℝ) * t ^ ((3 : ℝ) / 2 - 1) / (1 + t ^ ((3 : ℝ) / 2)) ^ 2 - 1) t := by
    intro t ht
    have hpow : HasDerivAt (fun s : ℝ => s ^ ((3 : ℝ) / 2)) ((3 / 2 : ℝ) * t ^ ((3 : ℝ) / 2 - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))
    have hden : 1 + t ^ ((3 : ℝ) / 2) ≠ 0 := by
      have := Real.rpow_pos_of_pos ht (3 / 2); linarith
    have hq := (hpow.const_mul (7 / 4 : ℝ)).div (hpow.const_add 1) hden
    convert hq.sub (hasDerivAt_id t) using 1
    · ext s; simp
    · field_simp [hden]; ring
  have hinh : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s : ℝ => b / (4 ^ ((3 : ℝ) / 2) + s ^ ((3 : ℝ) / 2)))
        (-(3 / 2 : ℝ) * b * t ^ ((3 : ℝ) / 2 - 1) / (4 ^ ((3 : ℝ) / 2) + t ^ ((3 : ℝ) / 2)) ^ 2) t := by
    intro t ht
    have hpow : HasDerivAt (fun s : ℝ => s ^ ((3 : ℝ) / 2)) ((3 / 2 : ℝ) * t ^ ((3 : ℝ) / 2 - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))
    have hden : 4 ^ ((3 : ℝ) / 2) + t ^ ((3 : ℝ) / 2) ≠ 0 := by
      rw [four_rpow_three_halves]; have := Real.rpow_pos_of_pos ht (3 / 2); linarith
    have hq := (hasDerivAt_const t b).div (hpow.const_add _) hden
    convert hq using 1
    field_simp [hden]; ring
  have hc0 : HasFDerivAt (fun y : Fin 2 → ℝ => misaRHS (3 / 2) (7 / 4) b 4 y 0)
      (misa32JacXY b u v 0 0 • p0 + misa32JacXY b u v 0 1 • p1) x := by
    have hd0 := hasFDerivAt_comp_proj (x := x) 0 (hact (x 0) hx0)
    have hd1 := hasFDerivAt_comp_proj (x := x) 1 (hinh (x 1) hx1)
    have hsum := hd0.add hd1
    have hfun : (fun y : Fin 2 → ℝ => misaRHS (3 / 2) (7 / 4) b 4 y 0) =
        (fun y : Fin 2 → ℝ => (7 / 4 : ℝ) * (y 0) ^ ((3 : ℝ) / 2) / (1 + (y 0) ^ ((3 : ℝ) / 2)) - y 0) +
        (fun y : Fin 2 → ℝ => b / (4 ^ ((3 : ℝ) / 2) + (y 1) ^ ((3 : ℝ) / 2))) := by
      ext y; simp [misaRHS]; ring
    have hder : misa32JacXY b u v 0 0 • p0 + misa32JacXY b u v 0 1 • p1 =
        ((21 / 8 : ℝ) * (x 0) ^ ((3 : ℝ) / 2 - 1) / (1 + (x 0) ^ ((3 : ℝ) / 2)) ^ 2 - 1) • p0 +
        (-(3 / 2 : ℝ) * b * (x 1) ^ ((3 : ℝ) / 2 - 1) / (4 ^ ((3 : ℝ) / 2) + (x 1) ^ ((3 : ℝ) / 2)) ^ 2) • p1 := by
      ext w
      rw [show x 0 = u ^ 2 from rfl, show x 1 = v ^ 2 from rfl,
        rpow_three_halves_sq hu, rpow_three_halves_sq hv,
        rpow_one_half_sq hu, rpow_one_half_sq hv, four_rpow_three_halves]
      simp only [p0, p1, misa32JacXY, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]
    rw [hfun, hder]
    exact hsum
  have hc1 : HasFDerivAt (fun y : Fin 2 → ℝ => misaRHS (3 / 2) (7 / 4) b 4 y 1)
      (misa32JacXY b u v 1 0 • p0 + misa32JacXY b u v 1 1 • p1) x := by
    have hd0 := hasFDerivAt_comp_proj (x := x) 0 (hinh (x 0) hx0)
    have hd1 := hasFDerivAt_comp_proj (x := x) 1 (hact (x 1) hx1)
    have hsum := hd1.add hd0
    have hfun : (fun y : Fin 2 → ℝ => misaRHS (3 / 2) (7 / 4) b 4 y 1) =
        (fun y : Fin 2 → ℝ => (7 / 4 : ℝ) * (y 1) ^ ((3 : ℝ) / 2) / (1 + (y 1) ^ ((3 : ℝ) / 2)) - y 1) +
        (fun y : Fin 2 → ℝ => b / (4 ^ ((3 : ℝ) / 2) + (y 0) ^ ((3 : ℝ) / 2))) := by
      ext y; simp [misaRHS]; ring
    have hder : misa32JacXY b u v 1 0 • p0 + misa32JacXY b u v 1 1 • p1 =
        ((21 / 8 : ℝ) * (x 1) ^ ((3 : ℝ) / 2 - 1) / (1 + (x 1) ^ ((3 : ℝ) / 2)) ^ 2 - 1) • p1 +
        (-(3 / 2 : ℝ) * b * (x 0) ^ ((3 : ℝ) / 2 - 1) / (4 ^ ((3 : ℝ) / 2) + (x 0) ^ ((3 : ℝ) / 2)) ^ 2) • p0 := by
      ext w
      rw [show x 0 = u ^ 2 from rfl, show x 1 = v ^ 2 from rfl,
        rpow_three_halves_sq hu, rpow_three_halves_sq hv,
        rpow_one_half_sq hu, rpow_one_half_sq hv, four_rpow_three_halves]
      simp only [p0, p1, misa32JacXY, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]
      ring
    rw [hfun, hder]
    exact hsum
  have hfderiv : HasFDerivAt (misaRHS (3 / 2) (7 / 4) b 4)
      (ContinuousLinearMap.pi fun i => match i with
        | ⟨0, _⟩ => misa32JacXY b u v 0 0 • p0 + misa32JacXY b u v 0 1 • p1
        | ⟨1, _⟩ => misa32JacXY b u v 1 0 • p0 + misa32JacXY b u v 1 1 • p1) x := by
    refine hasFDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · exact hc0
    · exact hc1
  rw [fderivMatrix]
  ext i j
  change fderiv ℝ (misaRHS (3 / 2) (7 / 4) b 4) x (Pi.single j 1) i = misa32JacXY b u v i j
  rw [hfderiv.fderiv]
  fin_cases i <;> fin_cases j <;> simp [p0, p1]

/-! #### Kernel-decidable 2D Krawczyk & stability box verifier for `h = 3/2`, `b = 2/5` -/

def misaDelta : ℚ := 1 / 5000

def misaF1Q (u v : ℚ) : ℚ := (7 / 4) * u ^ 3 / (1 + u ^ 3) + (2 / 5) / (8 + v ^ 3) - u ^ 2
def misaF2Q (u v : ℚ) : ℚ := (7 / 4) * v ^ 3 / (1 + v ^ 3) + (2 / 5) / (8 + u ^ 3) - v ^ 2

def misaJuvIv (U V : QIv) : QIv × QIv × QIv × QIv :=
  let U2 := QIv.mul U U; let V2 := QIv.mul V V
  let U3 := QIv.mul U2 U; let V3 := QIv.mul V2 V
  let D1u := QIv.add (QIv.const 1) U3; let D1v := QIv.add (QIv.const 1) V3
  let D8u := QIv.add (QIv.const 8) U3; let D8v := QIv.add (QIv.const 8) V3
  let j11 := QIv.sub (QIv.divPos (QIv.mul (QIv.const (21 / 4)) U2) (QIv.mul D1u D1u))
    (QIv.mul (QIv.const 2) U)
  let j12 := QIv.neg (QIv.divPos (QIv.mul (QIv.const (6 / 5)) V2) (QIv.mul D8v D8v))
  let j21 := QIv.neg (QIv.divPos (QIv.mul (QIv.const (6 / 5)) U2) (QIv.mul D8u D8u))
  let j22 := QIv.sub (QIv.divPos (QIv.mul (QIv.const (21 / 4)) V2) (QIv.mul D1v D1v))
    (QIv.mul (QIv.const 2) V)
  (j11, j12, j21, j22)

def misaJxyIv (U V : QIv) : QIv × QIv × QIv × QIv :=
  let U3 := QIv.mul (QIv.mul U U) U; let V3 := QIv.mul (QIv.mul V V) V
  let D1u := QIv.add (QIv.const 1) U3; let D1v := QIv.add (QIv.const 1) V3
  let D8u := QIv.add (QIv.const 8) U3; let D8v := QIv.add (QIv.const 8) V3
  let j11 := QIv.sub (QIv.divPos (QIv.mul (QIv.const (21 / 8)) U) (QIv.mul D1u D1u)) (QIv.const 1)
  let j12 := QIv.neg (QIv.divPos (QIv.mul (QIv.const (3 / 5)) V) (QIv.mul D8v D8v))
  let j21 := QIv.neg (QIv.divPos (QIv.mul (QIv.const (3 / 5)) U) (QIv.mul D8u D8u))
  let j22 := QIv.sub (QIv.divPos (QIv.mul (QIv.const (21 / 8)) V) (QIv.mul D1v D1v)) (QIv.const 1)
  (j11, j12, j21, j22)

def qivAbsMax (I : QIv) : ℚ := max |I.lo| |I.hi|

/-- Kernel-decidable 2D Krawczyk + stability checker (`kind`: 0 = stable, 1 = saddle, 2 = unstable). -/
def checkMisaBox (uc vc b11 b12 b21 b22 : ℚ) (kind : ℕ) : Bool :=
  let U : QIv := ⟨uc - misaDelta, uc + misaDelta⟩
  let V : QIv := ⟨vc - misaDelta, vc + misaDelta⟩
  let U3 := QIv.mul (QIv.mul U U) U
  let V3 := QIv.mul (QIv.mul V V) V
  let D1u := QIv.add (QIv.const 1) U3; let D1v := QIv.add (QIv.const 1) V3
  let D8u := QIv.add (QIv.const 8) U3; let D8v := QIv.add (QIv.const 8) V3
  let (j11, j12, j21, j22) := misaJuvIv U V
  let m11 := QIv.sub (QIv.const 1) (QIv.add (QIv.mul (QIv.const b11) j11) (QIv.mul (QIv.const b12) j21))
  let m12 := QIv.add (QIv.mul (QIv.const b11) j12) (QIv.mul (QIv.const b12) j22)
  let m21 := QIv.add (QIv.mul (QIv.const b21) j11) (QIv.mul (QIv.const b22) j21)
  let m22 := QIv.sub (QIv.const 1) (QIv.add (QIv.mul (QIv.const b21) j12) (QIv.mul (QIv.const b22) j22))
  let q := max (qivAbsMax m11 + qivAbsMax m12) (qivAbsMax m21 + qivAbsMax m22)
  let f1c := misaF1Q uc vc
  let f2c := misaF2Q uc vc
  let bf1 := |b11 * f1c + b12 * f2c|
  let bf2 := |b21 * f1c + b22 * f2c|
  let (jx11, jx12, jx21, jx22) := misaJxyIv U V
  let trI := QIv.add jx11 jx22
  let detI := QIv.sub (QIv.mul jx11 jx22) (QIv.mul jx12 jx21)
  let stabOk := match kind with
    | 0 => decide (trI.hi < 0 ∧ 0 < detI.lo)
    | 1 => decide (detI.hi < 0)
    | _ => decide (0 < trI.lo ∧ 0 < detI.lo)
  decide (0 < U.lo ∧ 0 < V.lo ∧
    0 < (QIv.mul D1u D1u).lo ∧ 0 < (QIv.mul D1v D1v).lo ∧
    0 < (QIv.mul D8u D8u).lo ∧ 0 < (QIv.mul D8v D8v).lo ∧
    b11 * b22 - b12 * b21 ≠ 0 ∧
    q < 1 / 2 ∧
    bf1 + q * misaDelta ≤ misaDelta ∧
    bf2 + q * misaDelta ≤ misaDelta) && stabOk

/-- Master soundness lemma: any box passing `checkMisaBox` contains an exact positive steady
    state of `misaRHS (3/2) (7/4) (2/5) 4` with certified Fréchet stability classification. -/
theorem misa_h32_box_cert {uc vc b11 b12 b21 b22 : ℚ} {kind : ℕ}
    (hok : checkMisaBox uc vc b11 b12 b21 b22 kind = true) :
    ∃ u v : ℝ,
      |u - (uc : ℝ)| ≤ (misaDelta : ℝ) ∧ |v - (vc : ℝ)| ≤ (misaDelta : ℝ) ∧
      0 < u ∧ 0 < v ∧
      misaRHS (3 / 2) (7 / 4) (2 / 5) 4 ![u ^ 2, v ^ 2] = 0 ∧
      (kind = 0 → IsExpStable (misaRHS (3 / 2) (7 / 4) (2 / 5) 4) ![u ^ 2, v ^ 2]) ∧
      (kind ≠ 0 → IsUnstable (misaRHS (3 / 2) (7 / 4) (2 / 5) 4) ![u ^ 2, v ^ 2]) := by
  unfold checkMisaBox at hok
  rw [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hUpos, hVpos, hD1u, hD1v, hD8u, hD8v, hdetB, hq_half, hbf1, hbf2⟩, hstab⟩
  set U : QIv := ⟨uc - misaDelta, uc + misaDelta⟩
  set V : QIv := ⟨vc - misaDelta, vc + misaDelta⟩
  let f1 : ℝ × ℝ → ℝ := misa32UV1 (2 / 5)
  let f2 : ℝ × ℝ → ℝ := misa32UV2 (2 / 5)
  let j11 : ℝ × ℝ → ℝ := fun p => (21 / 4 : ℝ) * p.1 ^ 2 / (1 + p.1 ^ 3) ^ 2 - 2 * p.1
  let j12 : ℝ × ℝ → ℝ := fun p => -((6 / 5 : ℝ) * p.2 ^ 2 / (8 + p.2 ^ 3) ^ 2)
  let j21 : ℝ × ℝ → ℝ := fun p => -((6 / 5 : ℝ) * p.1 ^ 2 / (8 + p.1 ^ 3) ^ 2)
  let j22 : ℝ × ℝ → ℝ := fun p => (21 / 4 : ℝ) * p.2 ^ 2 / (1 + p.2 ^ 3) ^ 2 - 2 * p.2
  have hmem_UV : ∀ p ∈ box2D (uc : ℝ) (vc : ℝ) (misaDelta : ℝ),
      U.mem p.1 ∧ V.mem p.2 ∧ 0 < p.1 ∧ 0 < p.2 := by
    intro p hp
    have hu_mem : U.mem p.1 := by
      rcases abs_le.mp hp.1 with ⟨h1, h2⟩
      exact ⟨by push_cast [U]; linarith, by push_cast [U]; linarith⟩
    have hv_mem : V.mem p.2 := by
      rcases abs_le.mp hp.2 with ⟨h1, h2⟩
      exact ⟨by push_cast [V]; linarith, by push_cast [V]; linarith⟩
    exact ⟨hu_mem, hv_mem, QIv.pos_of_lo_pos hu_mem hUpos, QIv.pos_of_lo_pos hv_mem hVpos⟩
  have hJuv_mem : ∀ p ∈ box2D (uc : ℝ) (vc : ℝ) (misaDelta : ℝ),
      (misaJuvIv U V).1.mem (j11 p) ∧ (misaJuvIv U V).2.1.mem (j12 p) ∧
      (misaJuvIv U V).2.2.1.mem (j21 p) ∧ (misaJuvIv U V).2.2.2.mem (j22 p) := by
    intro p hp
    rcases hmem_UV p hp with ⟨hu, hv, _, _⟩
    have hu2 : (QIv.mul U U).mem (p.1 ^ 2) := by simpa [sq] using QIv.mem_mul hu hu
    have hv2 : (QIv.mul V V).mem (p.2 ^ 2) := by simpa [sq] using QIv.mem_mul hv hv
    have hu3 : (QIv.mul (QIv.mul U U) U).mem (p.1 ^ 3) := by
      simpa [pow_succ, sq] using QIv.mem_mul hu2 hu
    have hv3 : (QIv.mul (QIv.mul V V) V).mem (p.2 ^ 3) := by
      simpa [pow_succ, sq] using QIv.mem_mul hv2 hv
    have hd1u := QIv.mem_add (QIv.mem_const 1) hu3
    have hd1v := QIv.mem_add (QIv.mem_const 1) hv3
    have hd8u := QIv.mem_add (QIv.mem_const 8) hu3
    have hd8v := QIv.mem_add (QIv.mem_const 8) hv3
    have hd1u2 : (QIv.mul (QIv.add (QIv.const 1) (QIv.mul (QIv.mul U U) U))
        (QIv.add (QIv.const 1) (QIv.mul (QIv.mul U U) U))).mem ((1 + p.1 ^ 3) ^ 2) := by
      simpa [sq] using QIv.mem_mul hd1u hd1u
    have hd1v2 : (QIv.mul (QIv.add (QIv.const 1) (QIv.mul (QIv.mul V V) V))
        (QIv.add (QIv.const 1) (QIv.mul (QIv.mul V V) V))).mem ((1 + p.2 ^ 3) ^ 2) := by
      simpa [sq] using QIv.mem_mul hd1v hd1v
    have hd8u2 : (QIv.mul (QIv.add (QIv.const 8) (QIv.mul (QIv.mul U U) U))
        (QIv.add (QIv.const 8) (QIv.mul (QIv.mul U U) U))).mem ((8 + p.1 ^ 3) ^ 2) := by
      simpa [sq] using QIv.mem_mul hd8u hd8u
    have hd8v2 : (QIv.mul (QIv.add (QIv.const 8) (QIv.mul (QIv.mul V V) V))
        (QIv.add (QIv.const 8) (QIv.mul (QIv.mul V V) V))).mem ((8 + p.2 ^ 3) ^ 2) := by
      simpa [sq] using QIv.mem_mul hd8v hd8v
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := QIv.mem_divPos (QIv.mem_mul (QIv.mem_const (21 / 4)) hu2) hd1u2 hD1u
      have h2 := QIv.mem_mul (QIv.mem_const 2) hu
      simpa [misaJuvIv, j11] using QIv.mem_sub h1 h2
    · have h1 := QIv.mem_divPos (QIv.mem_mul (QIv.mem_const (6 / 5)) hv2) hd8v2 hD8v
      simpa [misaJuvIv, j12] using QIv.mem_neg h1
    · have h1 := QIv.mem_divPos (QIv.mem_mul (QIv.mem_const (6 / 5)) hu2) hd8u2 hD8u
      simpa [misaJuvIv, j21] using QIv.mem_neg h1
    · have h1 := QIv.mem_divPos (QIv.mem_mul (QIv.mem_const (21 / 4)) hv2) hd1v2 hD1v
      have h2 := QIv.mem_mul (QIv.mem_const 2) hv
      simpa [misaJuvIv, j22] using QIv.mem_sub h1 h2
  have hderiv : ∀ p ∈ box2D (uc : ℝ) (vc : ℝ) (misaDelta : ℝ), ∀ d : ℝ × ℝ,
      HasDerivAt (fun t : ℝ => f1 (p.1 + t * d.1, p.2 + t * d.2)) (j11 p * d.1 + j12 p * d.2) 0 ∧
      HasDerivAt (fun t : ℝ => f2 (p.1 + t * d.1, p.2 + t * d.2)) (j21 p * d.1 + j22 p * d.2) 0 := by
    intro p hp d
    rcases hmem_UV p hp with ⟨_, _, hu0, hv0⟩
    have d_act : ∀ x0 dx : ℝ, 0 < x0 →
        HasDerivAt (fun t : ℝ => (7 / 4 : ℝ) * (x0 + t * dx) ^ 3 / (1 + (x0 + t * dx) ^ 3) - (x0 + t * dx) ^ 2)
          (((21 / 4 : ℝ) * x0 ^ 2 / (1 + x0 ^ 3) ^ 2 - 2 * x0) * dx) 0 := by
      intro x0 dx hx0
      have hlin : HasDerivAt (fun t : ℝ => x0 + t * dx) dx 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dx).const_add x0
      have hx00 : x0 + (0 : ℝ) * dx = x0 := by ring
      have hp3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * x0 ^ 2) (x0 + (0 : ℝ) * dx) := by
        rw [hx00]; simpa using hasDerivAt_pow 3 x0
      have hp2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x0) (x0 + (0 : ℝ) * dx) := by
        rw [hx00]; simpa using hasDerivAt_pow 2 x0
      have h3 : HasDerivAt (fun t : ℝ => (x0 + t * dx) ^ 3) (3 * x0 ^ 2 * dx) 0 := by
        simpa [Function.comp_def] using hp3.comp (0 : ℝ) hlin
      have h2 : HasDerivAt (fun t : ℝ => (x0 + t * dx) ^ 2) (2 * x0 * dx) 0 := by
        simpa [Function.comp_def] using hp2.comp (0 : ℝ) hlin
      have hden : 1 + (x0 + 0 * dx) ^ 3 ≠ 0 := by simp; positivity
      have hq := (h3.const_mul (7 / 4 : ℝ)).div (h3.const_add 1) hden
      convert hq.sub h2 using 1
      have hden' : 1 + x0 ^ 3 ≠ 0 := by positivity
      field_simp [hden']; ring
    have d_inh : ∀ x0 dx : ℝ, 0 < x0 →
        HasDerivAt (fun t : ℝ => (2 / 5 : ℝ) / (8 + (x0 + t * dx) ^ 3))
          (-((6 / 5 : ℝ) * x0 ^ 2 / (8 + x0 ^ 3) ^ 2) * dx) 0 := by
      intro x0 dx hx0
      have hlin : HasDerivAt (fun t : ℝ => x0 + t * dx) dx 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dx).const_add x0
      have hx00 : x0 + (0 : ℝ) * dx = x0 := by ring
      have hp3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * x0 ^ 2) (x0 + (0 : ℝ) * dx) := by
        rw [hx00]; simpa using hasDerivAt_pow 3 x0
      have h3 : HasDerivAt (fun t : ℝ => (x0 + t * dx) ^ 3) (3 * x0 ^ 2 * dx) 0 := by
        simpa [Function.comp_def] using hp3.comp (0 : ℝ) hlin
      have hden : 8 + (x0 + 0 * dx) ^ 3 ≠ 0 := by simp; positivity
      have hq := (hasDerivAt_const (0 : ℝ) (2 / 5 : ℝ)).div (h3.const_add 8) hden
      convert hq using 1
      have hden' : 8 + x0 ^ 3 ≠ 0 := by positivity
      field_simp [hden']; ring
    refine ⟨?_, ?_⟩
    · have h := (d_act p.1 d.1 hu0).add (d_inh p.2 d.2 hv0)
      convert h using 1
      ext t; simp [f1, misa32UV1]; ring
    · have h := (d_act p.2 d.2 hv0).add (d_inh p.1 d.1 hu0)
      convert h using 1
      · ext t; simp [f2, misa32UV2]; ring
      · simp [j21, j22]; ring
  let qQ : ℚ :=
    let (j11I, j12I, j21I, j22I) := misaJuvIv U V
    let m11 := QIv.sub (QIv.const 1) (QIv.add (QIv.mul (QIv.const b11) j11I) (QIv.mul (QIv.const b12) j21I))
    let m12 := QIv.add (QIv.mul (QIv.const b11) j12I) (QIv.mul (QIv.const b12) j22I)
    let m21 := QIv.add (QIv.mul (QIv.const b21) j11I) (QIv.mul (QIv.const b22) j21I)
    let m22 := QIv.sub (QIv.const 1) (QIv.add (QIv.mul (QIv.const b21) j12I) (QIv.mul (QIv.const b22) j22I))
    max (qivAbsMax m11 + qivAbsMax m12) (qivAbsMax m21 + qivAbsMax m22)
  have hq0 : (0 : ℝ) ≤ (qQ : ℝ) := by
    have : (0 : ℚ) ≤ qQ := by
      dsimp only [qQ, qivAbsMax]
      exact le_trans (add_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))
        (le_trans (abs_nonneg _) (le_max_left _ _))) (le_max_left _ _)
    exact_mod_cast this
  have hq1 : (qQ : ℝ) < 1 := by
    have hq_ltQ : qQ < 1 / 2 := hq_half
    have hq_lt : (qQ : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hq_ltQ
    norm_num at hq_lt
    linarith
  have hcontr : ∀ p ∈ box2D (uc : ℝ) (vc : ℝ) (misaDelta : ℝ),
      |1 - ((b11 : ℝ) * j11 p + (b12 : ℝ) * j21 p)| + |(b11 : ℝ) * j12 p + (b12 : ℝ) * j22 p| ≤ (qQ : ℝ) ∧
      |(b21 : ℝ) * j11 p + (b22 : ℝ) * j21 p| + |1 - ((b21 : ℝ) * j12 p + (b22 : ℝ) * j22 p)| ≤ (qQ : ℝ) := by
    intro p hp
    rcases hJuv_mem p hp with ⟨hj11, hj12, hj21, hj22⟩
    have hm11 := QIv.mem_sub (QIv.mem_const 1)
      (QIv.mem_add (QIv.mem_mul (QIv.mem_const b11) hj11) (QIv.mem_mul (QIv.mem_const b12) hj21))
    have hm12 := QIv.mem_add (QIv.mem_mul (QIv.mem_const b11) hj12) (QIv.mem_mul (QIv.mem_const b12) hj22)
    have hm21 := QIv.mem_add (QIv.mem_mul (QIv.mem_const b21) hj11) (QIv.mem_mul (QIv.mem_const b22) hj21)
    have hm22 := QIv.mem_sub (QIv.mem_const 1)
      (QIv.mem_add (QIv.mem_mul (QIv.mem_const b21) hj12) (QIv.mem_mul (QIv.mem_const b22) hj22))
    have ha11 := QIv.abs_le_max hm11
    have ha12 := QIv.abs_le_max hm12
    have ha21 := QIv.abs_le_max hm21
    have ha22 := QIv.abs_le_max hm22
    constructor
    · have hle : (qivAbsMax _ + qivAbsMax _ : ℚ) ≤ qQ := le_max_left _ _
      have hleR := Rat.cast_le (K := ℝ).mpr hle
      push_cast at hleR
      dsimp only [qivAbsMax] at hleR
      simpa using le_trans (add_le_add ha11 ha12) hleR
    · have hle : (qivAbsMax _ + qivAbsMax _ : ℚ) ≤ qQ := le_max_right _ _
      have hleR := Rat.cast_le (K := ℝ).mpr hle
      push_cast at hleR
      dsimp only [qivAbsMax] at hleR
      simpa using le_trans (add_le_add ha21 ha22) hleR
  have hstep0 :
      |(b11 : ℝ) * f1 (uc, vc) + (b12 : ℝ) * f2 (uc, vc)| + (qQ : ℝ) * (misaDelta : ℝ) ≤ (misaDelta : ℝ) ∧
      |(b21 : ℝ) * f1 (uc, vc) + (b22 : ℝ) * f2 (uc, vc)| + (qQ : ℝ) * (misaDelta : ℝ) ≤ (misaDelta : ℝ) := by
    have hf1_eq : f1 (uc, vc) = (misaF1Q uc vc : ℝ) := by
      simp [f1, misa32UV1, misaF1Q]
    have hf2_eq : f2 (uc, vc) = (misaF2Q uc vc : ℝ) := by
      simp [f2, misa32UV2, misaF2Q]
    rw [hf1_eq, hf2_eq]
    exact ⟨by exact_mod_cast hbf1, by exact_mod_cast hbf2⟩
  rcases krawczyk_2d_exists (by unfold misaDelta; norm_num : (0 : ℝ) < (misaDelta : ℝ))
      hq0 hq1 (by exact_mod_cast hdetB) hderiv hcontr hstep0 with ⟨⟨u, v⟩, hp_mem, hf1_zero, hf2_zero⟩
  rcases hmem_UV (u, v) hp_mem with ⟨hu_mem, hv_mem, hu_pos, hv_pos⟩
  have hrhs_zero : misaRHS (3 / 2) (7 / 4) (2 / 5) 4 ![u ^ 2, v ^ 2] = 0 := by
    ext i
    have ⟨h0, h1⟩ := misaRHS_32_sq (b := 2 / 5) hu_pos hv_pos
    fin_cases i
    · simpa [f1] using h0.trans hf1_zero
    · simpa [f2] using h1.trans hf2_zero
  -- Stability via `misaJxyIv` + `fderivMatrix_misa32_eq`:
  have hJxy_mem :
      (misaJxyIv U V).1.mem (misa32JacXY (2 / 5) u v 0 0) ∧
      (misaJxyIv U V).2.1.mem (misa32JacXY (2 / 5) u v 0 1) ∧
      (misaJxyIv U V).2.2.1.mem (misa32JacXY (2 / 5) u v 1 0) ∧
      (misaJxyIv U V).2.2.2.mem (misa32JacXY (2 / 5) u v 1 1) := by
    have hu3 : (QIv.mul (QIv.mul U U) U).mem (u ^ 3) := by
      simpa [pow_succ, sq] using QIv.mem_mul (QIv.mem_mul hu_mem hu_mem) hu_mem
    have hv3 : (QIv.mul (QIv.mul V V) V).mem (v ^ 3) := by
      simpa [pow_succ, sq] using QIv.mem_mul (QIv.mem_mul hv_mem hv_mem) hv_mem
    have hd1u := QIv.mem_add (QIv.mem_const 1) hu3
    have hd1v := QIv.mem_add (QIv.mem_const 1) hv3
    have hd8u := QIv.mem_add (QIv.mem_const 8) hu3
    have hd8v := QIv.mem_add (QIv.mem_const 8) hv3
    have hd1u2 : (QIv.mul (QIv.add (QIv.const 1) (QIv.mul (QIv.mul U U) U))
        (QIv.add (QIv.const 1) (QIv.mul (QIv.mul U U) U))).mem ((1 + u ^ 3) ^ 2) := by
      simpa [sq] using QIv.mem_mul hd1u hd1u
    have hd1v2 : (QIv.mul (QIv.add (QIv.const 1) (QIv.mul (QIv.mul V V) V))
        (QIv.add (QIv.const 1) (QIv.mul (QIv.mul V V) V))).mem ((1 + v ^ 3) ^ 2) := by
      simpa [sq] using QIv.mem_mul hd1v hd1v
    have hd8u2 : (QIv.mul (QIv.add (QIv.const 8) (QIv.mul (QIv.mul U U) U))
        (QIv.add (QIv.const 8) (QIv.mul (QIv.mul U U) U))).mem ((8 + u ^ 3) ^ 2) := by
      simpa [sq] using QIv.mem_mul hd8u hd8u
    have hd8v2 : (QIv.mul (QIv.add (QIv.const 8) (QIv.mul (QIv.mul V V) V))
        (QIv.add (QIv.const 8) (QIv.mul (QIv.mul V V) V))).mem ((8 + v ^ 3) ^ 2) := by
      simpa [sq] using QIv.mem_mul hd8v hd8v
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := QIv.mem_divPos (QIv.mem_mul (QIv.mem_const (21 / 8)) hu_mem) hd1u2 hD1u
      simpa [misaJxyIv, misa32JacXY] using QIv.mem_sub h1 (QIv.mem_const 1)
    · have h1 := QIv.mem_divPos (QIv.mem_mul (QIv.mem_const (3 / 5)) hv_mem) hd8v2 hD8v
      have h2 := QIv.mem_neg h1
      have heq : misa32JacXY (2 / 5) u v 0 1 = -(((3 / 5 : ℚ) : ℝ) * v / (8 + v ^ 3) ^ 2) := by
        simp [misa32JacXY]; ring
      rw [heq]; simpa [misaJxyIv] using h2
    · have h1 := QIv.mem_divPos (QIv.mem_mul (QIv.mem_const (3 / 5)) hu_mem) hd8u2 hD8u
      have h2 := QIv.mem_neg h1
      have heq : misa32JacXY (2 / 5) u v 1 0 = -(((3 / 5 : ℚ) : ℝ) * u / (8 + u ^ 3) ^ 2) := by
        simp [misa32JacXY]; ring
      rw [heq]; simpa [misaJxyIv] using h2
    · have h1 := QIv.mem_divPos (QIv.mem_mul (QIv.mem_const (21 / 8)) hv_mem) hd1v2 hD1v
      simpa [misaJxyIv, misa32JacXY] using QIv.mem_sub h1 (QIv.mem_const 1)
  have htr_mem := QIv.mem_add hJxy_mem.1 hJxy_mem.2.2.2
  have hdet_mem := QIv.mem_sub (QIv.mem_mul hJxy_mem.1 hJxy_mem.2.2.2)
    (QIv.mem_mul hJxy_mem.2.1 hJxy_mem.2.2.1)
  refine ⟨u, v, hp_mem.1, hp_mem.2, hu_pos, hv_pos, hrhs_zero, ?_, ?_⟩
  · intro hk0
    subst hk0
    simp only [decide_eq_true_eq] at hstab
    have htr_neg : tr2 (misa32JacXY (2 / 5) u v) < 0 := QIv.neg_of_hi_neg htr_mem hstab.1
    have hdet_pos : 0 < det2 (misa32JacXY (2 / 5) u v) := QIv.pos_of_lo_pos hdet_mem hstab.2
    have h := (routh_hurwitz_stable_2x2 _ htr_neg hdet_pos).2
    simpa [IsExpStable, fderivMatrix_misa32_eq hu_pos hv_pos] using h
  · intro hkne0
    cases kind with
    | zero => exact absurd rfl hkne0
    | succ m =>
      cases m with
      | zero =>
        simp only [decide_eq_true_eq] at hstab
        have hdet_neg : det2 (misa32JacXY (2 / 5) u v) < 0 := QIv.neg_of_hi_neg hdet_mem hstab
        have h := (unstable_2x2_of_det_neg _ hdet_neg).2
        simpa [IsUnstable, fderivMatrix_misa32_eq hu_pos hv_pos] using h
      | succ _ =>
        simp only [decide_eq_true_eq] at hstab
        have htr_pos : 0 < tr2 (misa32JacXY (2 / 5) u v) := QIv.pos_of_lo_pos htr_mem hstab.1
        have hdet_pos : 0 < det2 (misa32JacXY (2 / 5) u v) := QIv.pos_of_lo_pos hdet_mem hstab.2
        have h := (unstable_2x2_of_tr_pos_det_pos _ htr_pos hdet_pos).2
        simpa [IsUnstable, fderivMatrix_misa32_eq hu_pos hv_pos] using h

-- Kernel-checked 2D Krawczyk certificates for all 9 equilibria at h = 3/2, (a, b, K) = (7/4, 2/5, 4):
private lemma cert_E1 : checkMisaBox (342827/1000000) (342827/1000000) (-86617/10000) (409/2500) (409/2500) (-86617/10000) 0 = true := by decide +kernel
private lemma cert_E2 : checkMisaBox (334341/1000000) (592029/1000000) (-80967/10000) (-1621/2500) (-539/2500) (12809/1000) 1 = true := by decide +kernel
private lemma cert_E3 : checkMisaBox (39947/125000) (163243/200000) (-36709/5000) (2439/5000) (423/5000) (-60721/10000) 0 = true := by decide +kernel
private lemma cert_E4 : checkMisaBox (592029/1000000) (334341/1000000) (12809/1000) (-539/2500) (-1621/2500) (-80967/10000) 1 = true := by decide +kernel
private lemma cert_E5 : checkMisaBox (151603/250000) (151603/250000) (129231/10000) (10823/10000) (10823/10000) (129231/10000) 2 = true := by decide +kernel
private lemma cert_E6 : checkMisaBox (157291/250000) (50489/62500) (134681/10000) (-989/1000) (-6411/10000) (-33857/5000) 1 = true := by decide +kernel
private lemma cert_E7 : checkMisaBox (163243/200000) (39947/125000) (-60721/10000) (423/5000) (2439/5000) (-36709/5000) 0 = true := by decide +kernel
private lemma cert_E8 : checkMisaBox (50489/62500) (157291/250000) (-33857/5000) (-6411/10000) (-989/1000) (134681/10000) 1 = true := by decide +kernel
private lemma cert_E9 : checkMisaBox (199247/250000) (199247/250000) (-81153/10000) (861/1250) (861/1250) (-81153/10000) 0 = true := by decide +kernel

private def misa32Centers : Fin 9 → ℚ × ℚ :=
  ![(342827/1000000, 342827/1000000), (334341/1000000, 592029/1000000),
    (39947/125000, 163243/200000), (592029/1000000, 334341/1000000),
    (151603/250000, 151603/250000), (157291/250000, 50489/62500),
    (163243/200000, 39947/125000), (50489/62500, 157291/250000),
    (199247/250000, 199247/250000)]

private lemma misa32Centers_sep :
    ∀ i j : Fin 9, i ≠ j →
      (1 / 1000 : ℚ) < (misa32Centers i).1 - (misa32Centers j).1 ∨
      (1 / 1000 : ℚ) < (misa32Centers j).1 - (misa32Centers i).1 ∨
      (1 / 1000 : ℚ) < (misa32Centers i).2 - (misa32Centers j).2 ∨
      (1 / 1000 : ℚ) < (misa32Centers j).2 - (misa32Centers i).2 := by
  decide +kernel

private lemma sq_ne_of_box_sep {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hac : |a - c| ≤ 1 / 5000) (hbd : |b - d| ≤ 1 / 5000)
    (hcd : (1 / 1000 : ℝ) < c - d ∨ (1 / 1000 : ℝ) < d - c) : a ^ 2 ≠ b ^ 2 := by
  intro heq
  have hab : a = b := by nlinarith
  rw [hab] at hac
  rcases abs_le.mp hac with ⟨h1, h2⟩
  rcases abs_le.mp hbd with ⟨h3, h4⟩
  rcases hcd with h5 | h5 <;> linarith

/-- Certified non-integer quadrastability at `h = 3/2`, `(a, b, K) = (7/4, 2/5, 4)`:
    there exist 9 pairwise-distinct strictly positive steady states of `misaRHS (3/2) (7/4) (2/5) 4`,
    comprising 4 exponentially stable nodes (`0, 2, 6, 8`) and 5 unstable equilibria
    (4 saddles + 1 unstable node: `1, 3, 4, 5, 7`), certified on Mathlib's `Real.rpow` and `fderiv`. -/
theorem misa_h32_quadrastable_9 :
    ∃ E : Fin 9 → (Fin 2 → ℝ),
      Function.Injective E ∧
      (∀ k i, 0 < E k i) ∧
      (∀ k, misaRHS (3 / 2) (7 / 4) (2 / 5) 4 (E k) = 0) ∧
      IsExpStable (misaRHS (3 / 2) (7 / 4) (2 / 5) 4) (E 0) ∧
      IsExpStable (misaRHS (3 / 2) (7 / 4) (2 / 5) 4) (E 2) ∧
      IsExpStable (misaRHS (3 / 2) (7 / 4) (2 / 5) 4) (E 6) ∧
      IsExpStable (misaRHS (3 / 2) (7 / 4) (2 / 5) 4) (E 8) ∧
      IsUnstable (misaRHS (3 / 2) (7 / 4) (2 / 5) 4) (E 1) ∧
      IsUnstable (misaRHS (3 / 2) (7 / 4) (2 / 5) 4) (E 3) ∧
      IsUnstable (misaRHS (3 / 2) (7 / 4) (2 / 5) 4) (E 4) ∧
      IsUnstable (misaRHS (3 / 2) (7 / 4) (2 / 5) 4) (E 5) ∧
      IsUnstable (misaRHS (3 / 2) (7 / 4) (2 / 5) 4) (E 7) := by
  rcases misa_h32_box_cert cert_E1 with ⟨u0, v0, hu0, hv0, pu0, pv0, hz0, hs0, _⟩
  rcases misa_h32_box_cert cert_E2 with ⟨u1, v1, hu1, hv1, pu1, pv1, hz1, _, hs1⟩
  rcases misa_h32_box_cert cert_E3 with ⟨u2, v2, hu2, hv2, pu2, pv2, hz2, hs2, _⟩
  rcases misa_h32_box_cert cert_E4 with ⟨u3, v3, hu3, hv3, pu3, pv3, hz3, _, hs3⟩
  rcases misa_h32_box_cert cert_E5 with ⟨u4, v4, hu4, hv4, pu4, pv4, hz4, _, hs4⟩
  rcases misa_h32_box_cert cert_E6 with ⟨u5, v5, hu5, hv5, pu5, pv5, hz5, _, hs5⟩
  rcases misa_h32_box_cert cert_E7 with ⟨u6, v6, hu6, hv6, pu6, pv6, hz6, hs6, _⟩
  rcases misa_h32_box_cert cert_E8 with ⟨u7, v7, hu7, hv7, pu7, pv7, hz7, _, hs7⟩
  rcases misa_h32_box_cert cert_E9 with ⟨u8, v8, hu8, hv8, pu8, pv8, hz8, hs8, _⟩
  let U : Fin 9 → ℝ := ![u0, u1, u2, u3, u4, u5, u6, u7, u8]
  let V : Fin 9 → ℝ := ![v0, v1, v2, v3, v4, v5, v6, v7, v8]
  let E : Fin 9 → (Fin 2 → ℝ) := fun k => ![(U k) ^ 2, (V k) ^ 2]
  have hnorm : (misaDelta : ℝ) = 1 / 5000 := by unfold misaDelta; norm_num
  have hU_pos : ∀ k : Fin 9, 0 < U k := by
    intro k; fin_cases k
    · exact pu0
    · exact pu1
    · exact pu2
    · exact pu3
    · exact pu4
    · exact pu5
    · exact pu6
    · exact pu7
    · exact pu8
  have hV_pos : ∀ k : Fin 9, 0 < V k := by
    intro k; fin_cases k
    · exact pv0
    · exact pv1
    · exact pv2
    · exact pv3
    · exact pv4
    · exact pv5
    · exact pv6
    · exact pv7
    · exact pv8
  have hU_box : ∀ k : Fin 9, |U k - ((misa32Centers k).1 : ℝ)| ≤ 1 / 5000 := by
    intro k; rw [← hnorm]; fin_cases k
    · exact hu0
    · exact hu1
    · exact hu2
    · exact hu3
    · exact hu4
    · exact hu5
    · exact hu6
    · exact hu7
    · exact hu8
  have hV_box : ∀ k : Fin 9, |V k - ((misa32Centers k).2 : ℝ)| ≤ 1 / 5000 := by
    intro k; rw [← hnorm]; fin_cases k
    · exact hv0
    · exact hv1
    · exact hv2
    · exact hv3
    · exact hv4
    · exact hv5
    · exact hv6
    · exact hv7
    · exact hv8
  refine ⟨E, ?_, ?_, ?_, hs0 rfl, hs2 rfl, hs6 rfl, hs8 rfl,
    hs1 (by decide), hs3 (by decide), hs4 (by decide), hs5 (by decide), hs7 (by decide)⟩
  · intro i j hij
    by_contra hne
    have h0 : (U i) ^ 2 = (U j) ^ 2 := congrFun hij 0
    have h1 : (V i) ^ 2 = (V j) ^ 2 := congrFun hij 1
    rcases misa32Centers_sep i j hne with hx | hx | hy | hy
    · have hxR := Rat.cast_lt (K := ℝ).mpr hx; push_cast at hxR
      exact sq_ne_of_box_sep (hU_pos i) (hU_pos j) (hU_box i) (hU_box j) (Or.inl hxR) h0
    · have hxR := Rat.cast_lt (K := ℝ).mpr hx; push_cast at hxR
      exact sq_ne_of_box_sep (hU_pos i) (hU_pos j) (hU_box i) (hU_box j) (Or.inr hxR) h0
    · have hyR := Rat.cast_lt (K := ℝ).mpr hy; push_cast at hyR
      exact sq_ne_of_box_sep (hV_pos i) (hV_pos j) (hV_box i) (hV_box j) (Or.inl hyR) h1
    · have hyR := Rat.cast_lt (K := ℝ).mpr hy; push_cast at hyR
      exact sq_ne_of_box_sep (hV_pos i) (hV_pos j) (hV_box i) (hV_box j) (Or.inr hyR) h1
  · intro k i
    fin_cases i
    · exact sq_pos_of_pos (hU_pos k)
    · exact sq_pos_of_pos (hV_pos k)
  · intro k
    fin_cases k
    · exact hz0
    · exact hz1
    · exact hz2
    · exact hz3
    · exact hz4
    · exact hz5
    · exact hz6
    · exact hz7
    · exact hz8

/-! ### 4. Certified 2D fold bifurcations at non-integer `h = 3/2` -/

/-- Exact symmetric-branch bifurcation parameter `b(u) = (8 + u^3) (u^2 - (7/4) u^3 / (1 + u^3))`. -/
noncomputable def misa32SymB (u : ℝ) : ℝ :=
  (8 + u ^ 3) * (u ^ 2 - (7 / 4 : ℝ) * u ^ 3 / (1 + u ^ 3))

/-- Exact symmetric-branch tangent-eigenvalue factor `λ_+(u) = J11(u) + J12(u)`. -/
noncomputable def misa32SymEig (u : ℝ) : ℝ :=
  ((21 / 8 : ℝ) * u / (1 + u ^ 3) ^ 2 - 1) - (3 / 2 : ℝ) * misa32SymB u * u / (8 + u ^ 3) ^ 2

private lemma misa32SymB_pos {u : ℝ} (hu : 0 < u) : 0 < misa32SymB u := by
  unfold misa32SymB
  have h1 : 0 < 8 + u ^ 3 := by positivity
  have h2 : 0 < 1 + u ^ 3 := by positivity
  have hpoly : 0 < 1 - (7 / 4 : ℝ) * u + u ^ 3 := by
    by_cases hle : u ≤ 2
    · have : 1 - (7 / 4 : ℝ) * u + u ^ 3 = (u - 3 / 4) ^ 2 * (u + 3 / 2) + (5 / 32 - u / 16) := by
        ring
      rw [this]
      have hsq : 0 ≤ (u - 3 / 4) ^ 2 * (u + 3 / 2) := mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    · push Not at hle
      have : 1 - (7 / 4 : ℝ) * u + u ^ 3 = u * (u ^ 2 - 7 / 4) + 1 := by ring
      rw [this]
      nlinarith
  have hfac : u ^ 2 - (7 / 4 : ℝ) * u ^ 3 / (1 + u ^ 3) =
      u ^ 2 * (1 - (7 / 4 : ℝ) * u + u ^ 3) / (1 + u ^ 3) := by
    field_simp [ne_of_gt h2]; ring
  rw [hfac]
  exact mul_pos h1 (div_pos (mul_pos (sq_pos_of_pos hu) hpoly) h2)

/-- Exact derivative `λ_+'(u)` of the symmetric-branch tangent eigenvalue `misa32SymEig`. -/
noncomputable def misa32SymEigDeriv (u : ℝ) : ℝ :=
  (21 / 8 : ℝ) * (1 - 5 * u ^ 3) / (1 + u ^ 3) ^ 3 - 36 * u ^ 2 / (8 + u ^ 3) ^ 2 +
    (21 / 8 : ℝ) * u ^ 3 * (32 + 9 * u ^ 3 - 2 * u ^ 6) / ((1 + u ^ 3) ^ 2 * (8 + u ^ 3) ^ 2)

private lemma hasDerivAt_misa32SymEig {u : ℝ} (hu : 0 < u) :
    HasDerivAt misa32SymEig (misa32SymEigDeriv u) u := by
  have h1 : 1 + u ^ 3 ≠ 0 := by positivity
  have h8 : 8 + u ^ 3 ≠ 0 := by positivity
  let f : ℝ → ℝ := fun s =>
    ((21 / 8 : ℝ) * s / (1 + s ^ 3) ^ 2 - 1) - (3 / 2 : ℝ) * s ^ 3 / (8 + s ^ 3) +
      (21 / 8 : ℝ) * s ^ 4 / ((1 + s ^ 3) * (8 + s ^ 3))
  have heq : misa32SymEig =ᶠ[nhds u] f := by
    filter_upwards [lt_mem_nhds hu] with s hs
    have hs1 : 1 + s ^ 3 ≠ 0 := by positivity
    have hs8 : 8 + s ^ 3 ≠ 0 := by positivity
    dsimp only [f]; unfold misa32SymEig misa32SymB
    field_simp [hs1, hs8]; ring
  have hp3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * u ^ 2) u := by simpa using hasDerivAt_pow 3 u
  have hp4 : HasDerivAt (fun s : ℝ => s ^ 4) (4 * u ^ 3) u := by simpa using hasDerivAt_pow 4 u
  have hd1 : HasDerivAt (fun s : ℝ => 1 + s ^ 3) (3 * u ^ 2) u := by simpa using hp3.const_add 1
  have hd8 : HasDerivAt (fun s : ℝ => 8 + s ^ 3) (3 * u ^ 2) u := by simpa using hp3.const_add 8
  have hd1sq : HasDerivAt (fun s : ℝ => (1 + s ^ 3) ^ 2) (2 * (1 + u ^ 3) * (3 * u ^ 2)) u := by
    have h := (hasDerivAt_pow 2 (1 + u ^ 3)).comp u hd1
    exact (h.congr_deriv (by norm_num; ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have ht1 : HasDerivAt (fun s : ℝ => (21 / 8 : ℝ) * s / (1 + s ^ 3) ^ 2 - 1)
      ((21 / 8 : ℝ) * (1 - 5 * u ^ 3) / (1 + u ^ 3) ^ 3) u := by
    have hq := (((hasDerivAt_id u).const_mul (21 / 8 : ℝ)).div hd1sq (pow_ne_zero 2 h1)).sub_const 1
    exact hq.congr_deriv (by simp only [id_eq]; field_simp [h1]; ring)
  have ht2 : HasDerivAt (fun s : ℝ => (3 / 2 : ℝ) * s ^ 3 / (8 + s ^ 3))
      (36 * u ^ 2 / (8 + u ^ 3) ^ 2) u := by
    have hq := (hp3.const_mul (3 / 2 : ℝ)).div hd8 h8
    exact hq.congr_deriv (by field_simp [h8]; ring)
  have ht3 : HasDerivAt (fun s : ℝ => (21 / 8 : ℝ) * s ^ 4 / ((1 + s ^ 3) * (8 + s ^ 3)))
      ((21 / 8 : ℝ) * u ^ 3 * (32 + 9 * u ^ 3 - 2 * u ^ 6) / ((1 + u ^ 3) ^ 2 * (8 + u ^ 3) ^ 2)) u := by
    have hq := (hp4.const_mul (21 / 8 : ℝ)).div (hd1.mul hd8) (mul_ne_zero h1 h8)
    exact hq.congr_deriv (by simp only [Pi.mul_apply]; field_simp [h1, h8]; ring)
  exact ((ht1.sub ht2).add ht3).congr_of_eventuallyEq heq

def misa32SymEigDerivIv (U : QIv) : QIv :=
  let u2 := QIv.mul U U
  let u3 := QIv.mul u2 U
  let u6 := QIv.mul u3 u3
  let d1 := QIv.add (QIv.const 1) u3
  let d8 := QIv.add (QIv.const 8) u3
  let d1_2 := QIv.mul d1 d1
  let d1_3 := QIv.mul d1_2 d1
  let d8_2 := QIv.mul d8 d8
  let t1 := QIv.divPos (QIv.mul (QIv.const (21 / 8)) (QIv.sub (QIv.const 1) (QIv.mul (QIv.const 5) u3))) d1_3
  let t2 := QIv.divPos (QIv.mul (QIv.const 36) u2) d8_2
  let num3 := QIv.sub (QIv.add (QIv.const 32) (QIv.mul (QIv.const 9) u3)) (QIv.mul (QIv.const 2) u6)
  let t3 := QIv.divPos (QIv.mul (QIv.mul (QIv.const (21 / 8)) u3) num3) (QIv.mul d1_2 d8_2)
  QIv.add (QIv.sub t1 t2) t3

private lemma mem_misa32SymEigDeriv_iv {U : QIv} {u : ℝ} (hu : U.mem u)
    (hd13 : 0 < (QIv.mul (QIv.mul (QIv.add (QIv.const 1) (QIv.mul (QIv.mul U U) U))
      (QIv.add (QIv.const 1) (QIv.mul (QIv.mul U U) U)))
      (QIv.add (QIv.const 1) (QIv.mul (QIv.mul U U) U))).lo)
    (hd82 : 0 < (QIv.mul (QIv.add (QIv.const 8) (QIv.mul (QIv.mul U U) U))
      (QIv.add (QIv.const 8) (QIv.mul (QIv.mul U U) U))).lo)
    (hd12d82 : 0 < (QIv.mul
      (QIv.mul (QIv.add (QIv.const 1) (QIv.mul (QIv.mul U U) U))
        (QIv.add (QIv.const 1) (QIv.mul (QIv.mul U U) U)))
      (QIv.mul (QIv.add (QIv.const 8) (QIv.mul (QIv.mul U U) U))
        (QIv.add (QIv.const 8) (QIv.mul (QIv.mul U U) U)))).lo) :
    (misa32SymEigDerivIv U).mem (misa32SymEigDeriv u) := by
  have hu2 : (QIv.mul U U).mem (u ^ 2) := by simpa [sq] using QIv.mem_mul hu hu
  have hu3 : (QIv.mul (QIv.mul U U) U).mem (u ^ 3) := by simpa [pow_succ, sq] using QIv.mem_mul hu2 hu
  have hu6 : (QIv.mul (QIv.mul (QIv.mul U U) U) (QIv.mul (QIv.mul U U) U)).mem (u ^ 6) := by
    have h := QIv.mem_mul hu3 hu3
    rwa [show u ^ 3 * u ^ 3 = u ^ 6 by ring] at h
  have hd1 := QIv.mem_add (QIv.mem_const 1) hu3
  norm_num at hd1
  have hd8 := QIv.mem_add (QIv.mem_const 8) hu3
  norm_num at hd8
  have hd1_2 := QIv.mem_mul hd1 hd1
  rw [← sq] at hd1_2
  have hd1_3 := QIv.mem_mul hd1_2 hd1
  rw [show (1 + u ^ 3) ^ 2 * (1 + u ^ 3) = (1 + u ^ 3) ^ 3 by ring] at hd1_3
  have hd8_2 := QIv.mem_mul hd8 hd8
  rw [← sq] at hd8_2
  have ht1 := QIv.mem_divPos (QIv.mem_mul (QIv.mem_const (21 / 8))
    (QIv.mem_sub (QIv.mem_const 1) (QIv.mem_mul (QIv.mem_const 5) hu3))) hd1_3 hd13
  have ht2 := QIv.mem_divPos (QIv.mem_mul (QIv.mem_const 36) hu2) hd8_2 hd82
  have hnum3 := QIv.mem_sub (QIv.mem_add (QIv.mem_const 32) (QIv.mem_mul (QIv.mem_const 9) hu3))
    (QIv.mem_mul (QIv.mem_const 2) hu6)
  have ht3 := QIv.mem_divPos (QIv.mem_mul (QIv.mem_mul (QIv.mem_const (21 / 8)) hu3) hnum3)
    (QIv.mem_mul hd1_2 hd8_2) hd12d82
  simpa [misa32SymEigDerivIv, misa32SymEigDeriv] using QIv.mem_add (QIv.mem_sub ht1 ht2) ht3

def checkMisaFoldNondeg (lo hi : ℚ) (pos : Bool) : Bool :=
  let U : QIv := ⟨lo, hi⟩
  let u3 := QIv.mul (QIv.mul U U) U
  let d1 := QIv.add (QIv.const 1) u3
  let d8 := QIv.add (QIv.const 8) u3
  let d1_2 := QIv.mul d1 d1
  let d1_3 := QIv.mul d1_2 d1
  let d8_2 := QIv.mul d8 d8
  let de := misa32SymEigDerivIv U
  decide (0 < d1_3.lo ∧ 0 < d8_2.lo ∧ 0 < (QIv.mul d1_2 d8_2).lo) &&
    (if pos then decide (0 < de.lo) else decide (de.hi < 0))

private lemma cert_misa_F1_nondeg : checkMisaFoldNondeg (23 / 50) (47 / 100) true = true := by decide +kernel
private lemma cert_misa_F2_nondeg : checkMisaFoldNondeg (71 / 100) (18 / 25) false = true := by decide +kernel

/-- Certified nondegenerate 2D saddle-node (fold) bifurcations at non-integer Hill exponent
    `h = 3/2`, `(a, K) = (7/4, 4)`: there exist 2 distinct symmetric folds `(x_i*, b_i*)`
    (`x_i* = u_i*^2`) satisfying equilibrium (`f = 0`), simple zero eigenvalue (`det J = 0`
    and `tr J > 0`, so the transverse eigenvalue is strictly positive), quadratic nondegeneracy
    along the symmetric branch (`deriv misa32SymEig u_i* ≠ 0`), and parameter transversality
    (`∂_b f_0 = ∂_b f_1 > 0`). -/
theorem misa_h32_certified_folds :
    ∃ u1 b1 u2 b2 : ℝ,
      0 < u1 ∧ u1 < u2 ∧ 0 < b1 ∧ 0 < b2 ∧
      misaRHS (3 / 2) (7 / 4) b1 4 ![u1 ^ 2, u1 ^ 2] = 0 ∧
      (fderivMatrix (misaRHS (3 / 2) (7 / 4) b1 4) ![u1 ^ 2, u1 ^ 2]).det = 0 ∧
      0 < tr2 (fderivMatrix (misaRHS (3 / 2) (7 / 4) b1 4) ![u1 ^ 2, u1 ^ 2]) ∧
      deriv misa32SymEig u1 ≠ 0 ∧
      0 < deriv (fun b => misaRHS (3 / 2) (7 / 4) b 4 ![u1 ^ 2, u1 ^ 2] 0) b1 ∧
      misaRHS (3 / 2) (7 / 4) b2 4 ![u2 ^ 2, u2 ^ 2] = 0 ∧
      (fderivMatrix (misaRHS (3 / 2) (7 / 4) b2 4) ![u2 ^ 2, u2 ^ 2]).det = 0 ∧
      0 < tr2 (fderivMatrix (misaRHS (3 / 2) (7 / 4) b2 4) ![u2 ^ 2, u2 ^ 2]) ∧
      deriv misa32SymEig u2 ≠ 0 ∧
      0 < deriv (fun b => misaRHS (3 / 2) (7 / 4) b 4 ![u2 ^ 2, u2 ^ 2] 0) b2 := by
  have hcont : ContinuousOn misa32SymEig (Set.Icc (23 / 50 : ℝ) (18 / 25)) := fun u hu =>
    (hasDerivAt_misa32SymEig (by linarith [hu.1])).continuousAt.continuousWithinAt
  have hv1_lo : misa32SymEig (23 / 50) < 0 := by unfold misa32SymEig misa32SymB; norm_num
  have hv1_hi : 0 < misa32SymEig (47 / 100) := by unfold misa32SymEig misa32SymB; norm_num
  have hv2_lo : 0 < misa32SymEig (71 / 100) := by unfold misa32SymEig misa32SymB; norm_num
  have hv2_hi : misa32SymEig (18 / 25) < 0 := by unfold misa32SymEig misa32SymB; norm_num
  rcases intermediate_value_Icc (by norm_num : (23 / 50 : ℝ) ≤ 47 / 100)
      (hcont.mono (Set.Icc_subset_Icc_right (by norm_num)))
      ⟨le_of_lt hv1_lo, le_of_lt hv1_hi⟩ with ⟨u1, ⟨hu1_lo, hu1_hi⟩, heig1⟩
  rcases intermediate_value_Icc' (by norm_num : (71 / 100 : ℝ) ≤ 18 / 25)
      (hcont.mono (Set.Icc_subset_Icc_left (by norm_num)))
      ⟨le_of_lt hv2_hi, le_of_lt hv2_lo⟩ with ⟨u2, ⟨hu2_lo, hu2_hi⟩, heig2⟩
  have hu1_pos : 0 < u1 := by linarith
  have hu2_pos : 0 < u2 := by linarith
  have hu1_lt_u2 : u1 < u2 := by linarith
  have hfold_of : ∀ u : ℝ, 0 < u → misa32SymEig u = 0 →
      misaRHS (3 / 2) (7 / 4) (misa32SymB u) 4 ![u ^ 2, u ^ 2] = 0 ∧
      (fderivMatrix (misaRHS (3 / 2) (7 / 4) (misa32SymB u) 4) ![u ^ 2, u ^ 2]).det = 0 ∧
      0 < tr2 (fderivMatrix (misaRHS (3 / 2) (7 / 4) (misa32SymB u) 4) ![u ^ 2, u ^ 2]) ∧
      0 < deriv (fun b => misaRHS (3 / 2) (7 / 4) b 4 ![u ^ 2, u ^ 2] 0) (misa32SymB u) := by
    intro u hu heig
    have h8 : 8 + u ^ 3 ≠ 0 := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i
      have ⟨h0, h1⟩ := misaRHS_32_sq (b := misa32SymB u) hu hu
      fin_cases i
      · change misaRHS (3 / 2) (7 / 4) (misa32SymB u) 4 ![u ^ 2, u ^ 2] 0 = 0
        rw [h0]; simp only [misa32UV1, misa32SymB]; field_simp [h8]; ring
      · change misaRHS (3 / 2) (7 / 4) (misa32SymB u) 4 ![u ^ 2, u ^ 2] 1 = 0
        rw [h1]; simp only [misa32UV2, misa32SymB]; field_simp [h8]; ring
    · rw [fderivMatrix_misa32_eq hu hu, det2_eq]
      simp only [det2, misa32JacXY, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]
      have hfac :
          (((21 / 8 : ℝ) * u / (1 + u ^ 3) ^ 2 - 1) * ((21 / 8 : ℝ) * u / (1 + u ^ 3) ^ 2 - 1) -
            (-(3 / 2 : ℝ) * misa32SymB u * u / (8 + u ^ 3) ^ 2) *
              (-(3 / 2 : ℝ) * misa32SymB u * u / (8 + u ^ 3) ^ 2)) =
          misa32SymEig u *
            (((21 / 8 : ℝ) * u / (1 + u ^ 3) ^ 2 - 1) +
              (3 / 2 : ℝ) * misa32SymB u * u / (8 + u ^ 3) ^ 2) := by
        unfold misa32SymEig; ring
      rw [hfac, heig, zero_mul]
    · rw [fderivMatrix_misa32_eq hu hu]
      simp only [tr2, misa32JacXY, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]
      have hj11 : (21 / 8 : ℝ) * u / (1 + u ^ 3) ^ 2 - 1 =
          (3 / 2 : ℝ) * misa32SymB u * u / (8 + u ^ 3) ^ 2 := by
        unfold misa32SymEig at heig; linarith
      rw [hj11]
      have hbpos := misa32SymB_pos hu
      positivity
    · have hparam : HasDerivAt (fun b => misaRHS (3 / 2) (7 / 4) b 4 ![u ^ 2, u ^ 2] 0)
          (1 / (8 + u ^ 3)) (misa32SymB u) := by
        have hfun : (fun b => misaRHS (3 / 2) (7 / 4) b 4 ![u ^ 2, u ^ 2] 0) =
            fun b => ((7 / 4 : ℝ) * u ^ 3 / (1 + u ^ 3) - u ^ 2) + b * (1 / (8 + u ^ 3)) := by
          ext b
          rw [(misaRHS_32_sq (b := b) hu hu).1]
          unfold misa32UV1; ring
        rw [hfun]
        have h := ((hasDerivAt_id (misa32SymB u)).mul_const (1 / (8 + u ^ 3))).const_add
          ((7 / 4 : ℝ) * u ^ 3 / (1 + u ^ 3) - u ^ 2)
        simpa using h
      rw [hparam.deriv]
      positivity
  have hnondeg1 : deriv misa32SymEig u1 ≠ 0 := by
    have hok := cert_misa_F1_nondeg
    unfold checkMisaFoldNondeg at hok
    simp only [Bool.and_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨hd13, hd82, hd1282⟩, hpos⟩
    have hu1_mem : (⟨23 / 50, 47 / 100⟩ : QIv).mem u1 := ⟨by push_cast; exact hu1_lo, by push_cast; exact hu1_hi⟩
    have hm := mem_misa32SymEigDeriv_iv hu1_mem hd13 hd82 hd1282
    rw [(hasDerivAt_misa32SymEig hu1_pos).deriv]
    exact ne_of_gt (QIv.pos_of_lo_pos hm hpos)
  have hnondeg2 : deriv misa32SymEig u2 ≠ 0 := by
    have hok := cert_misa_F2_nondeg
    unfold checkMisaFoldNondeg at hok
    simp only [Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨hd13, hd82, hd1282⟩, hneg⟩
    have hu2_mem : (⟨71 / 100, 18 / 25⟩ : QIv).mem u2 := ⟨by push_cast; exact hu2_lo, by push_cast; exact hu2_hi⟩
    have hm := mem_misa32SymEigDeriv_iv hu2_mem hd13 hd82 hd1282
    rw [(hasDerivAt_misa32SymEig hu2_pos).deriv]
    exact ne_of_lt (QIv.neg_of_hi_neg hm hneg)
  have hf1 := hfold_of u1 hu1_pos heig1
  have hf2 := hfold_of u2 hu2_pos heig2
  exact ⟨u1, misa32SymB u1, u2, misa32SymB u2, hu1_pos, hu1_lt_u2,
    misa32SymB_pos hu1_pos, misa32SymB_pos hu2_pos,
    hf1.1, hf1.2.1, hf1.2.2.1, hnondeg1, hf1.2.2.2,
    hf2.1, hf2.2.1, hf2.2.2.1, hnondeg2, hf2.2.2.2⟩

end CRNTNonMass.HillMISA
