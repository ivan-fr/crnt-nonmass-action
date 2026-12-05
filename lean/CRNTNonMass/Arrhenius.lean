import CRNTNonMass.Interval
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Pillar 1: Exact Arrhenius Non-Isothermal CSTRs (e^{-γ_i / T})

This module formalizes sharp upper bounds, exact cusp criteria, certified multistability up
to tetrastability (7 steady states: 4 exponentially stable + 3 unstable via 4x4 Routh-Hurwitz),
and exact Moore-Spence fold bifurcations (`det(fderivMatrix) = 0`) directly on Mathlib's
`Real.exp` and `fderiv` for non-isothermal CSTRs with exact Arrhenius kinetics:

1. `arrhenius_1rxn_at_most_3`: sharp upper bound `≤ 3` positive steady states for ALL
   `(Tc, B, γ, Da) ∈ ℝ_{>0}^4` in the 1-reaction CSTR `A → B`.
2. `arrhenius_1rxn_monostable_threshold`: exact closed-form cusp obstruction — monostable
   whenever `γ / 4 ≤ Tc` or `B ≤ 4 * Tc^2 / (γ - 4 * Tc)`.
3. `arrhenius_1rxn_exact_cusp`: exact cusp organizing center at `(Tc, B, γ) = (1, 1, 8)`,
   `(T*, Da*) = (4/3, (1/2) * exp 6)` satisfying `G = G' = G'' = 0` and `G''' = 81/8 > 0`.
4. `arrhenius_1rxn_bistable_3_and_folds`: certified bistability (3 steady states: 2 stable,
   1 unstable) + 2 exact fold bifurcations at `(Tc, B, γ, Da) = (1, 2, 10, 150)`.
5. `arrhenius_2rxn_tristable_5_and_folds`: 3D consecutive Arrhenius CSTR `A → B → C` —
   certified tristability (5 steady states: 3 exponentially stable via 3x3 Routh-Hurwitz,
   2 unstable on `fderiv`) + 4 exact 3D fold bifurcations (`det(fderivMatrix) = 0`).
6. `arrhenius_3rxn_tetrastable_7_and_folds`: 4D consecutive Arrhenius CSTR `A → B → C → D` —
   certified tetrastability (7 steady states: 4 exponentially stable via 4x4 Routh-Hurwitz,
   3 unstable on `fderiv`) + 6 exact 4D fold bifurcations (`det(fderivMatrix) = 0`).
-/

namespace CRNTNonMass.Arrhenius

/-! ### 1. Exact 1-reaction Arrhenius CSTR (`A → B`): sharp upper bound, cusp, and folds -/

/-- Exact Arrhenius reaction-rate factor `a(γ, Da, T) = Da * exp(-γ / T)`. -/
noncomputable def arrhA (γ Da T : ℝ) : ℝ := Da * Real.exp (-γ / T)

/-- Exact dimensionless conversion `u(γ, Da, T) = a / (1 + a) ∈ (0, 1)`. -/
noncomputable def arrhU (γ Da T : ℝ) : ℝ := arrhA γ Da T / (1 + arrhA γ Da T)

/-- Reduced steady-state equation `G(T) = T - Tc - B * u(T)` for 1-reaction Arrhenius CSTR. -/
noncomputable def arrh1G (Tc B γ Da T : ℝ) : ℝ := T - Tc - B * arrhU γ Da T

/-- Physical 1D thermal ODE RHS `T' = -G(T) = Tc - T + B * u(T)` (stable iff `deriv < 0`). -/
noncomputable def arrh1RHS (Tc B γ Da T : ℝ) : ℝ := Tc - T + B * arrhU γ Da T

private lemma arrhA_pos {γ Da T : ℝ} (hDa : 0 < Da) : 0 < arrhA γ Da T :=
  mul_pos hDa (Real.exp_pos _)

private lemma arrhU_pos {γ Da T : ℝ} (hDa : 0 < Da) : 0 < arrhU γ Da T :=
  div_pos (arrhA_pos hDa) (by linarith [arrhA_pos (γ := γ) (T := T) hDa])

private lemma arrhU_lt_one {γ Da T : ℝ} (hDa : 0 < Da) : arrhU γ Da T < 1 := by
  unfold arrhU
  have ha := arrhA_pos (γ := γ) (T := T) hDa
  rw [div_lt_one (by linarith)]; linarith

private lemma arrhU_strictMono {γ Da T1 T2 : ℝ} (hγ : 0 < γ) (hDa : 0 < Da)
    (hT1 : 0 < T1) (hlt : T1 < T2) :
    arrhU γ Da T1 < arrhU γ Da T2 := by
  have ha1 := arrhA_pos (γ := γ) (T := T1) hDa
  have ha2 := arrhA_pos (γ := γ) (T := T2) hDa
  have hexp : Real.exp (-γ / T1) < Real.exp (-γ / T2) := by
    apply Real.exp_lt_exp.mpr
    have : γ / T2 < γ / T1 := div_lt_div_of_pos_left hγ hT1 hlt
    simp only [neg_div]
    linarith
  have ha_lt : arrhA γ Da T1 < arrhA γ Da T2 := mul_lt_mul_of_pos_left hexp hDa
  unfold arrhU
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma hasDerivAt_arrhA (γ Da : ℝ) {T : ℝ} (hT : T ≠ 0) :
    HasDerivAt (arrhA γ Da) (arrhA γ Da T * (γ / T ^ 2)) T := by
  have hd1 : HasDerivAt (fun t : ℝ => -γ / t) (γ / T ^ 2) T := by
    have := (hasDerivAt_const T (-γ)).div (hasDerivAt_id T) hT
    convert this using 1
    · ext t; simp
    · simp only [id_eq]; field_simp [hT]; ring
  have hd2 := hd1.exp.const_mul Da
  convert hd2 using 1
  · ext t; simp [arrhA]
  · unfold arrhA; ring

private lemma hasDerivAt_arrhU (γ Da : ℝ) {T : ℝ} (hDa : 0 < Da) (hT : T ≠ 0) :
    HasDerivAt (arrhU γ Da) ((γ / T ^ 2) * arrhU γ Da T * (1 - arrhU γ Da T)) T := by
  have ha := arrhA_pos (γ := γ) (T := T) hDa
  have hden : 1 + arrhA γ Da T ≠ 0 := by linarith
  have hda := hasDerivAt_arrhA γ Da hT
  have hq := hda.div (hda.const_add 1) hden
  convert hq using 1
  · ext t; simp [arrhU]
  · unfold arrhU; field_simp [hden]

private lemma hasDerivAt_arrh1G (Tc B γ Da : ℝ) {T : ℝ} (hDa : 0 < Da) (hT : T ≠ 0) :
    HasDerivAt (arrh1G Tc B γ Da)
      (1 - B * (γ / T ^ 2) * arrhU γ Da T * (1 - arrhU γ Da T)) T := by
  have hd := ((hasDerivAt_id T).sub_const Tc).sub ((hasDerivAt_arrhU γ Da hDa hT).const_mul B)
  convert hd using 1
  · ext t; simp [arrh1G]
  · ring

private lemma hasDerivAt_arrh1G_deriv (B γ Da : ℝ) {T : ℝ} (hDa : 0 < Da) (hT : T ≠ 0) :
    HasDerivAt (fun t : ℝ => 1 - B * (γ / t ^ 2) * arrhU γ Da t * (1 - arrhU γ Da t))
      (-B * (γ / T ^ 3) * arrhU γ Da T * (1 - arrhU γ Da T) *
        ((γ / T) * (1 - 2 * arrhU γ Da T) - 2)) T := by
  have hdu := hasDerivAt_arrhU γ Da hDa hT
  have hd_inv : HasDerivAt (fun t : ℝ => γ / t ^ 2) (-2 * γ / T ^ 3) T := by
    have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * T) T := by
      simpa using hasDerivAt_pow 2 T
    have hq := (hasDerivAt_const T γ).div hpow (pow_ne_zero 2 hT)
    convert hq using 1
    field_simp [hT]; ring
  have hdu1 : HasDerivAt (fun t : ℝ => 1 - arrhU γ Da t)
      (-((γ / T ^ 2) * arrhU γ Da T * (1 - arrhU γ Da T))) T := by
    simpa using hdu.const_sub 1
  have hprod := ((hd_inv.const_mul B).mul hdu).mul hdu1
  have hd := hprod.const_sub 1
  convert hd using 1
  simp only [Pi.mul_apply]
  field_simp [hT]; ring

/-- Sharp upper bound for 1-reaction Arrhenius CSTR `A → B`: for ALL positive parameters
    `(Tc, B, γ, Da)`, there are at most 3 distinct positive steady states. -/
theorem arrhenius_1rxn_at_most_3 {Tc B γ Da : ℝ}
    (hB : 0 < B) (hγ : 0 < γ) (hDa : 0 < Da)
    {T1 T2 T3 T4 : ℝ} (h0 : 0 < T1) (h12 : T1 < T2) (h23 : T2 < T3) (h34 : T3 < T4)
    (hr1 : arrh1G Tc B γ Da T1 = 0) (hr2 : arrh1G Tc B γ Da T2 = 0)
    (hr3 : arrh1G Tc B γ Da T3 = 0) (hr4 : arrh1G Tc B γ Da T4 = 0) :
    False := by
  let g1 : ℝ → ℝ := fun t => 1 - B * (γ / t ^ 2) * arrhU γ Da t * (1 - arrhU γ Da t)
  have hcontG : ∀ a b : ℝ, 0 < a → ContinuousOn (arrh1G Tc B γ Da) (Set.Icc a b) := by
    intro a b ha t ht
    exact (hasDerivAt_arrh1G Tc B γ Da hDa (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hderivG : ∀ t : ℝ, 0 < t → deriv (arrh1G Tc B γ Da) t = g1 t := fun t ht =>
    (hasDerivAt_arrh1G Tc B γ Da hDa (ne_of_gt ht)).deriv
  rcases exists_deriv_eq_zero h12 (hcontG T1 T2 h0) (by rw [hr1, hr2]) with ⟨s1, ⟨hs1a, hs1b⟩, hds1⟩
  rcases exists_deriv_eq_zero h23 (hcontG T2 T3 (by linarith)) (by rw [hr2, hr3]) with ⟨s2, ⟨hs2a, hs2b⟩, hds2⟩
  rcases exists_deriv_eq_zero h34 (hcontG T3 T4 (by linarith)) (by rw [hr3, hr4]) with ⟨s3, ⟨hs3a, hs3b⟩, hds3⟩
  have hs1_pos : 0 < s1 := by linarith
  have hs2_pos : 0 < s2 := by linarith
  have hs3_pos : 0 < s3 := by linarith
  have hg1_s1 : g1 s1 = 0 := by rwa [← hderivG s1 hs1_pos]
  have hg1_s2 : g1 s2 = 0 := by rwa [← hderivG s2 hs2_pos]
  have hg1_s3 : g1 s3 = 0 := by rwa [← hderivG s3 hs3_pos]
  have hcontg1 : ∀ a b : ℝ, 0 < a → ContinuousOn g1 (Set.Icc a b) := by
    intro a b ha t ht
    exact (hasDerivAt_arrh1G_deriv B γ Da hDa (by linarith [ht.1])).continuousAt.continuousWithinAt
  rcases exists_deriv_eq_zero (by linarith : s1 < s2) (hcontg1 s1 s2 hs1_pos) (by rw [hg1_s1, hg1_s2])
    with ⟨c1, ⟨hc1a, hc1b⟩, hdc1⟩
  rcases exists_deriv_eq_zero (by linarith : s2 < s3) (hcontg1 s2 s3 hs2_pos) (by rw [hg1_s2, hg1_s3])
    with ⟨c2, ⟨hc2a, hc2b⟩, hdc2⟩
  have hc1_pos : 0 < c1 := by linarith
  have hc2_pos : 0 < c2 := by linarith
  have hinfl : ∀ c : ℝ, 0 < c → deriv g1 c = 0 → arrhU γ Da c + c / γ = 1 / 2 := by
    intro c hc hdc
    rw [(hasDerivAt_arrh1G_deriv B γ Da hDa (ne_of_gt hc)).deriv] at hdc
    have hfac : -B * (γ / c ^ 3) * arrhU γ Da c * (1 - arrhU γ Da c) ≠ 0 := by
      have hu0 := arrhU_pos (γ := γ) (T := c) hDa
      have hu1 := arrhU_lt_one (γ := γ) (T := c) hDa
      have hc3 : 0 < c ^ 3 := by positivity
      have h1 : 0 < B * (γ / c ^ 3) * arrhU γ Da c * (1 - arrhU γ Da c) := by
        exact mul_pos (mul_pos (mul_pos hB (div_pos hγ hc3)) hu0) (by linarith)
      linarith
    have hq : (γ / c) * (1 - 2 * arrhU γ Da c) - 2 = 0 :=
      (mul_eq_zero.mp hdc).resolve_left hfac
    field_simp [ne_of_gt hγ, ne_of_gt hc] at hq ⊢
    linarith
  have heq1 := hinfl c1 hc1_pos hdc1
  have heq2 := hinfl c2 hc2_pos hdc2
  have hu_lt := arrhU_strictMono hγ hDa hc1_pos (by linarith : c1 < c2)
  have hlin_lt : c1 / γ < c2 / γ := div_lt_div_of_pos_right (by linarith) hγ
  linarith

/-- Sharp cusp monostability threshold for 1-reaction Arrhenius CSTR: whenever `γ / 4 ≤ Tc`
    or `(Tc < γ / 4 ∧ B ≤ 4 * Tc^2 / (γ - 4 * Tc))`, there is at most ONE positive steady state. -/
theorem arrhenius_1rxn_monostable_threshold {Tc B γ Da : ℝ}
    (hTc : 0 < Tc) (hB : 0 < B) (hγ : 0 < γ) (hDa : 0 < Da)
    (hthresh : γ / 4 ≤ Tc ∨ (Tc < γ / 4 ∧ B ≤ 4 * Tc ^ 2 / (γ - 4 * Tc)))
    {T1 T2 : ℝ} (hT1 : 0 < T1) (hT2 : 0 < T2)
    (hr1 : arrh1G Tc B γ Da T1 = 0) (hr2 : arrh1G Tc B γ Da T2 = 0) :
    T1 = T2 := by
  let Φ : ℝ → ℝ := fun T => Real.log ((T - Tc) / (Tc + B - T)) + γ / T
  have hΦ_eq : ∀ T : ℝ, 0 < T → arrh1G Tc B γ Da T = 0 →
      Tc < T ∧ T < Tc + B ∧ Φ T = Real.log Da := by
    intro T hT hr
    have hu0 := arrhU_pos (γ := γ) (T := T) hDa
    have hu1 := arrhU_lt_one (γ := γ) (T := T) hDa
    have hsub : T - Tc = B * arrhU γ Da T := by unfold arrh1G at hr; linarith
    have hlo : Tc < T := by nlinarith
    have hhi : T < Tc + B := by nlinarith
    have ha_pos := arrhA_pos (γ := γ) (T := T) hDa
    have hrat : (T - Tc) / (Tc + B - T) = arrhA γ Da T := by
      have h1 : Tc + B - T = B * (1 - arrhU γ Da T) := by linarith
      rw [hsub, h1]
      unfold arrhU
      have hden1 : 1 + arrhA γ Da T ≠ 0 := by linarith
      have hden2 : B * (1 - arrhA γ Da T / (1 + arrhA γ Da T)) ≠ 0 := by
        have : 1 - arrhA γ Da T / (1 + arrhA γ Da T) = 1 / (1 + arrhA γ Da T) := by
          field_simp [hden1]; ring
        rw [this]; positivity
      field_simp [hden1, hden2, ne_of_gt hB]; ring
    refine ⟨hlo, hhi, ?_⟩
    dsimp only [Φ]
    rw [hrat, arrhA, Real.log_mul (ne_of_gt hDa) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
    ring
  have hΦ_deriv : ∀ T : ℝ, Tc < T → T < Tc + B →
      HasDerivAt Φ (((B + γ) * T ^ 2 - γ * (2 * Tc + B) * T + γ * Tc * (Tc + B)) /
        ((T - Tc) * (Tc + B - T) * T ^ 2)) T := by
    intro T hlo hhi
    have hT0 : T ≠ 0 := by linarith
    have h1 : T - Tc ≠ 0 := by linarith
    have h2 : Tc + B - T ≠ 0 := by linarith
    have hq_ne : (T - Tc) / (Tc + B - T) ≠ 0 := div_ne_zero h1 h2
    have hd_num : HasDerivAt (fun t : ℝ => t - Tc) 1 T := (hasDerivAt_id T).sub_const Tc
    have hd_den : HasDerivAt (fun t : ℝ => Tc + B - t) (-1) T := by
      simpa using (hasDerivAt_id T).const_sub (Tc + B)
    have hd_rat : HasDerivAt (fun t : ℝ => (t - Tc) / (Tc + B - t))
        (B / (Tc + B - T) ^ 2) T := by
      convert hd_num.div hd_den h2 using 1
      field_simp [h2]; ring
    have hd_log := hd_rat.log hq_ne
    have hd_inv : HasDerivAt (fun t : ℝ => γ / t) (-γ / T ^ 2) T := by
      convert (hasDerivAt_const T γ).div (hasDerivAt_id T) hT0 using 1
      · ext t; simp
      · simp only [id_eq]; field_simp [hT0]; ring
    convert hd_log.add hd_inv using 1
    field_simp [h1, h2, hT0]; ring
  -- Discriminant nonpositivity `(γ - 4*Tc)*B - 4*Tc^2 ≤ 0`:
  have hdisc : (γ - 4 * Tc) * B - 4 * Tc ^ 2 ≤ 0 := by
    rcases hthresh with hge | ⟨hlt, hBle⟩
    · nlinarith [sq_nonneg Tc]
    · have hpos : 0 < γ - 4 * Tc := by linarith
      have hmul := (le_div_iff₀ hpos).mp hBle
      linarith
  have hN_nonneg : ∀ T : ℝ, 0 ≤ (B + γ) * T ^ 2 - γ * (2 * Tc + B) * T + γ * Tc * (Tc + B) := by
    intro T
    have hcomp : 4 * (B + γ) * ((B + γ) * T ^ 2 - γ * (2 * Tc + B) * T + γ * Tc * (Tc + B)) =
        (2 * (B + γ) * T - γ * (2 * Tc + B)) ^ 2 - γ * B * ((γ - 4 * Tc) * B - 4 * Tc ^ 2) := by
      ring
    have hpos_lhs : 0 ≤ 4 * (B + γ) * ((B + γ) * T ^ 2 - γ * (2 * Tc + B) * T + γ * Tc * (Tc + B)) := by
      rw [hcomp]
      have hsq : 0 ≤ (2 * (B + γ) * T - γ * (2 * Tc + B)) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ -(γ * B * ((γ - 4 * Tc) * B - 4 * Tc ^ 2)) := by
        have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (mul_pos hγ hB)) hdisc
        linarith
      linarith
    nlinarith
  -- Strictly monotone `Φ` on `(Tc, Tc + B)` (numerator is a nonneg quadratic with at most 1 root):
  have hΦ_inj : ∀ a b : ℝ, Tc < a → a < b → b < Tc + B → Φ a < Φ b := by
    intro a b ha hab hb
    -- Pick the midpoint `m = (a + b) / 2` or note `Φ` is monotone on `[a, b]` and strictly increases on
    -- any subinterval avoiding the single possible vertex `T_v = γ*(2*Tc + B)/(2*(B + γ))`:
    have hmono : MonotoneOn Φ (Set.Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      · exact fun t ht => (hΦ_deriv t (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt
      · exact fun t ht => (hΦ_deriv t (by linarith [(interior_subset ht).1])
          (by linarith [(interior_subset ht).2])).differentiableAt.differentiableWithinAt
      · intro t ht
        have hmem := interior_subset ht
        rw [(hΦ_deriv t (by linarith [hmem.1]) (by linarith [hmem.2])).deriv]
        have hden : 0 < (t - Tc) * (Tc + B - t) * t ^ 2 := by
          have h1 : 0 < t - Tc := by linarith [hmem.1]
          have h2 : 0 < Tc + B - t := by linarith [hmem.2]
          have h3 : 0 < t ^ 2 := by nlinarith [hmem.1]
          exact mul_pos (mul_pos h1 h2) h3
        exact div_nonneg (hN_nonneg t) (le_of_lt hden)
    let tv : ℝ := γ * (2 * Tc + B) / (2 * (B + γ))
    by_cases hmid : (a + b) / 2 ≤ tv
    · -- On `[a, (a + b)/2]` or `[(a + b)/2, b]`, pick `[a, (a + b)/2]` if `a < (a + b)/2 < tv`?
      -- Even simpler: pick the subinterval `[p, q] ⊆ [a, b]` strictly to one side of `tv`!
      by_cases hlt_tv : (a + b) / 2 < tv
      · have hstrict : StrictMonoOn Φ (Set.Icc a ((a + b) / 2)) := by
          apply strictMonoOn_of_deriv_pos (convex_Icc a ((a + b) / 2))
          · exact fun t ht => (hΦ_deriv t (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt
          · intro t ht
            have hmem : a < t ∧ t < (a + b) / 2 := by simpa [interior_Icc] using ht
            rw [(hΦ_deriv t (by linarith [hmem.1]) (by linarith [hmem.2])).deriv]
            have hden : 0 < (t - Tc) * (Tc + B - t) * t ^ 2 := by
              have h1 : 0 < t - Tc := by linarith [hmem.1]
              have h2 : 0 < Tc + B - t := by linarith [hmem.2]
              have h3 : 0 < t ^ 2 := by nlinarith [hmem.1]
              exact mul_pos (mul_pos h1 h2) h3
            have hN_pos : 0 < (B + γ) * t ^ 2 - γ * (2 * Tc + B) * t + γ * Tc * (Tc + B) := by
              have hne : 2 * (B + γ) * t - γ * (2 * Tc + B) ≠ 0 := by
                have ht_lt : t < tv := lt_trans hmem.2 hlt_tv
                dsimp only [tv] at ht_lt
                rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * (B + γ))] at ht_lt
                linarith
              have hcomp : 4 * (B + γ) * ((B + γ) * t ^ 2 - γ * (2 * Tc + B) * t + γ * Tc * (Tc + B)) =
                  (2 * (B + γ) * t - γ * (2 * Tc + B)) ^ 2 - γ * B * ((γ - 4 * Tc) * B - 4 * Tc ^ 2) := by
                ring
              have hsq : 0 < (2 * (B + γ) * t - γ * (2 * Tc + B)) ^ 2 := sq_pos_of_ne_zero hne
              have h2 : 0 ≤ -(γ * B * ((γ - 4 * Tc) * B - 4 * Tc ^ 2)) := by
                have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (mul_pos hγ hB)) hdisc
                linarith
              nlinarith
            exact div_pos hN_pos hden
        have h1 := hstrict ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : a < (a + b) / 2)
        have h2 := hmono ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : (a + b) / 2 ≤ b)
        linarith
      · have htv_eq : tv = (a + b) / 2 := by linarith
        have hstrict : StrictMonoOn Φ (Set.Icc ((a + b) / 2) b) := by
          apply strictMonoOn_of_deriv_pos (convex_Icc ((a + b) / 2) b)
          · exact fun t ht => (hΦ_deriv t (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt
          · intro t ht
            have hmem : (a + b) / 2 < t ∧ t < b := by simpa [interior_Icc] using ht
            rw [(hΦ_deriv t (by linarith [hmem.1]) (by linarith [hmem.2])).deriv]
            have hden : 0 < (t - Tc) * (Tc + B - t) * t ^ 2 := by
              have h1 : 0 < t - Tc := by linarith [hmem.1]
              have h2 : 0 < Tc + B - t := by linarith [hmem.2]
              have h3 : 0 < t ^ 2 := by nlinarith [hmem.1]
              exact mul_pos (mul_pos h1 h2) h3
            have hN_pos : 0 < (B + γ) * t ^ 2 - γ * (2 * Tc + B) * t + γ * Tc * (Tc + B) := by
              have hne : 2 * (B + γ) * t - γ * (2 * Tc + B) ≠ 0 := by
                have hgt : tv < t := by linarith
                dsimp only [tv] at hgt
                rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (B + γ))] at hgt
                linarith
              have hcomp : 4 * (B + γ) * ((B + γ) * t ^ 2 - γ * (2 * Tc + B) * t + γ * Tc * (Tc + B)) =
                  (2 * (B + γ) * t - γ * (2 * Tc + B)) ^ 2 - γ * B * ((γ - 4 * Tc) * B - 4 * Tc ^ 2) := by
                ring
              have hsq : 0 < (2 * (B + γ) * t - γ * (2 * Tc + B)) ^ 2 := sq_pos_of_ne_zero hne
              have h2 : 0 ≤ -(γ * B * ((γ - 4 * Tc) * B - 4 * Tc ^ 2)) := by
                have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (mul_pos hγ hB)) hdisc
                linarith
              nlinarith
            exact div_pos hN_pos hden
        have h1 := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith : a ≤ (a + b) / 2)
        have h2 := hstrict ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : (a + b) / 2 < b)
        linarith
    · push Not at hmid
      have hstrict : StrictMonoOn Φ (Set.Icc ((a + b) / 2) b) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc ((a + b) / 2) b)
        · exact fun t ht => (hΦ_deriv t (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt
        · intro t ht
          have hmem : (a + b) / 2 < t ∧ t < b := by simpa [interior_Icc] using ht
          rw [(hΦ_deriv t (by linarith [hmem.1]) (by linarith [hmem.2])).deriv]
          have hden : 0 < (t - Tc) * (Tc + B - t) * t ^ 2 := by
            have h1 : 0 < t - Tc := by linarith [hmem.1]
            have h2 : 0 < Tc + B - t := by linarith [hmem.2]
            have h3 : 0 < t ^ 2 := by nlinarith [hmem.1]
            exact mul_pos (mul_pos h1 h2) h3
          have hN_pos : 0 < (B + γ) * t ^ 2 - γ * (2 * Tc + B) * t + γ * Tc * (Tc + B) := by
            have hne : 2 * (B + γ) * t - γ * (2 * Tc + B) ≠ 0 := by
              have hgt : tv < t := lt_trans hmid hmem.1
              dsimp only [tv] at hgt
              rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (B + γ))] at hgt
              linarith
            have hcomp : 4 * (B + γ) * ((B + γ) * t ^ 2 - γ * (2 * Tc + B) * t + γ * Tc * (Tc + B)) =
                (2 * (B + γ) * t - γ * (2 * Tc + B)) ^ 2 - γ * B * ((γ - 4 * Tc) * B - 4 * Tc ^ 2) := by
              ring
            have hsq : 0 < (2 * (B + γ) * t - γ * (2 * Tc + B)) ^ 2 := sq_pos_of_ne_zero hne
            have h2 : 0 ≤ -(γ * B * ((γ - 4 * Tc) * B - 4 * Tc ^ 2)) := by
              have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (mul_pos hγ hB)) hdisc
              linarith
            nlinarith
          exact div_pos hN_pos hden
      have h1 := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith : a ≤ (a + b) / 2)
      have h2 := hstrict ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : (a + b) / 2 < b)
      linarith
  have ⟨h1a, h1b, h1eq⟩ := hΦ_eq T1 hT1 hr1
  have ⟨h2a, h2b, h2eq⟩ := hΦ_eq T2 hT2 hr2
  rcases lt_trichotomy T1 T2 with hlt | rfl | hgt
  · linarith [hΦ_inj T1 T2 h1a hlt h2b]
  · rfl
  · linarith [hΦ_inj T2 T1 h2a hgt h1b]

/-- Exact closed-form cusp organizing center for the 1-reaction Arrhenius CSTR:
    at `(Tc, B, γ) = (1, 1, 8)`, `(T*, Da*) = (4/3, (1/2) * exp 6)` satisfies
    `G(4/3) = 0`, `G'(4/3) = 0`, `G''(4/3) = 0`, and `G'''(4/3) = 81 / 8 > 0`. -/
theorem arrhenius_1rxn_exact_cusp :
    let DaStar : ℝ := (1 / 2) * Real.exp 6
    let G := arrh1G 1 1 8 DaStar
    G (4 / 3) = 0 ∧
    deriv G (4 / 3) = 0 ∧
    deriv (deriv G) (4 / 3) = 0 ∧
    deriv (deriv (deriv G)) (4 / 3) = 81 / 8 := by
  intro DaStar G
  have hDa : 0 < DaStar := by dsimp [DaStar]; positivity
  have ha_val : arrhA 8 DaStar (4 / 3) = 1 / 2 := by
    unfold arrhA; dsimp [DaStar]
    rw [mul_assoc, ← Real.exp_add]
    norm_num
  have hu_val : arrhU 8 DaStar (4 / 3) = 1 / 3 := by
    unfold arrhU; rw [ha_val]; norm_num
  have hG0 : G (4 / 3) = 0 := by
    dsimp [G, arrh1G]; rw [hu_val]; norm_num
  have hG1_fn : deriv G =ᶠ[nhds (4 / 3 : ℝ)]
      fun t => 1 - 1 * (8 / t ^ 2) * arrhU 8 DaStar t * (1 - arrhU 8 DaStar t) := by
    filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 4 / 3)] with t ht
    exact (hasDerivAt_arrh1G 1 1 8 DaStar hDa (ne_of_gt ht)).deriv
  have hG1 : deriv G (4 / 3) = 0 := by
    rw [hG1_fn.eq_of_nhds, hu_val]; norm_num
  have hG2_fn : deriv (deriv G) =ᶠ[nhds (4 / 3 : ℝ)]
      fun t => -1 * (8 / t ^ 3) * arrhU 8 DaStar t * (1 - arrhU 8 DaStar t) *
        ((8 / t) * (1 - 2 * arrhU 8 DaStar t) - 2) := by
    filter_upwards [eventually_eventually_nhds.mpr hG1_fn, lt_mem_nhds (by norm_num : (0 : ℝ) < 4 / 3)] with t hfn ht
    have hfn' : deriv G =ᶠ[nhds t]
        fun s => 1 - 1 * (8 / s ^ 2) * arrhU 8 DaStar s * (1 - arrhU 8 DaStar s) := hfn
    rw [hfn'.deriv_eq, (hasDerivAt_arrh1G_deriv 1 8 DaStar hDa (ne_of_gt ht)).deriv]
  have hG2 : deriv (deriv G) (4 / 3) = 0 := by
    rw [hG2_fn.eq_of_nhds, hu_val]; norm_num
  -- Compute `G'''(4/3)` cleanly via product rule (`f(t) = A(t) * B(t)` with `B(4/3) = 0`):
  have hG3 : deriv (deriv (deriv G)) (4 / 3) = 81 / 8 := by
    rw [hG2_fn.deriv_eq]
    let A : ℝ → ℝ := fun t => -1 * (8 / t ^ 3) * arrhU 8 DaStar t * (1 - arrhU 8 DaStar t)
    let B : ℝ → ℝ := fun t => (8 / t) * (1 - 2 * arrhU 8 DaStar t) - 2
    have hT0 : (4 / 3 : ℝ) ≠ 0 := by norm_num
    have hdu := hasDerivAt_arrhU 8 DaStar hDa hT0
    have hdA : DifferentiableAt ℝ A (4 / 3) := by
      dsimp only [A]
      have hd1 : DifferentiableAt ℝ (fun t : ℝ => (8 : ℝ) / t ^ 3) (4 / 3) :=
        (differentiableAt_const _).div (differentiableAt_pow 3) (show (4 / 3 : ℝ) ^ 3 ≠ 0 by norm_num)
      exact (((hd1.const_mul (-1)).mul hdu.differentiableAt).mul
        ((differentiableAt_const _).sub hdu.differentiableAt))
    have hdB : HasDerivAt B (-27 / 2) (4 / 3) := by
      have hd1 : HasDerivAt (fun t : ℝ => (8 : ℝ) / t) (-8 / (4 / 3) ^ 2) (4 / 3) := by
        convert (hasDerivAt_const (4 / 3 : ℝ) (8 : ℝ)).div (hasDerivAt_id _) hT0 using 1
        · ext t; simp
        · simp only [id_eq]; norm_num
      have hd2 : HasDerivAt (fun t : ℝ => 1 - 2 * arrhU 8 DaStar t)
          (-2 * ((8 / (4 / 3) ^ 2) * arrhU 8 DaStar (4 / 3) * (1 - arrhU 8 DaStar (4 / 3)))) (4 / 3) := by
        convert (hdu.const_mul 2).const_sub 1 using 1
        ring
      have hprod := (hd1.mul hd2).sub_const 2
      convert hprod using 1
      rw [hu_val]; norm_num
    have hB0 : B (4 / 3) = 0 := by dsimp [B]; rw [hu_val]; norm_num
    have hA0 : A (4 / 3) = -3 / 4 := by dsimp [A]; rw [hu_val]; norm_num
    have hprod := hdA.hasDerivAt.mul hdB
    have hfun : (fun t : ℝ => -1 * (8 / t ^ 3) * arrhU 8 DaStar t * (1 - arrhU 8 DaStar t) *
        ((8 / t) * (1 - 2 * arrhU 8 DaStar t) - 2)) = A * B := rfl
    rw [hfun, hprod.deriv, hB0, hA0]
    norm_num
  exact ⟨hG0, hG1, hG2, hG3⟩

/-! ### 2. Kernel-computable `QIv` evaluators for consecutive Arrhenius CSTRs -/

def arrhUIv (g Da : ℚ) (T : QIv) : QIv :=
  let a := QIv.mul (QIv.const Da) (QIv.expNeg 8 (QIv.divPos (QIv.const g) T))
  QIv.divPos a (QIv.add (QIv.const 1) a)

def arrhDUIv (g Da : ℚ) (T : QIv) : QIv :=
  let u := arrhUIv g Da T
  let invT2 := QIv.invPos (QIv.mul T T)
  QIv.mul (QIv.mul (QIv.mul (QIv.const g) invT2) u) (QIv.sub (QIv.const 1) u)

lemma mem_arrhA_iv {g Da : ℚ} {T : QIv} {t : ℝ}
    (hg : 0 ≤ g) (hT : T.mem t) (hTpos : 0 < T.lo) :
    (QIv.mul (QIv.const Da) (QIv.expNeg 8 (QIv.divPos (QIv.const g) T))).mem
      (arrhA (g : ℝ) (Da : ℝ) t) := by
  have hdiv := QIv.mem_divPos (QIv.mem_const g) hT hTpos
  have hdiv_nonneg : 0 ≤ (QIv.divPos (QIv.const g) T).lo := by
    unfold QIv.divPos QIv.mul QIv.invPos QIv.const QIv.round
    apply rdown_nonneg
    have hinv_lo : 0 ≤ rdown T.hi⁻¹ := by
      apply rdown_nonneg
      have hTloR : (0 : ℝ) < (T.lo : ℝ) := by exact_mod_cast hTpos
      have ht_pos : 0 < t := lt_of_lt_of_le hTloR hT.1
      have hThi : (0 : ℝ) < (T.hi : ℝ) := lt_of_lt_of_le ht_pos hT.2
      have hThiQ : (0 : ℚ) < T.hi := by exact_mod_cast hThi
      exact le_of_lt (inv_pos.mpr hThiQ)
    have hinv_hi : 0 ≤ rup T.lo⁻¹ := le_trans (le_of_lt (inv_pos.mpr hTpos)) (le_rup _)
    exact le_min (le_min (mul_nonneg hg hinv_lo) (mul_nonneg hg hinv_hi))
      (le_min (mul_nonneg hg hinv_lo) (mul_nonneg hg hinv_hi))
  have hexp := QIv.mem_expNeg 8 hdiv hdiv_nonneg
  have hmul := QIv.mem_mul (QIv.mem_const Da) hexp
  simpa [arrhA, neg_div] using hmul

lemma mem_arrhU_iv {g Da : ℚ} {T : QIv} {t : ℝ}
    (hg : 0 ≤ g) (hT : T.mem t) (hTpos : 0 < T.lo)
    (hden : 0 < (QIv.add (QIv.const 1)
      (QIv.mul (QIv.const Da) (QIv.expNeg 8 (QIv.divPos (QIv.const g) T)))).lo) :
    (arrhUIv g Da T).mem (arrhU (g : ℝ) (Da : ℝ) t) := by
  have ha := mem_arrhA_iv (g := g) (Da := Da) hg hT hTpos
  exact QIv.mem_divPos ha (QIv.mem_add (QIv.mem_const 1) ha) hden

lemma mem_arrhDU_iv {g Da : ℚ} {T : QIv} {t : ℝ}
    (hg : 0 ≤ g) (hT : T.mem t) (hTpos : 0 < T.lo)
    (hT2pos : 0 < (QIv.mul T T).lo)
    (hden : 0 < (QIv.add (QIv.const 1)
      (QIv.mul (QIv.const Da) (QIv.expNeg 8 (QIv.divPos (QIv.const g) T)))).lo) :
    (arrhDUIv g Da T).mem (((g : ℝ) / t ^ 2) * arrhU (g : ℝ) (Da : ℝ) t * (1 - arrhU (g : ℝ) (Da : ℝ) t)) := by
  have hu := mem_arrhU_iv (g := g) (Da := Da) hg hT hTpos hden
  have ht2 : (QIv.mul T T).mem (t ^ 2) := by simpa [sq] using QIv.mem_mul hT hT
  have hinv := QIv.mem_invPos ht2 hT2pos
  have hgt2 : (QIv.mul (QIv.const g) (QIv.invPos (QIv.mul T T))).mem ((g : ℝ) / t ^ 2) := by
    rw [div_eq_mul_inv]; exact QIv.mem_mul (QIv.mem_const g) hinv
  exact QIv.mem_mul (QIv.mem_mul hgt2 hu) (QIv.mem_sub (QIv.mem_const 1) hu)

private lemma hasDerivAt_arrhDU (γ Da : ℝ) {T : ℝ} (hDa : 0 < Da) (hT : T ≠ 0) :
    HasDerivAt (fun t : ℝ => (γ / t ^ 2) * arrhU γ Da t * (1 - arrhU γ Da t))
      ((γ / T ^ 3) * arrhU γ Da T * (1 - arrhU γ Da T) * ((γ / T) * (1 - 2 * arrhU γ Da T) - 2)) T := by
  have h := (hasDerivAt_arrh1G_deriv 1 γ Da hDa hT).const_sub 1
  have hfun : (fun t : ℝ => 1 - (1 - 1 * (γ / t ^ 2) * arrhU γ Da t * (1 - arrhU γ Da t))) =
      fun t : ℝ => (γ / t ^ 2) * arrhU γ Da t * (1 - arrhU γ Da t) := by ext t; ring
  rw [hfun] at h
  exact h.congr_deriv (by ring)

def arrhD2UIv (g Da : ℚ) (T : QIv) : QIv :=
  let u := arrhUIv g Da T
  let T3 := QIv.mul (QIv.mul T T) T
  let fac := QIv.sub (QIv.mul (QIv.divPos (QIv.const g) T)
    (QIv.sub (QIv.const 1) (QIv.mul (QIv.const 2) u))) (QIv.const 2)
  QIv.mul (QIv.mul (QIv.mul (QIv.divPos (QIv.const g) T3) u) (QIv.sub (QIv.const 1) u)) fac

private lemma mem_arrhD2U_iv {g Da : ℚ} {T : QIv} {t : ℝ}
    (hg : 0 ≤ g) (hT : T.mem t) (hTpos : 0 < T.lo)
    (hT3pos : 0 < (QIv.mul (QIv.mul T T) T).lo)
    (hden : 0 < (QIv.add (QIv.const 1)
      (QIv.mul (QIv.const Da) (QIv.expNeg 8 (QIv.divPos (QIv.const g) T)))).lo) :
    (arrhD2UIv g Da T).mem (((g : ℝ) / t ^ 3) * arrhU (g : ℝ) (Da : ℝ) t *
      (1 - arrhU (g : ℝ) (Da : ℝ) t) * (((g : ℝ) / t) * (1 - 2 * arrhU (g : ℝ) (Da : ℝ) t) - 2)) := by
  have hu := mem_arrhU_iv (g := g) (Da := Da) hg hT hTpos hden
  have ht2 : (QIv.mul T T).mem (t ^ 2) := by simpa [sq] using QIv.mem_mul hT hT
  have ht3 : (QIv.mul (QIv.mul T T) T).mem (t ^ 3) := by
    have h := QIv.mem_mul ht2 hT; rwa [show t ^ 2 * t = t ^ 3 by ring] at h
  have hgt3 := QIv.mem_divPos (QIv.mem_const g) ht3 hT3pos
  have hgt := QIv.mem_divPos (QIv.mem_const g) hT hTpos
  have hfac := QIv.mem_sub (QIv.mem_mul hgt (QIv.mem_sub (QIv.mem_const 1) (QIv.mem_mul (QIv.mem_const 2) hu)))
    (QIv.mem_const 2)
  have hm := QIv.mem_mul (QIv.mem_mul (QIv.mem_mul hgt3 hu) (QIv.mem_sub (QIv.mem_const 1) hu)) hfac
  simpa [arrhD2UIv] using hm

/-! #### 1D Bistable witness & 2 nondegenerate folds at `(Tc, B, γ, Da) = (1, 2, 10, 150)` -/

def arrh1GIv (Tc : ℚ) (T : QIv) : QIv :=
  QIv.sub (QIv.sub T (QIv.const Tc)) (QIv.mul (QIv.const 2) (arrhUIv 10 150 T))

def arrh1dGIv (T : QIv) : QIv :=
  QIv.sub (QIv.const 1) (QIv.mul (QIv.const 2) (arrhDUIv 10 150 T))

def arrh1d2GIv (T : QIv) : QIv :=
  QIv.mul (QIv.const (-2)) (arrhD2UIv 10 150 T)

def checkArrh1Root (lo hi : ℚ) (stable : Bool) : Bool :=
  let I : QIv := ⟨lo, hi⟩
  let aLo := QIv.mul (QIv.const 150) (QIv.expNeg 8 (QIv.divPos (QIv.const 10) (QIv.const lo)))
  let aHi := QIv.mul (QIv.const 150) (QIv.expNeg 8 (QIv.divPos (QIv.const 10) (QIv.const hi)))
  let aI := QIv.mul (QIv.const 150) (QIv.expNeg 8 (QIv.divPos (QIv.const 10) I))
  let gLo := arrh1GIv 1 (QIv.const lo)
  let gHi := arrh1GIv 1 (QIv.const hi)
  let dg := arrh1dGIv I
  decide (0 < lo ∧ lo < hi ∧
    0 < (QIv.add (QIv.const 1) aLo).lo ∧ 0 < (QIv.add (QIv.const 1) aHi).lo ∧
    0 < (QIv.add (QIv.const 1) aI).lo ∧ 0 < (QIv.mul I I).lo) &&
  if stable then decide (gLo.hi < 0 ∧ 0 < gHi.lo ∧ 0 < dg.lo)
  else decide (0 < gLo.lo ∧ gHi.hi < 0 ∧ dg.hi < 0)

def checkArrh1Fold (lo hi : ℚ) (posToNeg : Bool) : Bool :=
  let I : QIv := ⟨lo, hi⟩
  let aLo := QIv.mul (QIv.const 150) (QIv.expNeg 8 (QIv.divPos (QIv.const 10) (QIv.const lo)))
  let aHi := QIv.mul (QIv.const 150) (QIv.expNeg 8 (QIv.divPos (QIv.const 10) (QIv.const hi)))
  let aI := QIv.mul (QIv.const 150) (QIv.expNeg 8 (QIv.divPos (QIv.const 10) I))
  let dgLo := arrh1dGIv (QIv.const lo)
  let dgHi := arrh1dGIv (QIv.const hi)
  let d2gI := arrh1d2GIv I
  let tcI := arrh1GIv 0 I
  decide (0 < lo ∧ lo < hi ∧ 0 < tcI.lo ∧
    0 < (QIv.add (QIv.const 1) aLo).lo ∧ 0 < (QIv.add (QIv.const 1) aHi).lo ∧
    0 < (QIv.add (QIv.const 1) aI).lo ∧
    0 < (QIv.mul (QIv.const lo) (QIv.const lo)).lo ∧
    0 < (QIv.mul (QIv.const hi) (QIv.const hi)).lo ∧
    0 < (QIv.mul (QIv.mul I I) I).lo) &&
  if posToNeg then decide (0 < dgLo.lo ∧ dgHi.hi < 0 ∧ d2gI.hi < 0)
  else decide (dgLo.hi < 0 ∧ 0 < dgHi.lo ∧ 0 < d2gI.lo)

private lemma mem_arrh1G_iv {Tc : ℚ} {I : QIv} {t : ℝ} (hI : I.mem t) (hIpos : 0 < I.lo)
    (hd : 0 < (QIv.add (QIv.const 1) (QIv.mul (QIv.const 150) (QIv.expNeg 8 (QIv.divPos (QIv.const 10) I)))).lo) :
    (arrh1GIv Tc I).mem (arrh1G (Tc : ℝ) 2 10 150 t) := by
  have hu := mem_arrhU_iv (g := 10) (Da := 150) (by norm_num) hI hIpos hd
  have h := QIv.mem_sub (QIv.mem_sub hI (QIv.mem_const Tc)) (QIv.mem_mul (QIv.mem_const 2) hu)
  have heq : t - (Tc : ℝ) - ((2 : ℚ) : ℝ) * arrhU ((10 : ℚ) : ℝ) ((150 : ℚ) : ℝ) t =
      arrh1G (Tc : ℝ) 2 10 150 t := by unfold arrh1G; norm_num
  rwa [heq] at h

private lemma mem_arrh1dG_iv {I : QIv} {t : ℝ} (hI : I.mem t) (hIpos : 0 < I.lo)
    (hI2 : 0 < (QIv.mul I I).lo)
    (hd : 0 < (QIv.add (QIv.const 1) (QIv.mul (QIv.const 150) (QIv.expNeg 8 (QIv.divPos (QIv.const 10) I)))).lo) :
    (arrh1dGIv I).mem (1 - 2 * (10 / t ^ 2) * arrhU 10 150 t * (1 - arrhU 10 150 t)) := by
  have hdu := mem_arrhDU_iv (g := 10) (Da := 150) (by norm_num) hI hIpos hI2 hd
  have h := QIv.mem_sub (QIv.mem_const 1) (QIv.mem_mul (QIv.mem_const 2) hdu)
  have heq : ((1 : ℚ) : ℝ) - ((2 : ℚ) : ℝ) * (((10 : ℚ) : ℝ) / t ^ 2 *
      arrhU ((10 : ℚ) : ℝ) ((150 : ℚ) : ℝ) t * (1 - arrhU ((10 : ℚ) : ℝ) ((150 : ℚ) : ℝ) t)) =
      1 - 2 * (10 / t ^ 2) * arrhU 10 150 t * (1 - arrhU 10 150 t) := by norm_num; ring
  rwa [heq] at h

private lemma arrh1_root_of_check {lo hi : ℚ} {stable : Bool}
    (hok : checkArrh1Root lo hi stable = true) :
    ∃ T : ℝ, (lo : ℝ) ≤ T ∧ T ≤ (hi : ℝ) ∧ 0 < T ∧
      arrh1RHS 1 2 10 150 T = 0 ∧
      (stable = true → deriv (arrh1RHS 1 2 10 150) T < 0) ∧
      (stable = false → 0 < deriv (arrh1RHS 1 2 10 150) T) := by
  unfold checkArrh1Root at hok
  rw [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hlo0, hlohi, hdLo, hdHi, hdI, hI2⟩, hcond⟩
  have hloR : (0 : ℝ) < (lo : ℝ) := by exact_mod_cast hlo0
  have hlohiR : (lo : ℝ) < (hi : ℝ) := by exact_mod_cast hlohi
  have hcont : ContinuousOn (arrh1G 1 2 10 150) (Set.Icc (lo : ℝ) (hi : ℝ)) := fun t ht =>
    (hasDerivAt_arrh1G 1 2 10 150 (by norm_num) (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hgLo := mem_arrh1G_iv (Tc := 1) (QIv.mem_const lo) hlo0 hdLo
  have hgHi := mem_arrh1G_iv (Tc := 1) (QIv.mem_const hi) (lt_trans hlo0 hlohi) hdHi
  have hderiv_rhs : ∀ t : ℝ, 0 < t →
      deriv (arrh1RHS 1 2 10 150) t = -(1 - 2 * (10 / t ^ 2) * arrhU 10 150 t * (1 - arrhU 10 150 t)) := by
    intro t ht
    have hfun : arrh1RHS 1 2 10 150 = fun s => -arrh1G 1 2 10 150 s := by
      ext s; unfold arrh1RHS arrh1G; ring
    rw [hfun]
    exact (hasDerivAt_arrh1G 1 2 10 150 (by norm_num) (ne_of_gt ht)).neg.deriv
  cases stable with
  | true =>
    simp only [↓reduceIte, decide_eq_true_eq] at hcond
    have hneg : arrh1G 1 2 10 150 (lo : ℝ) < 0 := by
      have := QIv.neg_of_hi_neg hgLo hcond.1; norm_num at this; exact this
    have hpos : 0 < arrh1G 1 2 10 150 (hi : ℝ) := by
      have := QIv.pos_of_lo_pos hgHi hcond.2.1; norm_num at this; exact this
    rcases intermediate_value_Icc (le_of_lt hlohiR) hcont ⟨le_of_lt hneg, le_of_lt hpos⟩ with ⟨T, hTmem, hG0⟩
    have hTpos : 0 < T := by linarith [hTmem.1]
    have hdg := mem_arrh1dG_iv (I := ⟨lo, hi⟩) hTmem hlo0 hI2 hdI
    have hdg_pos : 0 < 1 - 2 * (10 / T ^ 2) * arrhU 10 150 T * (1 - arrhU 10 150 T) :=
      QIv.pos_of_lo_pos hdg hcond.2.2
    have hR0 : arrh1RHS 1 2 10 150 T = 0 := by unfold arrh1RHS; unfold arrh1G at hG0; linarith
    refine ⟨T, hTmem.1, hTmem.2, hTpos, hR0,
      fun _ => by rw [hderiv_rhs T hTpos]; linarith, fun h => Bool.noConfusion h⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcond
    have hpos : 0 < arrh1G 1 2 10 150 (lo : ℝ) := by
      have := QIv.pos_of_lo_pos hgLo hcond.1; norm_num at this; exact this
    have hneg : arrh1G 1 2 10 150 (hi : ℝ) < 0 := by
      have := QIv.neg_of_hi_neg hgHi hcond.2.1; norm_num at this; exact this
    rcases intermediate_value_Icc' (le_of_lt hlohiR) hcont ⟨le_of_lt hneg, le_of_lt hpos⟩ with ⟨T, hTmem, hG0⟩
    have hTpos : 0 < T := by linarith [hTmem.1]
    have hdg := mem_arrh1dG_iv (I := ⟨lo, hi⟩) hTmem hlo0 hI2 hdI
    have hdg_neg : 1 - 2 * (10 / T ^ 2) * arrhU 10 150 T * (1 - arrhU 10 150 T) < 0 :=
      QIv.neg_of_hi_neg hdg hcond.2.2
    have hR0 : arrh1RHS 1 2 10 150 T = 0 := by unfold arrh1RHS; unfold arrh1G at hG0; linarith
    refine ⟨T, hTmem.1, hTmem.2, hTpos, hR0,
      fun h => Bool.noConfusion h, fun _ => by rw [hderiv_rhs T hTpos]; linarith⟩

private lemma arrh1_fold_of_check {lo hi : ℚ} {posToNeg : Bool}
    (hok : checkArrh1Fold lo hi posToNeg = true) :
    ∃ T Tc : ℝ, (lo : ℝ) ≤ T ∧ T ≤ (hi : ℝ) ∧ 0 < T ∧ 0 < Tc ∧
      arrh1RHS Tc 2 10 150 T = 0 ∧ deriv (arrh1RHS Tc 2 10 150) T = 0 ∧
      deriv (deriv (arrh1RHS Tc 2 10 150)) T ≠ 0 ∧
      deriv (fun tc => arrh1RHS tc 2 10 150 T) Tc = 1 := by
  unfold checkArrh1Fold at hok
  rw [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hlo0, hlohi, htcPos, hdLo, hdHi, hdI, hlo2, hhi2, hI3⟩, hcond⟩
  have hlohiR : (lo : ℝ) < (hi : ℝ) := by exact_mod_cast hlohi
  let g1 : ℝ → ℝ := fun t => 1 - 2 * (10 / t ^ 2) * arrhU 10 150 t * (1 - arrhU 10 150 t)
  have hcont : ContinuousOn g1 (Set.Icc (lo : ℝ) (hi : ℝ)) := fun t ht =>
    (hasDerivAt_arrh1G_deriv 2 10 150 (by norm_num)
      (ne_of_gt (by
        have hloR : (0 : ℝ) < (lo : ℝ) := by exact_mod_cast hlo0
        linarith [ht.1]))).continuousAt.continuousWithinAt
  have hdgLo := mem_arrh1dG_iv (QIv.mem_const lo) hlo0 hlo2 hdLo
  have hdgHi := mem_arrh1dG_iv (QIv.mem_const hi) (lt_trans hlo0 hlohi) hhi2 hdHi
  have hex : ∃ T ∈ Set.Icc (lo : ℝ) (hi : ℝ), g1 T = 0 := by
    cases posToNeg with
    | true =>
      simp only [↓reduceIte, decide_eq_true_eq] at hcond
      exact intermediate_value_Icc' (le_of_lt hlohiR) hcont
        ⟨le_of_lt (QIv.neg_of_hi_neg hdgHi hcond.2.1), le_of_lt (QIv.pos_of_lo_pos hdgLo hcond.1)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcond
      exact intermediate_value_Icc (le_of_lt hlohiR) hcont
        ⟨le_of_lt (QIv.neg_of_hi_neg hdgLo hcond.1), le_of_lt (QIv.pos_of_lo_pos hdgHi hcond.2.1)⟩
  rcases hex with ⟨T, hTmem, hg0⟩
  have hTpos : 0 < T := by
    have hloR : (0 : ℝ) < (lo : ℝ) := by exact_mod_cast hlo0
    linarith [hTmem.1]
  let Tc : ℝ := arrh1G 0 2 10 150 T
  have hTc_mem := mem_arrh1G_iv (Tc := 0) (I := ⟨lo, hi⟩) hTmem hlo0 hdI
  have hTc_pos : 0 < Tc := by
    have := QIv.pos_of_lo_pos hTc_mem htcPos; simpa [Tc] using this
  have hderiv_fn : deriv (arrh1RHS Tc 2 10 150) =ᶠ[nhds T] fun s => -g1 s := by
    filter_upwards [lt_mem_nhds hTpos] with s hs
    have hfun : arrh1RHS Tc 2 10 150 = -arrh1G Tc 2 10 150 := by
      ext t; simp only [Pi.neg_apply, arrh1RHS, arrh1G]; ring
    rw [hfun, (hasDerivAt_arrh1G Tc 2 10 150 (by norm_num) (ne_of_gt hs)).neg.deriv]
  have hderiv : deriv (arrh1RHS Tc 2 10 150) T = 0 := by
    rw [hderiv_fn.eq_of_nhds, hg0, neg_zero]
  have hd2_ne : deriv (deriv (arrh1RHS Tc 2 10 150)) T ≠ 0 := by
    have hneg : (fun s : ℝ => -g1 s) = -g1 := rfl
    rw [hderiv_fn.deriv_eq, hneg, (hasDerivAt_arrh1G_deriv 2 10 150 (by norm_num) (ne_of_gt hTpos)).neg.deriv]
    have hd2u := mem_arrhD2U_iv (g := 10) (Da := 150) (by norm_num) hTmem hlo0 hI3 hdI
    have hd2g_raw := QIv.mem_mul (QIv.mem_const (-2)) hd2u
    have heq : ((-2 : ℚ) : ℝ) * (((10 : ℚ) : ℝ) / T ^ 3 * arrhU ((10 : ℚ) : ℝ) ((150 : ℚ) : ℝ) T *
        (1 - arrhU ((10 : ℚ) : ℝ) ((150 : ℚ) : ℝ) T) *
        (((10 : ℚ) : ℝ) / T * (1 - 2 * arrhU ((10 : ℚ) : ℝ) ((150 : ℚ) : ℝ) T) - 2)) =
        -2 * (10 / T ^ 3) * arrhU 10 150 T * (1 - arrhU 10 150 T) *
          ((10 / T) * (1 - 2 * arrhU 10 150 T) - 2) := by norm_num; ring
    have hd2g : (arrh1d2GIv ⟨lo, hi⟩).mem
        (-2 * (10 / T ^ 3) * arrhU 10 150 T * (1 - arrhU 10 150 T) *
          ((10 / T) * (1 - 2 * arrhU 10 150 T) - 2)) := by
      simpa [arrh1d2GIv, heq] using hd2g_raw
    cases posToNeg with
    | true =>
      simp only [↓reduceIte, decide_eq_true_eq] at hcond
      have hlt := QIv.neg_of_hi_neg hd2g hcond.2.2
      linarith
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcond
      have hgt := QIv.pos_of_lo_pos hd2g hcond.2.2
      linarith
  have hparam : deriv (fun tc => arrh1RHS tc 2 10 150 T) Tc = 1 := by
    have hfun : (fun tc => arrh1RHS tc 2 10 150 T) =
        fun tc => tc + (-T + 2 * arrhU 10 150 T) := by ext tc; unfold arrh1RHS; ring
    rw [hfun]
    exact ((hasDerivAt_id Tc).add_const (-T + 2 * arrhU 10 150 T)).deriv
  exact ⟨T, Tc, hTmem.1, hTmem.2, hTpos, hTc_pos, by dsimp [Tc, arrh1RHS, arrh1G]; ring,
    hderiv, hd2_ne, hparam⟩

private lemma cert_1D_E1 : checkArrh1Root 1 (21/20) true = true := by decide +kernel
private lemma cert_1D_E2 : checkArrh1Root (197/100) (199/100) false = true := by decide +kernel
private lemma cert_1D_E3 : checkArrh1Root (239/100) (12/5) true = true := by decide +kernel
private lemma cert_1D_F1 : checkArrh1Fold (7/5) (71/50) true = true := by decide +kernel
private lemma cert_1D_F2 : checkArrh1Fold (109/50) (11/5) false = true := by decide +kernel

/-- Certified exact bistability (EXACTLY 3 positive steady states: 2 stable, 1 unstable)
    and 2 certified nondegenerate 1D saddle-node (fold) bifurcations (`f = 0`, `f_T = 0`,
    `f_{TT} ≠ 0`, `f_{Tc} = 1 ≠ 0`) for the 1-reaction Arrhenius CSTR at `(Tc, B, γ, Da) = (1, 2, 10, 150)`. -/
theorem arrhenius_1rxn_bistable_3_and_folds :
    (∃ T1 T2 T3 : ℝ, 0 < T1 ∧ T1 < T2 ∧ T2 < T3 ∧
      (∀ T : ℝ, 0 < T → (arrh1RHS 1 2 10 150 T = 0 ↔ T = T1 ∨ T = T2 ∨ T = T3)) ∧
      deriv (arrh1RHS 1 2 10 150) T1 < 0 ∧
      0 < deriv (arrh1RHS 1 2 10 150) T2 ∧
      deriv (arrh1RHS 1 2 10 150) T3 < 0) ∧
    (∃ Tf1 Tc1 Tf2 Tc2 : ℝ, 0 < Tf1 ∧ Tf1 < Tf2 ∧ 0 < Tc1 ∧ 0 < Tc2 ∧
      arrh1RHS Tc1 2 10 150 Tf1 = 0 ∧ deriv (arrh1RHS Tc1 2 10 150) Tf1 = 0 ∧
      deriv (deriv (arrh1RHS Tc1 2 10 150)) Tf1 ≠ 0 ∧
      deriv (fun tc => arrh1RHS tc 2 10 150 Tf1) Tc1 = 1 ∧
      arrh1RHS Tc2 2 10 150 Tf2 = 0 ∧ deriv (arrh1RHS Tc2 2 10 150) Tf2 = 0 ∧
      deriv (deriv (arrh1RHS Tc2 2 10 150)) Tf2 ≠ 0 ∧
      deriv (fun tc => arrh1RHS tc 2 10 150 Tf2) Tc2 = 1) := by
  rcases arrh1_root_of_check cert_1D_E1 with ⟨T1, _, h1hi, h1pos, hz1, hs1, _⟩
  rcases arrh1_root_of_check cert_1D_E2 with ⟨T2, h2lo, h2hi, _, hz2, _, hs2⟩
  rcases arrh1_root_of_check cert_1D_E3 with ⟨T3, h3lo, _, _, hz3, hs3, _⟩
  rcases arrh1_fold_of_check cert_1D_F1 with ⟨Tf1, Tc1, _, hf1hi, hf1pos, htc1, hfz1, hfd1, hfd2_1, hfp1⟩
  rcases arrh1_fold_of_check cert_1D_F2 with ⟨Tf2, Tc2, hf2lo, _, _, htc2, hfz2, hfd2, hfd2_2, hfp2⟩
  push_cast at h1hi h2lo h2hi h3lo hf1hi hf2lo
  have h12 : T1 < T2 := by linarith
  have h23 : T2 < T3 := by linarith
  have hG_of_R : ∀ T : ℝ, arrh1RHS 1 2 10 150 T = 0 → arrh1G 1 2 10 150 T = 0 := by
    intro T hR; unfold arrh1G; unfold arrh1RHS at hR; linarith
  have hexact : ∀ T : ℝ, 0 < T → (arrh1RHS 1 2 10 150 T = 0 ↔ T = T1 ∨ T = T2 ∨ T = T3) := by
    intro T hT
    constructor
    · intro hRT
      by_contra hne
      push Not at hne
      rcases hne with ⟨hn1, hn2, hn3⟩
      rcases lt_or_gt_of_ne hn1 with hlt1 | hgt1
      · exact arrhenius_1rxn_at_most_3 (by norm_num) (by norm_num) (by norm_num)
          hT hlt1 h12 h23 (hG_of_R T hRT) (hG_of_R T1 hz1) (hG_of_R T2 hz2) (hG_of_R T3 hz3)
      · rcases lt_or_gt_of_ne hn2 with hlt2 | hgt2
        · exact arrhenius_1rxn_at_most_3 (by norm_num) (by norm_num) (by norm_num)
            h1pos hgt1 hlt2 h23 (hG_of_R T1 hz1) (hG_of_R T hRT) (hG_of_R T2 hz2) (hG_of_R T3 hz3)
        · rcases lt_or_gt_of_ne hn3 with hlt3 | hgt3
          · exact arrhenius_1rxn_at_most_3 (by norm_num) (by norm_num) (by norm_num)
              h1pos h12 hgt2 hlt3 (hG_of_R T1 hz1) (hG_of_R T2 hz2) (hG_of_R T hRT) (hG_of_R T3 hz3)
          · exact arrhenius_1rxn_at_most_3 (by norm_num) (by norm_num) (by norm_num)
              h1pos h12 h23 hgt3 (hG_of_R T1 hz1) (hG_of_R T2 hz2) (hG_of_R T3 hz3) (hG_of_R T hRT)
    · rintro (rfl | rfl | rfl)
      · exact hz1
      · exact hz2
      · exact hz3
  exact ⟨⟨T1, T2, T3, h1pos, h12, h23, hexact, hs1 rfl, hs2 rfl, hs3 rfl⟩,
         ⟨Tf1, Tc1, Tf2, Tc2, hf1pos, by linarith, htc1, htc2,
          hfz1, hfd1, hfd2_1, hfp1, hfz2, hfd2, hfd2_2, hfp2⟩⟩

/-! ### 3. 2-reaction consecutive 3D Arrhenius CSTR (`A → B → C`): tristability + 4 folds -/

/-- Physical 3D ODE vector field for the consecutive Arrhenius CSTR `A → B → C`
    at `(B1, B2, γ1, γ2, Da1, Da2) = (2, 4, 20, 60, 22000, 163000)` with coolant `Tc`. -/
noncomputable def arrh3DRHS (Tc : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => match i with
    | ⟨0, _⟩ => 1 - x 0 - arrhA 20 22000 (x 2) * x 0
    | ⟨1, _⟩ => arrhA 20 22000 (x 2) * x 0 - x 1 - arrhA 60 163000 (x 2) * x 1
    | ⟨2, _⟩ => Tc - x 2 + 2 * arrhA 20 22000 (x 2) * x 0 + 4 * arrhA 60 163000 (x 2) * x 1

/-- Explicit 3x3 Jacobian matrix of `arrh3DRHS Tc` at state `x = (x1, x2, T)`. -/
noncomputable def arrh3DJac (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a1 := arrhA 20 22000 (x 2)
  let a2 := arrhA 60 163000 (x 2)
  let r1 := a1 * (20 / x 2 ^ 2) * x 0
  let r2 := a2 * (60 / x 2 ^ 2) * x 1
  !![-(1 + a1), 0, -r1;
     a1, -(1 + a2), r1 - r2;
     2 * a1, 4 * a2, 2 * r1 + 4 * r2 - 1]

/-- Reduced steady-state state lifting `T ↦ (x1(T), x2(T), T)` for the 3D CSTR. -/
noncomputable def arrh3DState (T : ℝ) : Fin 3 → ℝ :=
  let a1 := arrhA 20 22000 T
  let a2 := arrhA 60 163000 T
  ![1 / (1 + a1), a1 / ((1 + a1) * (1 + a2)), T]

/-- Reduced scalar thermal balance `F3(Tc, T) = T - Tc - u1 * (2 + 4 * u2)`. -/
noncomputable def arrh3DF (Tc T : ℝ) : ℝ :=
  let u1 := arrhU 20 22000 T
  let u2 := arrhU 60 163000 T
  T - Tc - u1 * (2 + 4 * u2)

/-- Exact derivative `F3'(T) = 1 - u1'*(2 + 4*u2) - 4*u1*u2'`. -/
noncomputable def arrh3DdF (T : ℝ) : ℝ :=
  let u1 := arrhU 20 22000 T
  let u2 := arrhU 60 163000 T
  let du1 := (20 / T ^ 2) * u1 * (1 - u1)
  let du2 := (60 / T ^ 2) * u2 * (1 - u2)
  1 - (du1 * (2 + 4 * u2) + 4 * u1 * du2)

private lemma arrh3DState_0 (T : ℝ) : arrh3DState T 0 = 1 / (1 + arrhA 20 22000 T) := rfl
private lemma arrh3DState_1 (T : ℝ) :
    arrh3DState T 1 = arrhA 20 22000 T / ((1 + arrhA 20 22000 T) * (1 + arrhA 60 163000 T)) := rfl
private lemma arrh3DState_2 (T : ℝ) : arrh3DState T 2 = T := rfl

private lemma strictMono_of_lt_succ {n : ℕ} {f : Fin n → ℝ}
    (h : ∀ i : ℕ, (hi : i + 1 < n) → f ⟨i, Nat.lt_of_succ_lt hi⟩ < f ⟨i + 1, hi⟩) :
    StrictMono f := by
  intro a b hab
  have hb := b.2
  have hab' : a.1 < b.1 := hab
  have hrec : ∀ k : ℕ, (hk : a.1 + k + 1 < n) → f a < f ⟨a.1 + k + 1, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; exact h a.1 hk
    | succ k ih =>
      intro hk
      have hk' : a.1 + k + 1 < n := by omega
      exact lt_trans (ih hk') (h (a.1 + k + 1) hk)
  have hsub : b = ⟨a.1 + (b.1 - a.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
  rw [hsub]
  exact hrec (b.1 - a.1 - 1) (by omega)

private lemma hasFDerivAt_comp_proj {n : ℕ} {g : ℝ → ℝ} {g' : ℝ} {x : Fin n → ℝ} (i : Fin n)
    (hg : HasDerivAt g g' (x i)) :
    HasFDerivAt (fun y : Fin n → ℝ => g (y i))
      (g' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x :=
  HasDerivAt.comp_hasFDerivAt (f := fun y : Fin n → ℝ => y i) (h₂ := g) x hg
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt

/-- Mathlib's Fréchet derivative matrix `fderivMatrix (arrh3DRHS Tc) x` equals `arrh3DJac x`. -/
theorem fderivMatrix_arrh3D_eq (Tc : ℝ) {x : Fin 3 → ℝ} (hT : x 2 ≠ 0) :
    fderivMatrix (arrh3DRHS Tc) x = arrh3DJac x := by
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2
  have hp0 : HasFDerivAt (fun y : Fin 3 → ℝ => y 0) p0 x := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun y : Fin 3 → ℝ => y 1) p1 x := p1.hasFDerivAt
  have hp2 : HasFDerivAt (fun y : Fin 3 → ℝ => y 2) p2 x := p2.hasFDerivAt
  have ha1 : HasFDerivAt (fun y : Fin 3 → ℝ => arrhA 20 22000 (y 2))
      ((arrhA 20 22000 (x 2) * (20 / x 2 ^ 2)) • p2) x :=
    hasFDerivAt_comp_proj 2 (hasDerivAt_arrhA 20 22000 hT)
  have ha2 : HasFDerivAt (fun y : Fin 3 → ℝ => arrhA 60 163000 (y 2))
      ((arrhA 60 163000 (x 2) * (60 / x 2 ^ 2)) • p2) x :=
    hasFDerivAt_comp_proj 2 (hasDerivAt_arrhA 60 163000 hT)
  have hmul1 : HasFDerivAt (fun y : Fin 3 → ℝ => arrhA 20 22000 (y 2) * y 0)
      (arrhA 20 22000 (x 2) • p0 + (arrhA 20 22000 (x 2) * (20 / x 2 ^ 2) * x 0) • p2) x := by
    convert ha1.mul hp0 using 1
    ext v; simp [p0, p2]; ring
  have hmul2 : HasFDerivAt (fun y : Fin 3 → ℝ => arrhA 60 163000 (y 2) * y 1)
      (arrhA 60 163000 (x 2) • p1 + (arrhA 60 163000 (x 2) * (60 / x 2 ^ 2) * x 1) • p2) x := by
    convert ha2.mul hp1 using 1
    ext v; simp [p1, p2]; ring
  have hc0 : HasFDerivAt (fun y => arrh3DRHS Tc y 0)
      (arrh3DJac x 0 0 • p0 + arrh3DJac x 0 1 • p1 + arrh3DJac x 0 2 • p2) x := by
    have h := ((hasFDerivAt_const (1 : ℝ) x).sub hp0).sub hmul1
    have hfun : (fun y : Fin 3 → ℝ => arrh3DRHS Tc y 0) =
        ((fun _ => (1 : ℝ)) - (fun y => y 0)) - (fun y => arrhA 20 22000 (y 2) * y 0) := by
      ext y; rfl
    have hder : arrh3DJac x 0 0 • p0 + arrh3DJac x 0 1 • p1 + arrh3DJac x 0 2 • p2 =
        ((0 - p0) - (arrhA 20 22000 (x 2) • p0 + (arrhA 20 22000 (x 2) * (20 / x 2 ^ 2) * x 0) • p2)) := by
      ext v
      simp only [arrh3DJac, p0, p1, p2, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hfun, hder]; exact h
  have hc1 : HasFDerivAt (fun y => arrh3DRHS Tc y 1)
      (arrh3DJac x 1 0 • p0 + arrh3DJac x 1 1 • p1 + arrh3DJac x 1 2 • p2) x := by
    have h := (hmul1.sub hp1).sub hmul2
    have hfun : (fun y : Fin 3 → ℝ => arrh3DRHS Tc y 1) =
        ((fun y => arrhA 20 22000 (y 2) * y 0) - (fun y => y 1)) - (fun y => arrhA 60 163000 (y 2) * y 1) := by
      ext y; rfl
    have hder : arrh3DJac x 1 0 • p0 + arrh3DJac x 1 1 • p1 + arrh3DJac x 1 2 • p2 =
        (((arrhA 20 22000 (x 2) • p0 + (arrhA 20 22000 (x 2) * (20 / x 2 ^ 2) * x 0) • p2) - p1) -
          (arrhA 60 163000 (x 2) • p1 + (arrhA 60 163000 (x 2) * (60 / x 2 ^ 2) * x 1) • p2)) := by
      ext v
      simp only [arrh3DJac, p0, p1, p2, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hfun, hder]; exact h
  have hc2 : HasFDerivAt (fun y => arrh3DRHS Tc y 2)
      (arrh3DJac x 2 0 • p0 + arrh3DJac x 2 1 • p1 + arrh3DJac x 2 2 • p2) x := by
    have h := (((hasFDerivAt_const Tc x).sub hp2).add
      (hmul1.const_mul 2)).add (hmul2.const_mul 4)
    have hfun : (fun y : Fin 3 → ℝ => arrh3DRHS Tc y 2) =
        (((fun _ => Tc) - (fun y => y 2)) + (fun y => 2 * (arrhA 20 22000 (y 2) * y 0))) +
          (fun y => 4 * (arrhA 60 163000 (y 2) * y 1)) := by
      ext y; simp only [arrh3DRHS, Pi.add_apply, Pi.sub_apply]; ring
    have hder : arrh3DJac x 2 0 • p0 + arrh3DJac x 2 1 • p1 + arrh3DJac x 2 2 • p2 =
        (((0 - p2) + (2 : ℝ) • (arrhA 20 22000 (x 2) • p0 + (arrhA 20 22000 (x 2) * (20 / x 2 ^ 2) * x 0) • p2)) +
          (4 : ℝ) • (arrhA 60 163000 (x 2) • p1 + (arrhA 60 163000 (x 2) * (60 / x 2 ^ 2) * x 1) • p2)) := by
      ext v
      simp only [arrh3DJac, p0, p1, p2, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hfun, hder]; exact h
  have hpi : HasFDerivAt (arrh3DRHS Tc)
      (ContinuousLinearMap.pi fun i =>
        arrh3DJac x i 0 • p0 + arrh3DJac x i 1 • p1 + arrh3DJac x i 2 • p2) x := by
    refine hasFDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  rw [fderivMatrix]
  ext i j
  change fderiv ℝ (arrh3DRHS Tc) x (Pi.single j 1) i = arrh3DJac x i j
  rw [hpi.fderiv]
  fin_cases i <;> fin_cases j <;> simp [p0, p1, p2]

/-- Exact 3x3 Schur-complement identity: `-(arrh3DJac (arrh3DState T)).det = (1 + a1)(1 + a2) F3'(T)`. -/
lemma arrh3D_schur_det (T : ℝ) :
    -(arrh3DJac (arrh3DState T)).det =
      (1 + arrhA 20 22000 T) * (1 + arrhA 60 163000 T) * arrh3DdF T := by
  have h1 : 1 + arrhA 20 22000 T ≠ 0 := by linarith [arrhA_pos (γ := 20) (T := T) (by norm_num : (0 : ℝ) < 22000)]
  have h2 : 1 + arrhA 60 163000 T ≠ 0 := by linarith [arrhA_pos (γ := 60) (T := T) (by norm_num : (0 : ℝ) < 163000)]
  simp only [arrh3DJac, arrh3DState_0, arrh3DState_1, arrh3DState_2, arrh3DdF, arrhU,
    Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  field_simp [h1, h2]
  ring

lemma arrh3DState_steady {Tc T : ℝ} (hF : arrh3DF Tc T = 0) :
    arrh3DRHS Tc (arrh3DState T) = 0 := by
  have h1 : 1 + arrhA 20 22000 T ≠ 0 := by linarith [arrhA_pos (γ := 20) (T := T) (by norm_num : (0 : ℝ) < 22000)]
  have h2 : 1 + arrhA 60 163000 T ≠ 0 := by linarith [arrhA_pos (γ := 60) (T := T) (by norm_num : (0 : ℝ) < 163000)]
  ext i
  fin_cases i
  · simp only [arrh3DRHS, arrh3DState_0, arrh3DState_1, arrh3DState_2, Pi.zero_apply]
    field_simp [h1]; ring
  · simp only [arrh3DRHS, arrh3DState_0, arrh3DState_1, arrh3DState_2, Pi.zero_apply]
    field_simp [h1, h2]; ring
  · simp only [arrh3DRHS, arrh3DState_0, arrh3DState_1, arrh3DState_2, Pi.zero_apply]
    unfold arrh3DF arrhU at hF
    field_simp [h1, h2] at hF ⊢; linear_combination -hF

/-! #### Kernel-decidable 3D root, 3x3 Routh-Hurwitz, and fold checkers -/

def arrh3DFIv (Tc : ℚ) (T : QIv) : QIv :=
  let u1 := arrhUIv 20 22000 T
  let u2 := arrhUIv 60 163000 T
  QIv.sub (QIv.sub T (QIv.const Tc)) (QIv.mul u1 (QIv.add (QIv.const 2) (QIv.mul (QIv.const 4) u2)))

def arrh3DdFIv (T : QIv) : QIv :=
  let u1 := arrhUIv 20 22000 T; let u2 := arrhUIv 60 163000 T
  let du1 := arrhDUIv 20 22000 T; let du2 := arrhDUIv 60 163000 T
  QIv.sub (QIv.const 1)
    (QIv.add (QIv.mul du1 (QIv.add (QIv.const 2) (QIv.mul (QIv.const 4) u2)))
             (QIv.mul (QIv.mul (QIv.const 4) u1) du2))

noncomputable def arrh3Dd2F (T : ℝ) : ℝ :=
  let u1 := arrhU 20 22000 T; let u2 := arrhU 60 163000 T
  let du1 := (20 / T ^ 2) * u1 * (1 - u1)
  let du2 := (60 / T ^ 2) * u2 * (1 - u2)
  let d2u1 := (20 / T ^ 3) * u1 * (1 - u1) * ((20 / T) * (1 - 2 * u1) - 2)
  let d2u2 := (60 / T ^ 3) * u2 * (1 - u2) * ((60 / T) * (1 - 2 * u2) - 2)
  -(d2u1 * (2 + 4 * u2) + 8 * du1 * du2 + 4 * u1 * d2u2)

private lemma hasDerivAt_arrh3DdF {T : ℝ} (hT : T ≠ 0) :
    HasDerivAt arrh3DdF (arrh3Dd2F T) T := by
  have hu1 := hasDerivAt_arrhU 20 22000 (by norm_num) hT
  have hu2 := hasDerivAt_arrhU 60 163000 (by norm_num) hT
  have hdu1 := hasDerivAt_arrhDU 20 22000 (by norm_num) hT
  have hdu2 := hasDerivAt_arrhDU 60 163000 (by norm_num) hT
  have hd := ((hdu1.mul ((hu2.const_mul 4).const_add 2)).add ((hu1.const_mul 4).mul hdu2)).const_sub 1
  have hfun : (fun t : ℝ => 1 - (((20 / t ^ 2) * arrhU 20 22000 t * (1 - arrhU 20 22000 t)) *
      (2 + 4 * arrhU 60 163000 t) +
      (4 * arrhU 20 22000 t) * ((60 / t ^ 2) * arrhU 60 163000 t * (1 - arrhU 60 163000 t)))) =
      arrh3DdF := by ext t; unfold arrh3DdF; ring
  rw [hfun] at hd
  exact hd.congr_deriv (by unfold arrh3Dd2F; ring)

def arrh3Dd2FIv (T : QIv) : QIv :=
  let u1 := arrhUIv 20 22000 T; let u2 := arrhUIv 60 163000 T
  let du1 := arrhDUIv 20 22000 T; let du2 := arrhDUIv 60 163000 T
  let d2u1 := arrhD2UIv 20 22000 T; let d2u2 := arrhD2UIv 60 163000 T
  QIv.neg (QIv.add
    (QIv.add (QIv.mul d2u1 (QIv.add (QIv.const 2) (QIv.mul (QIv.const 4) u2)))
             (QIv.mul (QIv.mul (QIv.const 8) du1) du2))
    (QIv.mul (QIv.mul (QIv.const 4) u1) d2u2))

def arrh3DC2Iv (T : QIv) : QIv :=
  let a1 := QIv.mul (QIv.const 22000) (QIv.expNeg 8 (QIv.divPos (QIv.const 20) T))
  let a2 := QIv.mul (QIv.const 163000) (QIv.expNeg 8 (QIv.divPos (QIv.const 60) T))
  let p1 := QIv.add (QIv.const 1) a1
  let p2 := QIv.add (QIv.const 1) a2
  let u1 := QIv.divPos a1 p1
  let u2 := QIv.divPos a2 p2
  let invT2 := QIv.invPos (QIv.mul T T)
  let r1 := QIv.mul (QIv.mul (QIv.const 20) invT2) u1
  let r2 := QIv.mul (QIv.mul (QIv.mul (QIv.const 60) invT2) u1) u2
  let d3 := QIv.sub (QIv.sub (QIv.const 1) (QIv.mul (QIv.const 2) r1)) (QIv.mul (QIv.const 4) r2)
  QIv.add (QIv.add (QIv.mul p1 p2)
      (QIv.add (QIv.mul p1 d3) (QIv.mul (QIv.mul (QIv.const 2) a1) r1)))
      (QIv.sub (QIv.mul p2 d3) (QIv.mul (QIv.mul (QIv.const 4) a2) (QIv.sub r1 r2)))

def arrh3DRHIv (T : QIv) : QIv × QIv × QIv :=
  let a1 := QIv.mul (QIv.const 22000) (QIv.expNeg 8 (QIv.divPos (QIv.const 20) T))
  let a2 := QIv.mul (QIv.const 163000) (QIv.expNeg 8 (QIv.divPos (QIv.const 60) T))
  let p1 := QIv.add (QIv.const 1) a1
  let p2 := QIv.add (QIv.const 1) a2
  let u1 := QIv.divPos a1 p1
  let u2 := QIv.divPos a2 p2
  let invT2 := QIv.invPos (QIv.mul T T)
  let r1 := QIv.mul (QIv.mul (QIv.const 20) invT2) u1
  let r2 := QIv.mul (QIv.mul (QIv.mul (QIv.const 60) invT2) u1) u2
  let d3 := QIv.sub (QIv.sub (QIv.const 1) (QIv.mul (QIv.const 2) r1)) (QIv.mul (QIv.const 4) r2)
  let c1 := QIv.add (QIv.add p1 p2) d3
  let c2 := QIv.add (QIv.add (QIv.mul p1 p2)
      (QIv.add (QIv.mul p1 d3) (QIv.mul (QIv.mul (QIv.const 2) a1) r1)))
      (QIv.sub (QIv.mul p2 d3) (QIv.mul (QIv.mul (QIv.const 4) a2) (QIv.sub r1 r2)))
  let c3 := QIv.mul (QIv.mul p1 p2) (arrh3DdFIv T)
  (c1, c3, QIv.sub (QIv.mul c1 c2) c3)

def checkArrh3DRoot (lo hi : ℚ) (stable : Bool) : Bool :=
  let I : QIv := ⟨lo, hi⟩
  let okDen (J : QIv) : Bool :=
    let a1 := QIv.mul (QIv.const 22000) (QIv.expNeg 8 (QIv.divPos (QIv.const 20) J))
    let a2 := QIv.mul (QIv.const 163000) (QIv.expNeg 8 (QIv.divPos (QIv.const 60) J))
    decide (0 < (QIv.add (QIv.const 1) a1).lo ∧ 0 < (QIv.add (QIv.const 1) a2).lo)
  let fLo := arrh3DFIv 1 (QIv.const lo)
  let fHi := arrh3DFIv 1 (QIv.const hi)
  let (c1, c3, h2) := arrh3DRHIv I
  decide (0 < lo ∧ lo < hi ∧ 0 < (QIv.mul I I).lo) &&
  okDen (QIv.const lo) && okDen (QIv.const hi) && okDen I &&
  if stable then decide (fLo.hi < 0 ∧ 0 < fHi.lo ∧ 0 < c1.lo ∧ 0 < c3.lo ∧ 0 < h2.lo)
  else decide (0 < fLo.lo ∧ fHi.hi < 0 ∧ c3.hi < 0)

def checkArrh3DFold (lo hi : ℚ) (posToNeg : Bool) : Bool :=
  let I : QIv := ⟨lo, hi⟩
  let okDen (J : QIv) : Bool :=
    let a1 := QIv.mul (QIv.const 22000) (QIv.expNeg 8 (QIv.divPos (QIv.const 20) J))
    let a2 := QIv.mul (QIv.const 163000) (QIv.expNeg 8 (QIv.divPos (QIv.const 60) J))
    decide (0 < (QIv.add (QIv.const 1) a1).lo ∧ 0 < (QIv.add (QIv.const 1) a2).lo)
  let dLo := arrh3DdFIv (QIv.const lo)
  let dHi := arrh3DdFIv (QIv.const hi)
  let d2I := arrh3Dd2FIv I
  let c2I := arrh3DC2Iv I
  let tcI := arrh3DFIv 0 I
  decide (0 < lo ∧ lo < hi ∧ 0 < tcI.lo ∧
    0 < (QIv.mul (QIv.const lo) (QIv.const lo)).lo ∧
    0 < (QIv.mul (QIv.const hi) (QIv.const hi)).lo ∧
    0 < (QIv.mul I I).lo ∧
    0 < (QIv.mul (QIv.mul I I) I).lo ∧
    0 < c2I.lo) &&
  okDen (QIv.const lo) && okDen (QIv.const hi) && okDen I &&
  if posToNeg then decide (0 < dLo.lo ∧ dHi.hi < 0 ∧ d2I.hi < 0)
  else decide (dLo.hi < 0 ∧ 0 < dHi.lo ∧ 0 < d2I.lo)

private lemma mem_arrh3DF_iv {Tc : ℚ} {I : QIv} {t : ℝ} (hI : I.mem t) (hIpos : 0 < I.lo)
    (h1 : 0 < (QIv.add (QIv.const 1) (QIv.mul (QIv.const 22000) (QIv.expNeg 8 (QIv.divPos (QIv.const 20) I)))).lo)
    (h2 : 0 < (QIv.add (QIv.const 1) (QIv.mul (QIv.const 163000) (QIv.expNeg 8 (QIv.divPos (QIv.const 60) I)))).lo) :
    (arrh3DFIv Tc I).mem (arrh3DF (Tc : ℝ) t) := by
  have hu1 := mem_arrhU_iv (g := 20) (Da := 22000) (by norm_num) hI hIpos h1
  have hu2 := mem_arrhU_iv (g := 60) (Da := 163000) (by norm_num) hI hIpos h2
  have h := QIv.mem_sub (QIv.mem_sub hI (QIv.mem_const Tc))
    (QIv.mem_mul hu1 (QIv.mem_add (QIv.mem_const 2) (QIv.mem_mul (QIv.mem_const 4) hu2)))
  have heq : t - (Tc : ℝ) - arrhU ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) t *
      (((2 : ℚ) : ℝ) + ((4 : ℚ) : ℝ) * arrhU ((60 : ℚ) : ℝ) ((163000 : ℚ) : ℝ) t) =
      arrh3DF (Tc : ℝ) t := by unfold arrh3DF; norm_num
  rwa [heq] at h

private lemma mem_arrh3DdF_iv {I : QIv} {t : ℝ} (hI : I.mem t) (hIpos : 0 < I.lo)
    (hI2 : 0 < (QIv.mul I I).lo)
    (h1 : 0 < (QIv.add (QIv.const 1) (QIv.mul (QIv.const 22000) (QIv.expNeg 8 (QIv.divPos (QIv.const 20) I)))).lo)
    (h2 : 0 < (QIv.add (QIv.const 1) (QIv.mul (QIv.const 163000) (QIv.expNeg 8 (QIv.divPos (QIv.const 60) I)))).lo) :
    (arrh3DdFIv I).mem (arrh3DdF t) := by
  have hu1 := mem_arrhU_iv (g := 20) (Da := 22000) (by norm_num) hI hIpos h1
  have hu2 := mem_arrhU_iv (g := 60) (Da := 163000) (by norm_num) hI hIpos h2
  have hdu1 := mem_arrhDU_iv (g := 20) (Da := 22000) (by norm_num) hI hIpos hI2 h1
  have hdu2 := mem_arrhDU_iv (g := 60) (Da := 163000) (by norm_num) hI hIpos hI2 h2
  have h := QIv.mem_sub (QIv.mem_const 1)
    (QIv.mem_add (QIv.mem_mul hdu1 (QIv.mem_add (QIv.mem_const 2) (QIv.mem_mul (QIv.mem_const 4) hu2)))
      (QIv.mem_mul (QIv.mem_mul (QIv.mem_const 4) hu1) hdu2))
  have heq : ((1 : ℚ) : ℝ) - ((((20 : ℚ) : ℝ) / t ^ 2 * arrhU ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) t *
      (1 - arrhU ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) t)) *
      (((2 : ℚ) : ℝ) + ((4 : ℚ) : ℝ) * arrhU ((60 : ℚ) : ℝ) ((163000 : ℚ) : ℝ) t) +
      ((4 : ℚ) : ℝ) * arrhU ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) t *
      (((60 : ℚ) : ℝ) / t ^ 2 * arrhU ((60 : ℚ) : ℝ) ((163000 : ℚ) : ℝ) t *
      (1 - arrhU ((60 : ℚ) : ℝ) ((163000 : ℚ) : ℝ) t))) = arrh3DdF t := by
    unfold arrh3DdF; norm_num
  rwa [heq] at h

private lemma arrh3D_root_of_check {lo hi : ℚ} {stable : Bool}
    (hok : checkArrh3DRoot lo hi stable = true) :
    ∃ T : ℝ, (lo : ℝ) ≤ T ∧ T ≤ (hi : ℝ) ∧ 0 < T ∧
      arrh3DRHS 1 (arrh3DState T) = 0 ∧
      (∀ i, 0 < arrh3DState T i) ∧
      (stable = true → IsExpStable (arrh3DRHS 1) (arrh3DState T)) ∧
      (stable = false → IsUnstable (arrh3DRHS 1) (arrh3DState T)) := by
  unfold checkArrh3DRoot at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hlo0, hlohi, hI2⟩, ⟨h1Lo, h2Lo⟩⟩, ⟨h1Hi, h2Hi⟩⟩, ⟨h1I, h2I⟩⟩, hcond⟩
  have hloR : (0 : ℝ) < (lo : ℝ) := by exact_mod_cast hlo0
  have hlohiR : (lo : ℝ) < (hi : ℝ) := by exact_mod_cast hlohi
  have hcont : ContinuousOn (arrh3DF 1) (Set.Icc (lo : ℝ) (hi : ℝ)) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hdu1 := hasDerivAt_arrhU 20 22000 (by norm_num) ht0
    have hdu2 := hasDerivAt_arrhU 60 163000 (by norm_num) ht0
    have hd := ((hasDerivAt_id t).sub_const 1).sub (hdu1.mul ((hdu2.const_mul 4).const_add 2))
    exact hd.continuousAt.continuousWithinAt
  have hfLo := mem_arrh3DF_iv (Tc := 1) (QIv.mem_const lo) hlo0 h1Lo h2Lo
  have hfHi := mem_arrh3DF_iv (Tc := 1) (QIv.mem_const hi) (lt_trans hlo0 hlohi) h1Hi h2Hi
  have hposState : ∀ T : ℝ, 0 < T → ∀ i, 0 < arrh3DState T i := by
    intro T hT i
    have ha1 := arrhA_pos (γ := 20) (T := T) (by norm_num : (0 : ℝ) < 22000)
    have ha2 := arrhA_pos (γ := 60) (T := T) (by norm_num : (0 : ℝ) < 163000)
    fin_cases i <;> simp [arrh3DState] <;> positivity
  have hRH_mem : ∀ T : ℝ, (⟨lo, hi⟩ : QIv).mem T →
      (arrh3DRHIv ⟨lo, hi⟩).1.mem (rh3C1 (arrh3DJac (arrh3DState T))) ∧
      (arrh3DRHIv ⟨lo, hi⟩).2.1.mem (rh3C3 (arrh3DJac (arrh3DState T))) ∧
      (arrh3DRHIv ⟨lo, hi⟩).2.2.mem (rh3C1 (arrh3DJac (arrh3DState T)) *
        rh3C2 (arrh3DJac (arrh3DState T)) - rh3C3 (arrh3DJac (arrh3DState T))) := by
    intro T hTmem
    have ha1 := mem_arrhA_iv (g := 20) (Da := 22000) (by norm_num) hTmem hlo0
    have ha2 := mem_arrhA_iv (g := 60) (Da := 163000) (by norm_num) hTmem hlo0
    have hp1 := QIv.mem_add (QIv.mem_const 1) ha1
    have hp2 := QIv.mem_add (QIv.mem_const 1) ha2
    have hu1 := QIv.mem_divPos ha1 hp1 h1I
    have hu2 := QIv.mem_divPos ha2 hp2 h2I
    have hinvT2 := QIv.mem_invPos (by simpa [sq] using QIv.mem_mul hTmem hTmem : (QIv.mul ⟨lo, hi⟩ ⟨lo, hi⟩).mem (T ^ 2)) hI2
    have hr1_raw := QIv.mem_mul (QIv.mem_mul (QIv.mem_const 20) hinvT2) hu1
    have er1 : ((20 : ℚ) : ℝ) * (T ^ 2)⁻¹ * (arrhA ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) T /
        (((1 : ℚ) : ℝ) + arrhA ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) T)) =
        arrhA 20 22000 T * (20 / T ^ 2) * (1 / (1 + arrhA 20 22000 T)) := by norm_num; ring
    have hr1 := er1 ▸ hr1_raw
    have hr2_raw := QIv.mem_mul (QIv.mem_mul (QIv.mem_mul (QIv.mem_const 60) hinvT2) hu1) hu2
    have er2 : ((60 : ℚ) : ℝ) * (T ^ 2)⁻¹ * (arrhA ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) T /
        (((1 : ℚ) : ℝ) + arrhA ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) T)) *
        (arrhA ((60 : ℚ) : ℝ) ((163000 : ℚ) : ℝ) T /
        (((1 : ℚ) : ℝ) + arrhA ((60 : ℚ) : ℝ) ((163000 : ℚ) : ℝ) T)) =
        arrhA 60 163000 T * (60 / T ^ 2) * (arrhA 20 22000 T / ((1 + arrhA 20 22000 T) * (1 + arrhA 60 163000 T))) := by
      norm_num; simp only [div_eq_mul_inv, mul_inv]; ring
    have hr2 := er2 ▸ hr2_raw
    have hd3 := QIv.mem_sub (QIv.mem_sub (QIv.mem_const 1) (QIv.mem_mul (QIv.mem_const 2) hr1))
      (QIv.mem_mul (QIv.mem_const 4) hr2)
    have hc1 := QIv.mem_add (QIv.mem_add hp1 hp2) hd3
    have hc2 := QIv.mem_add (QIv.mem_add (QIv.mem_mul hp1 hp2)
      (QIv.mem_add (QIv.mem_mul hp1 hd3) (QIv.mem_mul (QIv.mem_mul (QIv.mem_const 2) ha1) hr1)))
      (QIv.mem_sub (QIv.mem_mul hp2 hd3) (QIv.mem_mul (QIv.mem_mul (QIv.mem_const 4) ha2) (QIv.mem_sub hr1 hr2)))
    have hdF := mem_arrh3DdF_iv hTmem hlo0 hI2 h1I h2I
    have hc3 := QIv.mem_mul (QIv.mem_mul hp1 hp2) hdF
    have hH2 := QIv.mem_sub (QIv.mem_mul hc1 hc2) hc3
    have ec1 : rh3C1 (arrh3DJac (arrh3DState T)) =
        (1 + arrhA 20 22000 T) + (1 + arrhA 60 163000 T) +
        (1 - 2 * (arrhA 20 22000 T * (20 / T ^ 2) * (1 / (1 + arrhA 20 22000 T))) -
          4 * (arrhA 60 163000 T * (60 / T ^ 2) * (arrhA 20 22000 T / ((1 + arrhA 20 22000 T) * (1 + arrhA 60 163000 T))))) := by
      simp [rh3C1, arrh3DJac, arrh3DState]; ring
    have ec2 : rh3C2 (arrh3DJac (arrh3DState T)) =
        (1 + arrhA 20 22000 T) * (1 + arrhA 60 163000 T) +
        ((1 + arrhA 20 22000 T) * (1 - 2 * (arrhA 20 22000 T * (20 / T ^ 2) * (1 / (1 + arrhA 20 22000 T))) -
            4 * (arrhA 60 163000 T * (60 / T ^ 2) * (arrhA 20 22000 T / ((1 + arrhA 20 22000 T) * (1 + arrhA 60 163000 T))))) +
          2 * arrhA 20 22000 T * (arrhA 20 22000 T * (20 / T ^ 2) * (1 / (1 + arrhA 20 22000 T)))) +
        ((1 + arrhA 60 163000 T) * (1 - 2 * (arrhA 20 22000 T * (20 / T ^ 2) * (1 / (1 + arrhA 20 22000 T))) -
            4 * (arrhA 60 163000 T * (60 / T ^ 2) * (arrhA 20 22000 T / ((1 + arrhA 20 22000 T) * (1 + arrhA 60 163000 T))))) -
          4 * arrhA 60 163000 T * ((arrhA 20 22000 T * (20 / T ^ 2) * (1 / (1 + arrhA 20 22000 T))) -
            (arrhA 60 163000 T * (60 / T ^ 2) * (arrhA 20 22000 T / ((1 + arrhA 20 22000 T) * (1 + arrhA 60 163000 T)))))) := by
      simp [rh3C2, arrh3DJac, arrh3DState]; ring
    have ec3 : rh3C3 (arrh3DJac (arrh3DState T)) =
        (1 + arrhA 20 22000 T) * (1 + arrhA 60 163000 T) * arrh3DdF T := by
      unfold rh3C3; exact arrh3D_schur_det T
    refine ⟨?_, ?_, ?_⟩
    · rw [ec1]; simpa [arrh3DRHIv] using hc1
    · rw [ec3]; simpa [arrh3DRHIv] using hc3
    · rw [ec1, ec2, ec3]; simpa [arrh3DRHIv] using hH2
  cases stable with
  | true =>
    simp only [↓reduceIte, decide_eq_true_eq] at hcond
    have hneg : arrh3DF 1 (lo : ℝ) < 0 := by
      have := QIv.neg_of_hi_neg hfLo hcond.1; norm_num at this; exact this
    have hpos : 0 < arrh3DF 1 (hi : ℝ) := by
      have := QIv.pos_of_lo_pos hfHi hcond.2.1; norm_num at this; exact this
    rcases intermediate_value_Icc (le_of_lt hlohiR) hcont ⟨le_of_lt hneg, le_of_lt hpos⟩ with ⟨T, hTmem, hF0⟩
    have hTpos : 0 < T := by linarith [hTmem.1]
    have ⟨hc1m, hc3m, hH2m⟩ := hRH_mem T hTmem
    have hstab := (routh_hurwitz_stable_3x3 (arrh3DJac (arrh3DState T))
      (QIv.pos_of_lo_pos hc1m hcond.2.2.1)
      (QIv.pos_of_lo_pos hc3m hcond.2.2.2.1)
      (QIv.pos_of_lo_pos hH2m hcond.2.2.2.2)).2
    have hfmat : fderivMatrix (arrh3DRHS 1) (arrh3DState T) = arrh3DJac (arrh3DState T) :=
      fderivMatrix_arrh3D_eq 1 (by simp [arrh3DState]; exact ne_of_gt hTpos)
    refine ⟨T, hTmem.1, hTmem.2, hTpos, arrh3DState_steady hF0, hposState T hTpos,
      fun _ => by simpa [IsExpStable, hfmat] using hstab, fun h => Bool.noConfusion h⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcond
    have hpos : 0 < arrh3DF 1 (lo : ℝ) := by
      have := QIv.pos_of_lo_pos hfLo hcond.1; norm_num at this; exact this
    have hneg : arrh3DF 1 (hi : ℝ) < 0 := by
      have := QIv.neg_of_hi_neg hfHi hcond.2.1; norm_num at this; exact this
    rcases intermediate_value_Icc' (le_of_lt hlohiR) hcont ⟨le_of_lt hneg, le_of_lt hpos⟩ with ⟨T, hTmem, hF0⟩
    have hTpos : 0 < T := by linarith [hTmem.1]
    have ⟨_, hc3m, _⟩ := hRH_mem T hTmem
    have hdet_pos : 0 < (arrh3DJac (arrh3DState T)).det := by
      have hc3_neg := QIv.neg_of_hi_neg hc3m hcond.2.2
      unfold rh3C3 at hc3_neg; linarith
    have hunst := (unstable_3x3_of_det_pos (arrh3DJac (arrh3DState T)) hdet_pos).2
    have hfmat : fderivMatrix (arrh3DRHS 1) (arrh3DState T) = arrh3DJac (arrh3DState T) :=
      fderivMatrix_arrh3D_eq 1 (by simp [arrh3DState]; exact ne_of_gt hTpos)
    refine ⟨T, hTmem.1, hTmem.2, hTpos, arrh3DState_steady hF0, hposState T hTpos,
      fun h => Bool.noConfusion h, fun _ => by simpa [IsUnstable, hfmat] using hunst⟩

private lemma mem_arrh3Dd2F_iv {I : QIv} {t : ℝ} (hI : I.mem t) (hIpos : 0 < I.lo)
    (hI2 : 0 < (QIv.mul I I).lo) (hI3 : 0 < (QIv.mul (QIv.mul I I) I).lo)
    (h1 : 0 < (QIv.add (QIv.const 1) (QIv.mul (QIv.const 22000) (QIv.expNeg 8 (QIv.divPos (QIv.const 20) I)))).lo)
    (h2 : 0 < (QIv.add (QIv.const 1) (QIv.mul (QIv.const 163000) (QIv.expNeg 8 (QIv.divPos (QIv.const 60) I)))).lo) :
    (arrh3Dd2FIv I).mem (arrh3Dd2F t) := by
  have hu1 := mem_arrhU_iv (g := 20) (Da := 22000) (by norm_num) hI hIpos h1
  have hu2 := mem_arrhU_iv (g := 60) (Da := 163000) (by norm_num) hI hIpos h2
  have hdu1 := mem_arrhDU_iv (g := 20) (Da := 22000) (by norm_num) hI hIpos hI2 h1
  have hdu2 := mem_arrhDU_iv (g := 60) (Da := 163000) (by norm_num) hI hIpos hI2 h2
  have hd2u1 := mem_arrhD2U_iv (g := 20) (Da := 22000) (by norm_num) hI hIpos hI3 h1
  have hd2u2 := mem_arrhD2U_iv (g := 60) (Da := 163000) (by norm_num) hI hIpos hI3 h2
  have h := QIv.mem_neg (QIv.mem_add
    (QIv.mem_add (QIv.mem_mul hd2u1 (QIv.mem_add (QIv.mem_const 2) (QIv.mem_mul (QIv.mem_const 4) hu2)))
                 (QIv.mem_mul (QIv.mem_mul (QIv.mem_const 8) hdu1) hdu2))
    (QIv.mem_mul (QIv.mem_mul (QIv.mem_const 4) hu1) hd2u2))
  simpa [arrh3Dd2FIv, arrh3Dd2F] using h

private lemma mem_arrh3DC2_iv {I : QIv} {T : ℝ} (hTmem : I.mem T) (hIpos : 0 < I.lo)
    (hI2 : 0 < (QIv.mul I I).lo)
    (h1I : 0 < (QIv.add (QIv.const 1) (QIv.mul (QIv.const 22000) (QIv.expNeg 8 (QIv.divPos (QIv.const 20) I)))).lo)
    (h2I : 0 < (QIv.add (QIv.const 1) (QIv.mul (QIv.const 163000) (QIv.expNeg 8 (QIv.divPos (QIv.const 60) I)))).lo) :
    (arrh3DC2Iv I).mem (rh3C2 (arrh3DJac (arrh3DState T))) := by
  have ha1 := mem_arrhA_iv (g := 20) (Da := 22000) (by norm_num) hTmem hIpos
  have ha2 := mem_arrhA_iv (g := 60) (Da := 163000) (by norm_num) hTmem hIpos
  have hp1 := QIv.mem_add (QIv.mem_const 1) ha1
  have hp2 := QIv.mem_add (QIv.mem_const 1) ha2
  have hu1 := QIv.mem_divPos ha1 hp1 h1I
  have hu2 := QIv.mem_divPos ha2 hp2 h2I
  have hinvT2 := QIv.mem_invPos (by simpa [sq] using QIv.mem_mul hTmem hTmem : (QIv.mul I I).mem (T ^ 2)) hI2
  have hr1_raw := QIv.mem_mul (QIv.mem_mul (QIv.mem_const 20) hinvT2) hu1
  have er1 : ((20 : ℚ) : ℝ) * (T ^ 2)⁻¹ * (arrhA ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) T /
      (((1 : ℚ) : ℝ) + arrhA ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) T)) =
      arrhA 20 22000 T * (20 / T ^ 2) * (1 / (1 + arrhA 20 22000 T)) := by norm_num; ring
  have hr1 := er1 ▸ hr1_raw
  have hr2_raw := QIv.mem_mul (QIv.mem_mul (QIv.mem_mul (QIv.mem_const 60) hinvT2) hu1) hu2
  have er2 : ((60 : ℚ) : ℝ) * (T ^ 2)⁻¹ * (arrhA ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) T /
      (((1 : ℚ) : ℝ) + arrhA ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) T)) *
      (arrhA ((60 : ℚ) : ℝ) ((163000 : ℚ) : ℝ) T /
      (((1 : ℚ) : ℝ) + arrhA ((60 : ℚ) : ℝ) ((163000 : ℚ) : ℝ) T)) =
      arrhA 60 163000 T * (60 / T ^ 2) * (arrhA 20 22000 T / ((1 + arrhA 20 22000 T) * (1 + arrhA 60 163000 T))) := by
    norm_num; simp only [div_eq_mul_inv, mul_inv]; ring
  have hr2 := er2 ▸ hr2_raw
  have hd3 := QIv.mem_sub (QIv.mem_sub (QIv.mem_const 1) (QIv.mem_mul (QIv.mem_const 2) hr1))
    (QIv.mem_mul (QIv.mem_const 4) hr2)
  have hc2 := QIv.mem_add (QIv.mem_add (QIv.mem_mul hp1 hp2)
    (QIv.mem_add (QIv.mem_mul hp1 hd3) (QIv.mem_mul (QIv.mem_mul (QIv.mem_const 2) ha1) hr1)))
    (QIv.mem_sub (QIv.mem_mul hp2 hd3) (QIv.mem_mul (QIv.mem_mul (QIv.mem_const 4) ha2) (QIv.mem_sub hr1 hr2)))
  have ec2 : rh3C2 (arrh3DJac (arrh3DState T)) =
      (1 + arrhA 20 22000 T) * (1 + arrhA 60 163000 T) +
      ((1 + arrhA 20 22000 T) * (1 - 2 * (arrhA 20 22000 T * (20 / T ^ 2) * (1 / (1 + arrhA 20 22000 T))) -
          4 * (arrhA 60 163000 T * (60 / T ^ 2) * (arrhA 20 22000 T / ((1 + arrhA 20 22000 T) * (1 + arrhA 60 163000 T))))) +
        2 * arrhA 20 22000 T * (arrhA 20 22000 T * (20 / T ^ 2) * (1 / (1 + arrhA 20 22000 T)))) +
      ((1 + arrhA 60 163000 T) * (1 - 2 * (arrhA 20 22000 T * (20 / T ^ 2) * (1 / (1 + arrhA 20 22000 T))) -
          4 * (arrhA 60 163000 T * (60 / T ^ 2) * (arrhA 20 22000 T / ((1 + arrhA 20 22000 T) * (1 + arrhA 60 163000 T))))) -
        4 * arrhA 60 163000 T * ((arrhA 20 22000 T * (20 / T ^ 2) * (1 / (1 + arrhA 20 22000 T))) -
          (arrhA 60 163000 T * (60 / T ^ 2) * (arrhA 20 22000 T / ((1 + arrhA 20 22000 T) * (1 + arrhA 60 163000 T)))))) := by
    simp [rh3C2, arrh3DJac, arrh3DState]; ring
  rw [ec2]; simpa [arrh3DC2Iv] using hc2

private lemma arrh3D_fold_of_check {lo hi : ℚ} {posToNeg : Bool}
    (hok : checkArrh3DFold lo hi posToNeg = true) :
    ∃ T Tc : ℝ, (lo : ℝ) ≤ T ∧ T ≤ (hi : ℝ) ∧ 0 < T ∧ 0 < Tc ∧
      (∀ i, 0 < arrh3DState T i) ∧
      arrh3DRHS Tc (arrh3DState T) = 0 ∧
      (fderivMatrix (arrh3DRHS Tc) (arrh3DState T)).det = 0 ∧
      0 < rh3C2 (fderivMatrix (arrh3DRHS Tc) (arrh3DState T)) ∧
      deriv arrh3DdF T ≠ 0 ∧
      deriv (fun tc => arrh3DF tc T) Tc = -1 := by
  unfold checkArrh3DFold at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hlo0, hlohi, htcPos, hlo2, hhi2, hI2, hI3, hc2pos⟩, ⟨h1Lo, h2Lo⟩⟩, ⟨h1Hi, h2Hi⟩⟩, ⟨h1I, h2I⟩⟩, hcond⟩
  have hloR : (0 : ℝ) < (lo : ℝ) := by exact_mod_cast hlo0
  have hlohiR : (lo : ℝ) < (hi : ℝ) := by exact_mod_cast hlohi
  have hcont : ContinuousOn arrh3DdF (Set.Icc (lo : ℝ) (hi : ℝ)) := fun t ht =>
    (hasDerivAt_arrh3DdF (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hdLo := mem_arrh3DdF_iv (QIv.mem_const lo) hlo0 hlo2 h1Lo h2Lo
  have hdHi := mem_arrh3DdF_iv (QIv.mem_const hi) (lt_trans hlo0 hlohi) hhi2 h1Hi h2Hi
  have hex : ∃ T ∈ Set.Icc (lo : ℝ) (hi : ℝ), arrh3DdF T = 0 := by
    cases posToNeg with
    | true =>
      simp only [↓reduceIte, decide_eq_true_eq] at hcond
      exact intermediate_value_Icc' (le_of_lt hlohiR) hcont
        ⟨le_of_lt (QIv.neg_of_hi_neg hdHi hcond.2.1), le_of_lt (QIv.pos_of_lo_pos hdLo hcond.1)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcond
      exact intermediate_value_Icc (le_of_lt hlohiR) hcont
        ⟨le_of_lt (QIv.neg_of_hi_neg hdLo hcond.1), le_of_lt (QIv.pos_of_lo_pos hdHi hcond.2.1)⟩
  rcases hex with ⟨T, hTmem, hd0⟩
  have hTpos : 0 < T := by linarith [hTmem.1]
  let Tc : ℝ := arrh3DF 0 T
  have hTc_pos : 0 < Tc := by
    have hm := mem_arrh3DF_iv (Tc := 0) (I := ⟨lo, hi⟩) hTmem hlo0 h1I h2I
    have h := QIv.pos_of_lo_pos hm htcPos
    norm_num at h
    exact h
  have hF0 : arrh3DF Tc T = 0 := by dsimp [Tc, arrh3DF]; ring
  have hfmat : fderivMatrix (arrh3DRHS Tc) (arrh3DState T) = arrh3DJac (arrh3DState T) :=
    fderivMatrix_arrh3D_eq Tc (by simp [arrh3DState]; exact ne_of_gt hTpos)
  have hdet0 : (fderivMatrix (arrh3DRHS Tc) (arrh3DState T)).det = 0 := by
    rw [hfmat]
    have h := arrh3D_schur_det T
    rw [hd0, mul_zero] at h
    linarith
  have hc2_pos : 0 < rh3C2 (fderivMatrix (arrh3DRHS Tc) (arrh3DState T)) := by
    rw [hfmat]
    exact QIv.pos_of_lo_pos (mem_arrh3DC2_iv (I := ⟨lo, hi⟩) hTmem hlo0 hI2 h1I h2I) hc2pos
  have hd2_ne : deriv arrh3DdF T ≠ 0 := by
    rw [(hasDerivAt_arrh3DdF (ne_of_gt hTpos)).deriv]
    have hm := mem_arrh3Dd2F_iv (I := ⟨lo, hi⟩) hTmem hlo0 hI2 hI3 h1I h2I
    cases posToNeg with
    | true =>
      simp only [↓reduceIte, decide_eq_true_eq] at hcond
      exact ne_of_lt (QIv.neg_of_hi_neg hm hcond.2.2)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcond
      exact ne_of_gt (QIv.pos_of_lo_pos hm hcond.2.2)
  have hparam : deriv (fun tc => arrh3DF tc T) Tc = -1 := by
    have hfun : (fun tc => arrh3DF tc T) =
        fun tc => (T - arrhU 20 22000 T * (2 + 4 * arrhU 60 163000 T)) - tc := by
      ext tc; unfold arrh3DF; ring
    rw [hfun]
    exact ((hasDerivAt_id Tc).const_sub _).deriv
  have hposState : ∀ i, 0 < arrh3DState T i := by
    intro i
    have ha1 := arrhA_pos (γ := 20) (T := T) (by norm_num : (0 : ℝ) < 22000)
    have ha2 := arrhA_pos (γ := 60) (T := T) (by norm_num : (0 : ℝ) < 163000)
    fin_cases i <;> simp [arrh3DState] <;> positivity
  exact ⟨T, Tc, hTmem.1, hTmem.2, hTpos, hTc_pos, hposState, arrh3DState_steady hF0,
    hdet0, hc2_pos, hd2_ne, hparam⟩

private lemma cert_3D_E1 : checkArrh3DRoot 1 (101/100) true = true := by decide +kernel
private lemma cert_3D_E2 : checkArrh3DRoot 2 (201/100) false = true := by decide +kernel
private lemma cert_3D_E3 : checkArrh3DRoot (291/100) (73/25) true = true := by decide +kernel
private lemma cert_3D_E4 : checkArrh3DRoot 5 (501/100) false = true := by decide +kernel
private lemma cert_3D_E5 : checkArrh3DRoot (171/25) (137/20) true = true := by decide +kernel
private lemma cert_3D_F1 : checkArrh3DFold (79/50) (8/5) true = true := by decide +kernel
private lemma cert_3D_F2 : checkArrh3DFold (297/125) (1189/500) false = true := by decide +kernel
private lemma cert_3D_F3 : checkArrh3DFold (207/50) (104/25) true = true := by decide +kernel
private lemma cert_3D_F4 : checkArrh3DFold (144/25) (289/50) false = true := by decide +kernel

/-- Certified tristability (at least 5 steady states: 3 exponentially stable via 3x3 Routh-Hurwitz,
    2 unstable) and 4 certified nondegenerate 3D saddle-node (fold) bifurcations (`f = 0`,
    `det J = 0`, simple zero eigenvalue `rh3C2 J > 0`, quadratic nondegeneracy `F3''(T*) ≠ 0`,
    and parameter transversality `∂_{Tc} F3 = -1`) for the consecutive Arrhenius CSTR `A → B → C`. -/
theorem arrhenius_2rxn_tristable_5_and_folds :
    (∃ E : Fin 5 → (Fin 3 → ℝ),
      StrictMono (fun k => E k 2) ∧
      (∀ k i, 0 < E k i) ∧
      (∀ k, arrh3DRHS 1 (E k) = 0) ∧
      IsExpStable (arrh3DRHS 1) (E 0) ∧ IsUnstable (arrh3DRHS 1) (E 1) ∧
      IsExpStable (arrh3DRHS 1) (E 2) ∧ IsUnstable (arrh3DRHS 1) (E 3) ∧
      IsExpStable (arrh3DRHS 1) (E 4)) ∧
    (∃ (X : Fin 4 → (Fin 3 → ℝ)) (Tc : Fin 4 → ℝ),
      StrictMono (fun k => X k 2) ∧
      (∀ k i, 0 < X k i) ∧ (∀ k, 0 < Tc k) ∧
      (∀ k, arrh3DRHS (Tc k) (X k) = 0) ∧
      (∀ k, (fderivMatrix (arrh3DRHS (Tc k)) (X k)).det = 0) ∧
      (∀ k, 0 < rh3C2 (fderivMatrix (arrh3DRHS (Tc k)) (X k))) ∧
      (∀ k, deriv arrh3DdF (X k 2) ≠ 0) ∧
      (∀ k, deriv (fun tc => arrh3DF tc (X k 2)) (Tc k) = -1)) := by
  rcases arrh3D_root_of_check cert_3D_E1 with ⟨T0, _, h0hi, _, hz0, hp0, hs0, _⟩
  rcases arrh3D_root_of_check cert_3D_E2 with ⟨T1, h1lo, h1hi, _, hz1, hp1, _, hs1⟩
  rcases arrh3D_root_of_check cert_3D_E3 with ⟨T2, h2lo, h2hi, _, hz2, hp2, hs2, _⟩
  rcases arrh3D_root_of_check cert_3D_E4 with ⟨T3, h3lo, h3hi, _, hz3, hp3, _, hs3⟩
  rcases arrh3D_root_of_check cert_3D_E5 with ⟨T4, h4lo, _, _, hz4, hp4, hs4, _⟩
  rcases arrh3D_fold_of_check cert_3D_F1 with ⟨Tf0, Tc0, _, hf0hi, _, htc0, hfp0, hfz0, hfd0, hfc0, hfn0, hft0⟩
  rcases arrh3D_fold_of_check cert_3D_F2 with ⟨Tf1, Tc1, hf1lo, hf1hi, _, htc1, hfp1, hfz1, hfd1, hfc1, hfn1, hft1⟩
  rcases arrh3D_fold_of_check cert_3D_F3 with ⟨Tf2, Tc2, hf2lo, hf2hi, _, htc2, hfp2, hfz2, hfd2, hfc2, hfn2, hft2⟩
  rcases arrh3D_fold_of_check cert_3D_F4 with ⟨Tf3, Tc3, hf3lo, _, _, htc3, hfp3, hfz3, hfd3, hfc3, hfn3, hft3⟩
  push_cast at h0hi h1lo h1hi h2lo h2hi h3lo h3hi h4lo hf0hi hf1lo hf1hi hf2lo hf2hi hf3lo
  let E : Fin 5 → (Fin 3 → ℝ) :=
    ![arrh3DState T0, arrh3DState T1, arrh3DState T2, arrh3DState T3, arrh3DState T4]
  let X : Fin 4 → (Fin 3 → ℝ) :=
    ![arrh3DState Tf0, arrh3DState Tf1, arrh3DState Tf2, arrh3DState Tf3]
  let Tc : Fin 4 → ℝ := ![Tc0, Tc1, Tc2, Tc3]
  constructor
  · refine ⟨E, ?_, ?_, ?_, hs0 rfl, hs1 rfl, hs2 rfl, hs3 rfl, hs4 rfl⟩
    · apply strictMono_of_lt_succ
      intro i hi
      have hi' : i < 4 := by omega
      interval_cases i
      · change T0 < T1; linarith
      · change T1 < T2; linarith
      · change T2 < T3; linarith
      · change T3 < T4; linarith
    · intro k i; fin_cases k
      · exact hp0 i
      · exact hp1 i
      · exact hp2 i
      · exact hp3 i
      · exact hp4 i
    · intro k; fin_cases k
      · exact hz0
      · exact hz1
      · exact hz2
      · exact hz3
      · exact hz4
  · refine ⟨X, Tc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply strictMono_of_lt_succ
      intro i hi
      have hi' : i < 3 := by omega
      interval_cases i
      · change Tf0 < Tf1; linarith
      · change Tf1 < Tf2; linarith
      · change Tf2 < Tf3; linarith
    · intro k i; fin_cases k
      · exact hfp0 i
      · exact hfp1 i
      · exact hfp2 i
      · exact hfp3 i
    · intro k; fin_cases k
      · exact htc0
      · exact htc1
      · exact htc2
      · exact htc3
    · intro k; fin_cases k
      · exact hfz0
      · exact hfz1
      · exact hfz2
      · exact hfz3
    · intro k; fin_cases k
      · exact hfd0
      · exact hfd1
      · exact hfd2
      · exact hfd3
    · intro k; fin_cases k
      · exact hfc0
      · exact hfc1
      · exact hfc2
      · exact hfc3
    · intro k; fin_cases k
      · exact hfn0
      · exact hfn1
      · exact hfn2
      · exact hfn3
    · intro k; fin_cases k
      · exact hft0
      · exact hft1
      · exact hft2
      · exact hft3

/-! ### 4. 3-reaction consecutive 4D Arrhenius CSTR (`A → B → C → D`): TETRASTABILITY + 6 folds -/

/-- Physical 4D ODE vector field for the consecutive Arrhenius CSTR `A → B → C → D`
    at `(B1, B2, B3, γ1, γ2, γ3, Da1, Da2, Da3) = (2, 4, 6, 20, 60, 140, 22000, 163000, 1200000)`. -/
noncomputable def arrh4DRHS (Tc : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => match i with
    | ⟨0, _⟩ => 1 - x 0 - arrhA 20 22000 (x 3) * x 0
    | ⟨1, _⟩ => arrhA 20 22000 (x 3) * x 0 - x 1 - arrhA 60 163000 (x 3) * x 1
    | ⟨2, _⟩ => arrhA 60 163000 (x 3) * x 1 - x 2 - arrhA 140 1200000 (x 3) * x 2
    | ⟨3, _⟩ => Tc - x 3 + 2 * arrhA 20 22000 (x 3) * x 0 +
        4 * arrhA 60 163000 (x 3) * x 1 + 6 * arrhA 140 1200000 (x 3) * x 2

/-- Explicit 4x4 Jacobian matrix of `arrh4DRHS Tc` at state `x = (x1, x2, x3, T)`. -/
noncomputable def arrh4DJac (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let a1 := arrhA 20 22000 (x 3)
  let a2 := arrhA 60 163000 (x 3)
  let a3 := arrhA 140 1200000 (x 3)
  let r1 := a1 * (20 / x 3 ^ 2) * x 0
  let r2 := a2 * (60 / x 3 ^ 2) * x 1
  let r3 := a3 * (140 / x 3 ^ 2) * x 2
  !![-(1 + a1), 0, 0, -r1;
     a1, -(1 + a2), 0, r1 - r2;
     0, a2, -(1 + a3), r2 - r3;
     2 * a1, 4 * a2, 6 * a3, 2 * r1 + 4 * r2 + 6 * r3 - 1]

/-- Reduced steady-state state lifting `T ↦ (x1(T), x2(T), x3(T), T)` for the 4D CSTR. -/
noncomputable def arrh4DState (T : ℝ) : Fin 4 → ℝ :=
  let a1 := arrhA 20 22000 T
  let a2 := arrhA 60 163000 T
  let a3 := arrhA 140 1200000 T
  ![1 / (1 + a1),
    a1 / ((1 + a1) * (1 + a2)),
    a1 * a2 / ((1 + a1) * (1 + a2) * (1 + a3)),
    T]

/-- Reduced scalar thermal balance `F4(Tc, T) = T - Tc - u1 * (2 + u2 * (4 + 6 * u3))`. -/
noncomputable def arrh4DF (Tc T : ℝ) : ℝ :=
  let u1 := arrhU 20 22000 T
  let u2 := arrhU 60 163000 T
  let u3 := arrhU 140 1200000 T
  T - Tc - u1 * (2 + u2 * (4 + 6 * u3))

/-- Exact derivative `F4'(T)`. -/
noncomputable def arrh4DdF (T : ℝ) : ℝ :=
  let u1 := arrhU 20 22000 T
  let u2 := arrhU 60 163000 T
  let u3 := arrhU 140 1200000 T
  let du1 := (20 / T ^ 2) * u1 * (1 - u1)
  let du2 := (60 / T ^ 2) * u2 * (1 - u2)
  let du3 := (140 / T ^ 2) * u3 * (1 - u3)
  1 - (du1 * (2 + u2 * (4 + 6 * u3)) + u1 * du2 * (4 + 6 * u3) + 6 * u1 * u2 * du3)

private lemma arrh4DState_0 (T : ℝ) : arrh4DState T 0 = 1 / (1 + arrhA 20 22000 T) := rfl
private lemma arrh4DState_1 (T : ℝ) :
    arrh4DState T 1 = arrhA 20 22000 T / ((1 + arrhA 20 22000 T) * (1 + arrhA 60 163000 T)) := rfl
private lemma arrh4DState_2 (T : ℝ) :
    arrh4DState T 2 = arrhA 20 22000 T * arrhA 60 163000 T /
      ((1 + arrhA 20 22000 T) * (1 + arrhA 60 163000 T) * (1 + arrhA 140 1200000 T)) := rfl
private lemma arrh4DState_3 (T : ℝ) : arrh4DState T 3 = T := rfl

/-- Mathlib's Fréchet derivative matrix `fderivMatrix (arrh4DRHS Tc) x` equals `arrh4DJac x`. -/
theorem fderivMatrix_arrh4D_eq (Tc : ℝ) {x : Fin 4 → ℝ} (hT : x 3 ≠ 0) :
    fderivMatrix (arrh4DRHS Tc) x = arrh4DJac x := by
  let p0 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0
  let p1 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1
  let p2 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2
  let p3 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3
  have hp0 : HasFDerivAt (fun y : Fin 4 → ℝ => y 0) p0 x := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun y : Fin 4 → ℝ => y 1) p1 x := p1.hasFDerivAt
  have hp2 : HasFDerivAt (fun y : Fin 4 → ℝ => y 2) p2 x := p2.hasFDerivAt
  have hp3 : HasFDerivAt (fun y : Fin 4 → ℝ => y 3) p3 x := p3.hasFDerivAt
  have ha1 : HasFDerivAt (fun y : Fin 4 → ℝ => arrhA 20 22000 (y 3))
      ((arrhA 20 22000 (x 3) * (20 / x 3 ^ 2)) • p3) x :=
    hasFDerivAt_comp_proj 3 (hasDerivAt_arrhA 20 22000 hT)
  have ha2 : HasFDerivAt (fun y : Fin 4 → ℝ => arrhA 60 163000 (y 3))
      ((arrhA 60 163000 (x 3) * (60 / x 3 ^ 2)) • p3) x :=
    hasFDerivAt_comp_proj 3 (hasDerivAt_arrhA 60 163000 hT)
  have ha3 : HasFDerivAt (fun y : Fin 4 → ℝ => arrhA 140 1200000 (y 3))
      ((arrhA 140 1200000 (x 3) * (140 / x 3 ^ 2)) • p3) x :=
    hasFDerivAt_comp_proj 3 (hasDerivAt_arrhA 140 1200000 hT)
  have hmul1 : HasFDerivAt (fun y : Fin 4 → ℝ => arrhA 20 22000 (y 3) * y 0)
      (arrhA 20 22000 (x 3) • p0 + (arrhA 20 22000 (x 3) * (20 / x 3 ^ 2) * x 0) • p3) x := by
    convert ha1.mul hp0 using 1
    ext v; simp [p0, p3]; ring
  have hmul2 : HasFDerivAt (fun y : Fin 4 → ℝ => arrhA 60 163000 (y 3) * y 1)
      (arrhA 60 163000 (x 3) • p1 + (arrhA 60 163000 (x 3) * (60 / x 3 ^ 2) * x 1) • p3) x := by
    convert ha2.mul hp1 using 1
    ext v; simp [p1, p3]; ring
  have hmul3 : HasFDerivAt (fun y : Fin 4 → ℝ => arrhA 140 1200000 (y 3) * y 2)
      (arrhA 140 1200000 (x 3) • p2 + (arrhA 140 1200000 (x 3) * (140 / x 3 ^ 2) * x 2) • p3) x := by
    convert ha3.mul hp2 using 1
    ext v; simp [p2, p3]; ring
  have hc0 : HasFDerivAt (fun y => arrh4DRHS Tc y 0)
      (arrh4DJac x 0 0 • p0 + arrh4DJac x 0 1 • p1 + arrh4DJac x 0 2 • p2 + arrh4DJac x 0 3 • p3) x := by
    have h := ((hasFDerivAt_const (1 : ℝ) x).sub hp0).sub hmul1
    have hfun : (fun y : Fin 4 → ℝ => arrh4DRHS Tc y 0) =
        ((fun _ => (1 : ℝ)) - (fun y => y 0)) - (fun y => arrhA 20 22000 (y 3) * y 0) := by
      ext y; rfl
    have hder : arrh4DJac x 0 0 • p0 + arrh4DJac x 0 1 • p1 + arrh4DJac x 0 2 • p2 + arrh4DJac x 0 3 • p3 =
        ((0 - p0) - (arrhA 20 22000 (x 3) • p0 + (arrhA 20 22000 (x 3) * (20 / x 3 ^ 2) * x 0) • p3)) := by
      ext v
      simp only [arrh4DJac, p0, p1, p2, p3, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hfun, hder]; exact h
  have hc1 : HasFDerivAt (fun y => arrh4DRHS Tc y 1)
      (arrh4DJac x 1 0 • p0 + arrh4DJac x 1 1 • p1 + arrh4DJac x 1 2 • p2 + arrh4DJac x 1 3 • p3) x := by
    have h := (hmul1.sub hp1).sub hmul2
    have hfun : (fun y : Fin 4 → ℝ => arrh4DRHS Tc y 1) =
        ((fun y => arrhA 20 22000 (y 3) * y 0) - (fun y => y 1)) - (fun y => arrhA 60 163000 (y 3) * y 1) := by
      ext y; rfl
    have hder : arrh4DJac x 1 0 • p0 + arrh4DJac x 1 1 • p1 + arrh4DJac x 1 2 • p2 + arrh4DJac x 1 3 • p3 =
        (((arrhA 20 22000 (x 3) • p0 + (arrhA 20 22000 (x 3) * (20 / x 3 ^ 2) * x 0) • p3) - p1) -
          (arrhA 60 163000 (x 3) • p1 + (arrhA 60 163000 (x 3) * (60 / x 3 ^ 2) * x 1) • p3)) := by
      ext v
      simp only [arrh4DJac, p0, p1, p2, p3, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hfun, hder]; exact h
  have hc2 : HasFDerivAt (fun y => arrh4DRHS Tc y 2)
      (arrh4DJac x 2 0 • p0 + arrh4DJac x 2 1 • p1 + arrh4DJac x 2 2 • p2 + arrh4DJac x 2 3 • p3) x := by
    have h := (hmul2.sub hp2).sub hmul3
    have hfun : (fun y : Fin 4 → ℝ => arrh4DRHS Tc y 2) =
        ((fun y => arrhA 60 163000 (y 3) * y 1) - (fun y => y 2)) - (fun y => arrhA 140 1200000 (y 3) * y 2) := by
      ext y; rfl
    have hder : arrh4DJac x 2 0 • p0 + arrh4DJac x 2 1 • p1 + arrh4DJac x 2 2 • p2 + arrh4DJac x 2 3 • p3 =
        (((arrhA 60 163000 (x 3) • p1 + (arrhA 60 163000 (x 3) * (60 / x 3 ^ 2) * x 1) • p3) - p2) -
          (arrhA 140 1200000 (x 3) • p2 + (arrhA 140 1200000 (x 3) * (140 / x 3 ^ 2) * x 2) • p3)) := by
      ext v
      simp only [arrh4DJac, p0, p1, p2, p3, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hfun, hder]; exact h
  have hc3 : HasFDerivAt (fun y => arrh4DRHS Tc y 3)
      (arrh4DJac x 3 0 • p0 + arrh4DJac x 3 1 • p1 + arrh4DJac x 3 2 • p2 + arrh4DJac x 3 3 • p3) x := by
    have h := ((((hasFDerivAt_const Tc x).sub hp3).add
      (hmul1.const_mul 2)).add (hmul2.const_mul 4)).add (hmul3.const_mul 6)
    have hfun : (fun y : Fin 4 → ℝ => arrh4DRHS Tc y 3) =
        ((((fun _ => Tc) - (fun y => y 3)) + (fun y => 2 * (arrhA 20 22000 (y 3) * y 0))) +
          (fun y => 4 * (arrhA 60 163000 (y 3) * y 1))) + (fun y => 6 * (arrhA 140 1200000 (y 3) * y 2)) := by
      ext y; simp only [arrh4DRHS, Pi.add_apply, Pi.sub_apply]; ring
    have hder : arrh4DJac x 3 0 • p0 + arrh4DJac x 3 1 • p1 + arrh4DJac x 3 2 • p2 + arrh4DJac x 3 3 • p3 =
        ((((0 - p3) + (2 : ℝ) • (arrhA 20 22000 (x 3) • p0 + (arrhA 20 22000 (x 3) * (20 / x 3 ^ 2) * x 0) • p3)) +
          (4 : ℝ) • (arrhA 60 163000 (x 3) • p1 + (arrhA 60 163000 (x 3) * (60 / x 3 ^ 2) * x 1) • p3)) +
          (6 : ℝ) • (arrhA 140 1200000 (x 3) • p2 + (arrhA 140 1200000 (x 3) * (140 / x 3 ^ 2) * x 2) • p3)) := by
      ext v
      simp only [arrh4DJac, p0, p1, p2, p3, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hfun, hder]; exact h
  have hpi : HasFDerivAt (arrh4DRHS Tc)
      (ContinuousLinearMap.pi fun i =>
        arrh4DJac x i 0 • p0 + arrh4DJac x i 1 • p1 + arrh4DJac x i 2 • p2 + arrh4DJac x i 3 • p3) x := by
    refine hasFDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
  rw [fderivMatrix]
  ext i j
  change fderiv ℝ (arrh4DRHS Tc) x (Pi.single j 1) i = arrh4DJac x i j
  rw [hpi.fderiv]
  fin_cases i <;> fin_cases j <;> simp [p0, p1, p2, p3]

/-- Exact 4x4 Schur-complement identity:
    `(arrh4DJac (arrh4DState T)).det = (1 + a1)(1 + a2)(1 + a3) F4'(T)`. -/
lemma arrh4D_schur_det (T : ℝ) :
    (arrh4DJac (arrh4DState T)).det =
      (1 + arrhA 20 22000 T) * (1 + arrhA 60 163000 T) * (1 + arrhA 140 1200000 T) * arrh4DdF T := by
  have h1 : 1 + arrhA 20 22000 T ≠ 0 := by linarith [arrhA_pos (γ := 20) (T := T) (by norm_num : (0 : ℝ) < 22000)]
  have h2 : 1 + arrhA 60 163000 T ≠ 0 := by linarith [arrhA_pos (γ := 60) (T := T) (by norm_num : (0 : ℝ) < 163000)]
  have h3 : 1 + arrhA 140 1200000 T ≠ 0 := by linarith [arrhA_pos (γ := 140) (T := T) (by norm_num : (0 : ℝ) < 1200000)]
  rw [det_fin_four]
  simp only [arrh4DJac, arrh4DState_0, arrh4DState_1, arrh4DState_2, arrh4DState_3, arrh4DdF, arrhU,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  field_simp [h1, h2, h3]
  ring

lemma arrh4DState_steady {Tc T : ℝ} (hF : arrh4DF Tc T = 0) :
    arrh4DRHS Tc (arrh4DState T) = 0 := by
  have h1 : 1 + arrhA 20 22000 T ≠ 0 := by linarith [arrhA_pos (γ := 20) (T := T) (by norm_num : (0 : ℝ) < 22000)]
  have h2 : 1 + arrhA 60 163000 T ≠ 0 := by linarith [arrhA_pos (γ := 60) (T := T) (by norm_num : (0 : ℝ) < 163000)]
  have h3 : 1 + arrhA 140 1200000 T ≠ 0 := by linarith [arrhA_pos (γ := 140) (T := T) (by norm_num : (0 : ℝ) < 1200000)]
  ext i
  fin_cases i
  · simp only [arrh4DRHS, arrh4DState_0, arrh4DState_1, arrh4DState_2, arrh4DState_3, Pi.zero_apply]
    field_simp [h1]; ring
  · simp only [arrh4DRHS, arrh4DState_0, arrh4DState_1, arrh4DState_2, arrh4DState_3, Pi.zero_apply]
    field_simp [h1, h2]; ring
  · simp only [arrh4DRHS, arrh4DState_0, arrh4DState_1, arrh4DState_2, arrh4DState_3, Pi.zero_apply]
    field_simp [h1, h2, h3]; ring
  · simp only [arrh4DRHS, arrh4DState_0, arrh4DState_1, arrh4DState_2, arrh4DState_3, Pi.zero_apply]
    unfold arrh4DF arrhU at hF
    field_simp [h1, h2, h3] at hF ⊢; linear_combination -hF

/-! #### Kernel-decidable 4D root, 4x4 Routh-Hurwitz, and fold checkers -/

def arrh4DFIv (Tc : ℚ) (T : QIv) : QIv :=
  let u1 := arrhUIv 20 22000 T
  let u2 := arrhUIv 60 163000 T
  let u3 := arrhUIv 140 1200000 T
  QIv.sub (QIv.sub T (QIv.const Tc))
    (QIv.mul u1 (QIv.add (QIv.const 2)
      (QIv.mul u2 (QIv.add (QIv.const 4) (QIv.mul (QIv.const 6) u3)))))

def arrh4DdFIv (T : QIv) : QIv :=
  let u1 := arrhUIv 20 22000 T; let u2 := arrhUIv 60 163000 T; let u3 := arrhUIv 140 1200000 T
  let du1 := arrhDUIv 20 22000 T; let du2 := arrhDUIv 60 163000 T; let du3 := arrhDUIv 140 1200000 T
  let h2 := QIv.add (QIv.const 4) (QIv.mul (QIv.const 6) u3)
  let h1 := QIv.add (QIv.const 2) (QIv.mul u2 h2)
  QIv.sub (QIv.const 1)
    (QIv.add (QIv.add (QIv.mul du1 h1) (QIv.mul (QIv.mul u1 du2) h2))
      (QIv.mul (QIv.mul (QIv.mul (QIv.const 6) u1) u2) du3))

noncomputable def arrh4Dd2F (T : ℝ) : ℝ :=
  let u1 := arrhU 20 22000 T; let u2 := arrhU 60 163000 T; let u3 := arrhU 140 1200000 T
  let du1 := (20 / T ^ 2) * u1 * (1 - u1)
  let du2 := (60 / T ^ 2) * u2 * (1 - u2)
  let du3 := (140 / T ^ 2) * u3 * (1 - u3)
  let d2u1 := (20 / T ^ 3) * u1 * (1 - u1) * ((20 / T) * (1 - 2 * u1) - 2)
  let d2u2 := (60 / T ^ 3) * u2 * (1 - u2) * ((60 / T) * (1 - 2 * u2) - 2)
  let d2u3 := (140 / T ^ 3) * u3 * (1 - u3) * ((140 / T) * (1 - 2 * u3) - 2)
  let h2 := 4 + 6 * u3
  let h1 := 2 + u2 * h2
  -(d2u1 * h1 + 2 * du1 * du2 * h2 + 12 * du1 * u2 * du3 +
    u1 * d2u2 * h2 + 12 * u1 * du2 * du3 + 6 * u1 * u2 * d2u3)

private lemma hasDerivAt_arrh4DdF {T : ℝ} (hT : T ≠ 0) :
    HasDerivAt arrh4DdF (arrh4Dd2F T) T := by
  have hu1 := hasDerivAt_arrhU 20 22000 (by norm_num) hT
  have hu2 := hasDerivAt_arrhU 60 163000 (by norm_num) hT
  have hu3 := hasDerivAt_arrhU 140 1200000 (by norm_num) hT
  have hdu1 := hasDerivAt_arrhDU 20 22000 (by norm_num) hT
  have hdu2 := hasDerivAt_arrhDU 60 163000 (by norm_num) hT
  have hdu3 := hasDerivAt_arrhDU 140 1200000 (by norm_num) hT
  have hh2 := (hu3.const_mul 6).const_add 4
  have hh1 := (hu2.mul hh2).const_add 2
  have hd := (((hdu1.mul hh1).add ((hu1.mul hdu2).mul hh2)).add
    (((hu1.const_mul 6).mul hu2).mul hdu3)).const_sub 1
  have hfun : (fun t : ℝ =>
      1 - ((((20 / t ^ 2) * arrhU 20 22000 t * (1 - arrhU 20 22000 t)) *
        (2 + arrhU 60 163000 t * (4 + 6 * arrhU 140 1200000 t)) +
        (arrhU 20 22000 t * ((60 / t ^ 2) * arrhU 60 163000 t * (1 - arrhU 60 163000 t))) *
          (4 + 6 * arrhU 140 1200000 t)) +
        ((6 * arrhU 20 22000 t) * arrhU 60 163000 t) *
          ((140 / t ^ 2) * arrhU 140 1200000 t * (1 - arrhU 140 1200000 t)))) =
      arrh4DdF := by ext t; unfold arrh4DdF; ring
  rw [hfun] at hd
  exact hd.congr_deriv (by unfold arrh4Dd2F; ring)

def arrh4Dd2FIv (T : QIv) : QIv :=
  let u1 := arrhUIv 20 22000 T; let u2 := arrhUIv 60 163000 T; let u3 := arrhUIv 140 1200000 T
  let du1 := arrhDUIv 20 22000 T; let du2 := arrhDUIv 60 163000 T; let du3 := arrhDUIv 140 1200000 T
  let d2u1 := arrhD2UIv 20 22000 T; let d2u2 := arrhD2UIv 60 163000 T; let d2u3 := arrhD2UIv 140 1200000 T
  let h2 := QIv.add (QIv.const 4) (QIv.mul (QIv.const 6) u3)
  let h1 := QIv.add (QIv.const 2) (QIv.mul u2 h2)
  QIv.neg (QIv.add
    (QIv.add (QIv.add (QIv.mul d2u1 h1)
      (QIv.mul (QIv.mul (QIv.mul (QIv.const 2) du1) du2) h2))
      (QIv.mul (QIv.mul (QIv.mul (QIv.const 12) du1) u2) du3))
    (QIv.add (QIv.add (QIv.mul (QIv.mul u1 d2u2) h2)
      (QIv.mul (QIv.mul (QIv.mul (QIv.const 12) u1) du2) du3))
      (QIv.mul (QIv.mul (QIv.mul (QIv.const 6) u1) u2) d2u3)))

/-- Exact `QIv` enclosure for `(c1, c3, c4, H2, H3)` of the 4x4 Jacobian `arrh4DJac (arrh4DState T)`. -/
def arrh4DRHIv (T : QIv) : QIv × QIv × QIv × QIv × QIv :=
  let a1 := QIv.mul (QIv.const 22000) (QIv.expNeg 8 (QIv.divPos (QIv.const 20) T))
  let a2 := QIv.mul (QIv.const 163000) (QIv.expNeg 8 (QIv.divPos (QIv.const 60) T))
  let a3 := QIv.mul (QIv.const 1200000) (QIv.expNeg 8 (QIv.divPos (QIv.const 140) T))
  let p1 := QIv.add (QIv.const 1) a1
  let p2 := QIv.add (QIv.const 1) a2
  let p3 := QIv.add (QIv.const 1) a3
  let u1 := QIv.divPos a1 p1
  let u2 := QIv.divPos a2 p2
  let u3 := QIv.divPos a3 p3
  let invT2 := QIv.invPos (QIv.mul T T)
  let r1 := QIv.mul (QIv.mul (QIv.const 20) invT2) u1
  let r2 := QIv.mul (QIv.mul (QIv.mul (QIv.const 60) invT2) u1) u2
  let r3 := QIv.mul (QIv.mul (QIv.mul (QIv.mul (QIv.const 140) invT2) u1) u2) u3
  let d4 := QIv.sub (QIv.sub (QIv.sub (QIv.const 1) (QIv.mul (QIv.const 2) r1))
      (QIv.mul (QIv.const 4) r2)) (QIv.mul (QIv.const 6) r3)
  let m03 := r1
  let m13 := QIv.sub r2 r1
  let m23 := QIv.sub r3 r2
  let m30 := QIv.neg (QIv.mul (QIv.const 2) a1)
  let m31 := QIv.neg (QIv.mul (QIv.const 4) a2)
  let m32 := QIv.neg (QIv.mul (QIv.const 6) a3)
  -- `M = -J` has entries:
  --  [p1,  0,  0, m03]
  --  [-a1, p2, 0, m13]
  --  [0,  -a2, p3, m23]
  --  [m30, m31, m32, d4]
  let c1 := QIv.add (QIv.add (QIv.add p1 p2) p3) d4
  let c2 := QIv.add
    (QIv.add (QIv.add (QIv.mul p1 p2) (QIv.mul p1 p3)) (QIv.sub (QIv.mul p1 d4) (QIv.mul m03 m30)))
    (QIv.add (QIv.add (QIv.mul p2 p3) (QIv.sub (QIv.mul p2 d4) (QIv.mul m13 m31)))
      (QIv.sub (QIv.mul p3 d4) (QIv.mul m23 m32)))
  let d012 := QIv.mul (QIv.mul p1 p2) p3
  let d013 := QIv.add
    (QIv.mul p1 (QIv.sub (QIv.mul p2 d4) (QIv.mul m13 m31)))
    (QIv.mul m03 (QIv.sub (QIv.mul (QIv.neg a1) m31) (QIv.mul p2 m30)))
  let d023 := QIv.sub
    (QIv.mul p1 (QIv.sub (QIv.mul p3 d4) (QIv.mul m23 m32)))
    (QIv.mul m03 (QIv.mul p3 m30))
  let d123 := QIv.add
    (QIv.mul p2 (QIv.sub (QIv.mul p3 d4) (QIv.mul m23 m32)))
    (QIv.mul m13 (QIv.sub (QIv.mul (QIv.neg a2) m32) (QIv.mul p3 m31)))
  let c3 := QIv.add (QIv.add (QIv.add d012 d013) d023) d123
  let c4 := QIv.mul (QIv.mul (QIv.mul p1 p2) p3) (arrh4DdFIv T)
  let h2 := QIv.sub (QIv.mul c1 c2) c3
  let h3 := QIv.sub (QIv.mul c3 h2) (QIv.mul (QIv.mul c1 c1) c4)
  (c1, c3, c4, h2, h3)

def checkArrh4DRoot (lo hi : ℚ) (stable : Bool) : Bool :=
  let I : QIv := ⟨lo, hi⟩
  let okDen (J : QIv) : Bool :=
    let a1 := QIv.mul (QIv.const 22000) (QIv.expNeg 8 (QIv.divPos (QIv.const 20) J))
    let a2 := QIv.mul (QIv.const 163000) (QIv.expNeg 8 (QIv.divPos (QIv.const 60) J))
    let a3 := QIv.mul (QIv.const 1200000) (QIv.expNeg 8 (QIv.divPos (QIv.const 140) J))
    decide (0 < (QIv.add (QIv.const 1) a1).lo ∧ 0 < (QIv.add (QIv.const 1) a2).lo ∧
      0 < (QIv.add (QIv.const 1) a3).lo)
  let fLo := arrh4DFIv 1 (QIv.const lo)
  let fHi := arrh4DFIv 1 (QIv.const hi)
  let (c1, c3, c4, h2, h3) := arrh4DRHIv I
  decide (0 < lo ∧ lo < hi ∧ 0 < (QIv.mul I I).lo) &&
  okDen (QIv.const lo) && okDen (QIv.const hi) && okDen I &&
  if stable then
    decide (fLo.hi < 0 ∧ 0 < fHi.lo ∧ 0 < c1.lo ∧ 0 < c3.lo ∧ 0 < c4.lo ∧ 0 < h2.lo ∧ 0 < h3.lo)
  else
    decide (0 < fLo.lo ∧ fHi.hi < 0 ∧ c4.hi < 0)

def checkArrh4DFold (lo hi : ℚ) (posToNeg : Bool) : Bool :=
  let I : QIv := ⟨lo, hi⟩
  let okDen (J : QIv) : Bool :=
    let a1 := QIv.mul (QIv.const 22000) (QIv.expNeg 8 (QIv.divPos (QIv.const 20) J))
    let a2 := QIv.mul (QIv.const 163000) (QIv.expNeg 8 (QIv.divPos (QIv.const 60) J))
    let a3 := QIv.mul (QIv.const 1200000) (QIv.expNeg 8 (QIv.divPos (QIv.const 140) J))
    decide (0 < (QIv.add (QIv.const 1) a1).lo ∧ 0 < (QIv.add (QIv.const 1) a2).lo ∧
      0 < (QIv.add (QIv.const 1) a3).lo)
  let dLo := arrh4DdFIv (QIv.const lo)
  let dHi := arrh4DdFIv (QIv.const hi)
  let d2I := arrh4Dd2FIv I
  let c3I := (arrh4DRHIv I).2.1
  let tcI := arrh4DFIv 0 I
  decide (0 < lo ∧ lo < hi ∧ 0 < tcI.lo ∧
    0 < (QIv.mul (QIv.const lo) (QIv.const lo)).lo ∧
    0 < (QIv.mul (QIv.const hi) (QIv.const hi)).lo ∧
    0 < (QIv.mul I I).lo ∧
    0 < (QIv.mul (QIv.mul I I) I).lo ∧
    0 < c3I.lo) &&
  okDen (QIv.const lo) && okDen (QIv.const hi) && okDen I &&
  if posToNeg then decide (0 < dLo.lo ∧ dHi.hi < 0 ∧ d2I.hi < 0)
  else decide (dLo.hi < 0 ∧ 0 < dHi.lo ∧ 0 < d2I.lo)

private lemma mem_arrh4DF_iv {Tc : ℚ} {I : QIv} {t : ℝ} (hI : I.mem t) (hIpos : 0 < I.lo)
    (h1 : 0 < (QIv.add (QIv.const 1) (QIv.mul (QIv.const 22000) (QIv.expNeg 8 (QIv.divPos (QIv.const 20) I)))).lo)
    (h2 : 0 < (QIv.add (QIv.const 1) (QIv.mul (QIv.const 163000) (QIv.expNeg 8 (QIv.divPos (QIv.const 60) I)))).lo)
    (h3 : 0 < (QIv.add (QIv.const 1) (QIv.mul (QIv.const 1200000) (QIv.expNeg 8 (QIv.divPos (QIv.const 140) I)))).lo) :
    (arrh4DFIv Tc I).mem (arrh4DF (Tc : ℝ) t) := by
  have hu1 := mem_arrhU_iv (g := 20) (Da := 22000) (by norm_num) hI hIpos h1
  have hu2 := mem_arrhU_iv (g := 60) (Da := 163000) (by norm_num) hI hIpos h2
  have hu3 := mem_arrhU_iv (g := 140) (Da := 1200000) (by norm_num) hI hIpos h3
  have h := QIv.mem_sub (QIv.mem_sub hI (QIv.mem_const Tc))
    (QIv.mem_mul hu1 (QIv.mem_add (QIv.mem_const 2)
      (QIv.mem_mul hu2 (QIv.mem_add (QIv.mem_const 4) (QIv.mem_mul (QIv.mem_const 6) hu3)))))
  have heq : t - (Tc : ℝ) - arrhU ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) t *
      (((2 : ℚ) : ℝ) + arrhU ((60 : ℚ) : ℝ) ((163000 : ℚ) : ℝ) t *
      (((4 : ℚ) : ℝ) + ((6 : ℚ) : ℝ) * arrhU ((140 : ℚ) : ℝ) ((1200000 : ℚ) : ℝ) t)) =
      arrh4DF (Tc : ℝ) t := by unfold arrh4DF; norm_num
  rwa [heq] at h

private lemma mem_arrh4DdF_iv {I : QIv} {t : ℝ} (hI : I.mem t) (hIpos : 0 < I.lo)
    (hI2 : 0 < (QIv.mul I I).lo)
    (h1 : 0 < (QIv.add (QIv.const 1) (QIv.mul (QIv.const 22000) (QIv.expNeg 8 (QIv.divPos (QIv.const 20) I)))).lo)
    (h2 : 0 < (QIv.add (QIv.const 1) (QIv.mul (QIv.const 163000) (QIv.expNeg 8 (QIv.divPos (QIv.const 60) I)))).lo)
    (h3 : 0 < (QIv.add (QIv.const 1) (QIv.mul (QIv.const 1200000) (QIv.expNeg 8 (QIv.divPos (QIv.const 140) I)))).lo) :
    (arrh4DdFIv I).mem (arrh4DdF t) := by
  have hu1 := mem_arrhU_iv (g := 20) (Da := 22000) (by norm_num) hI hIpos h1
  have hu2 := mem_arrhU_iv (g := 60) (Da := 163000) (by norm_num) hI hIpos h2
  have hu3 := mem_arrhU_iv (g := 140) (Da := 1200000) (by norm_num) hI hIpos h3
  have hdu1 := mem_arrhDU_iv (g := 20) (Da := 22000) (by norm_num) hI hIpos hI2 h1
  have hdu2 := mem_arrhDU_iv (g := 60) (Da := 163000) (by norm_num) hI hIpos hI2 h2
  have hdu3 := mem_arrhDU_iv (g := 140) (Da := 1200000) (by norm_num) hI hIpos hI2 h3
  have hh2 := QIv.mem_add (QIv.mem_const 4) (QIv.mem_mul (QIv.mem_const 6) hu3)
  have hh1 := QIv.mem_add (QIv.mem_const 2) (QIv.mem_mul hu2 hh2)
  have h := QIv.mem_sub (QIv.mem_const 1)
    (QIv.mem_add (QIv.mem_add (QIv.mem_mul hdu1 hh1) (QIv.mem_mul (QIv.mem_mul hu1 hdu2) hh2))
      (QIv.mem_mul (QIv.mem_mul (QIv.mem_mul (QIv.mem_const 6) hu1) hu2) hdu3))
  have heq : ((1 : ℚ) : ℝ) -
      ((((20 : ℚ) : ℝ) / t ^ 2 * arrhU ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) t *
          (1 - arrhU ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) t)) *
        (((2 : ℚ) : ℝ) + arrhU ((60 : ℚ) : ℝ) ((163000 : ℚ) : ℝ) t *
          (((4 : ℚ) : ℝ) + ((6 : ℚ) : ℝ) * arrhU ((140 : ℚ) : ℝ) ((1200000 : ℚ) : ℝ) t)) +
        arrhU ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) t *
          (((60 : ℚ) : ℝ) / t ^ 2 * arrhU ((60 : ℚ) : ℝ) ((163000 : ℚ) : ℝ) t *
            (1 - arrhU ((60 : ℚ) : ℝ) ((163000 : ℚ) : ℝ) t)) *
          (((4 : ℚ) : ℝ) + ((6 : ℚ) : ℝ) * arrhU ((140 : ℚ) : ℝ) ((1200000 : ℚ) : ℝ) t) +
        ((6 : ℚ) : ℝ) * arrhU ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) t *
          arrhU ((60 : ℚ) : ℝ) ((163000 : ℚ) : ℝ) t *
          (((140 : ℚ) : ℝ) / t ^ 2 * arrhU ((140 : ℚ) : ℝ) ((1200000 : ℚ) : ℝ) t *
            (1 - arrhU ((140 : ℚ) : ℝ) ((1200000 : ℚ) : ℝ) t))) = arrh4DdF t := by
    unfold arrh4DdF; norm_num
  rwa [heq] at h

private lemma arrh4D_root_of_check {lo hi : ℚ} {stable : Bool}
    (hok : checkArrh4DRoot lo hi stable = true) :
    ∃ T : ℝ, (lo : ℝ) ≤ T ∧ T ≤ (hi : ℝ) ∧ 0 < T ∧
      arrh4DRHS 1 (arrh4DState T) = 0 ∧
      (∀ i, 0 < arrh4DState T i) ∧
      (stable = true → IsExpStable (arrh4DRHS 1) (arrh4DState T)) ∧
      (stable = false → IsUnstable (arrh4DRHS 1) (arrh4DState T)) := by
  unfold checkArrh4DRoot at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hlo0, hlohi, hI2⟩, ⟨h1Lo, h2Lo, h3Lo⟩⟩, ⟨h1Hi, h2Hi, h3Hi⟩⟩, ⟨h1I, h2I, h3I⟩⟩, hcond⟩
  have hloR : (0 : ℝ) < (lo : ℝ) := by exact_mod_cast hlo0
  have hlohiR : (lo : ℝ) < (hi : ℝ) := by exact_mod_cast hlohi
  have hcont : ContinuousOn (arrh4DF 1) (Set.Icc (lo : ℝ) (hi : ℝ)) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hdu1 := hasDerivAt_arrhU 20 22000 (by norm_num) ht0
    have hdu2 := hasDerivAt_arrhU 60 163000 (by norm_num) ht0
    have hdu3 := hasDerivAt_arrhU 140 1200000 (by norm_num) ht0
    have hd := ((hasDerivAt_id t).sub_const 1).sub
      (hdu1.mul ((hdu2.mul ((hdu3.const_mul 6).const_add 4)).const_add 2))
    exact hd.continuousAt.continuousWithinAt
  have hfLo := mem_arrh4DF_iv (Tc := 1) (QIv.mem_const lo) hlo0 h1Lo h2Lo h3Lo
  have hfHi := mem_arrh4DF_iv (Tc := 1) (QIv.mem_const hi) (lt_trans hlo0 hlohi) h1Hi h2Hi h3Hi
  have hposState : ∀ T : ℝ, 0 < T → ∀ i, 0 < arrh4DState T i := by
    intro T hT i
    have ha1 := arrhA_pos (γ := 20) (T := T) (by norm_num : (0 : ℝ) < 22000)
    have ha2 := arrhA_pos (γ := 60) (T := T) (by norm_num : (0 : ℝ) < 163000)
    have ha3 := arrhA_pos (γ := 140) (T := T) (by norm_num : (0 : ℝ) < 1200000)
    fin_cases i <;> simp [arrh4DState] <;> positivity
  have hRH_mem : ∀ T : ℝ, (⟨lo, hi⟩ : QIv).mem T →
      let J := arrh4DJac (arrh4DState T)
      let R := arrh4DRHIv ⟨lo, hi⟩
      R.1.mem (rh4C1 J) ∧ R.2.1.mem (rh4C3 J) ∧ R.2.2.1.mem (rh4C4 J) ∧
      R.2.2.2.1.mem (rh4C1 J * rh4C2 J - rh4C3 J) ∧
      R.2.2.2.2.mem (rh4C3 J * (rh4C1 J * rh4C2 J - rh4C3 J) - (rh4C1 J) ^ 2 * rh4C4 J) := by
    intro T hTmem
    set a1 := arrhA 20 22000 T
    set a2 := arrhA 60 163000 T
    set a3 := arrhA 140 1200000 T
    set p1 := 1 + a1; set p2 := 1 + a2; set p3 := 1 + a3
    set r1 := a1 * (20 / T ^ 2) * (1 / p1)
    set r2 := a2 * (60 / T ^ 2) * (a1 / (p1 * p2))
    set r3 := a3 * (140 / T ^ 2) * (a1 * a2 / (p1 * p2 * p3))
    set d4 := 1 - 2 * r1 - 4 * r2 - 6 * r3
    have ha1I := mem_arrhA_iv (g := 20) (Da := 22000) (by norm_num) hTmem hlo0
    have ha2I := mem_arrhA_iv (g := 60) (Da := 163000) (by norm_num) hTmem hlo0
    have ha3I := mem_arrhA_iv (g := 140) (Da := 1200000) (by norm_num) hTmem hlo0
    have hp1I := QIv.mem_add (QIv.mem_const 1) ha1I
    have hp2I := QIv.mem_add (QIv.mem_const 1) ha2I
    have hp3I := QIv.mem_add (QIv.mem_const 1) ha3I
    have hu1I := QIv.mem_divPos ha1I hp1I h1I
    have hu2I := QIv.mem_divPos ha2I hp2I h2I
    have hu3I := QIv.mem_divPos ha3I hp3I h3I
    have hinvT2 := QIv.mem_invPos (by simpa [sq] using QIv.mem_mul hTmem hTmem : (QIv.mul ⟨lo, hi⟩ ⟨lo, hi⟩).mem (T ^ 2)) hI2
    have hr1_raw := QIv.mem_mul (QIv.mem_mul (QIv.mem_const 20) hinvT2) hu1I
    have er1 : ((20 : ℚ) : ℝ) * (T ^ 2)⁻¹ * (arrhA ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) T /
        (((1 : ℚ) : ℝ) + arrhA ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) T)) = r1 := by
      dsimp [r1, p1, a1]; norm_num; ring
    have hr1I := er1 ▸ hr1_raw
    have hr2_raw := QIv.mem_mul (QIv.mem_mul (QIv.mem_mul (QIv.mem_const 60) hinvT2) hu1I) hu2I
    have er2 : ((60 : ℚ) : ℝ) * (T ^ 2)⁻¹ * (arrhA ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) T /
        (((1 : ℚ) : ℝ) + arrhA ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) T)) *
        (arrhA ((60 : ℚ) : ℝ) ((163000 : ℚ) : ℝ) T /
        (((1 : ℚ) : ℝ) + arrhA ((60 : ℚ) : ℝ) ((163000 : ℚ) : ℝ) T)) = r2 := by
      dsimp [r2, p1, p2, a1, a2]; norm_num; simp only [div_eq_mul_inv, mul_inv]; ring
    have hr2I := er2 ▸ hr2_raw
    have hr3_raw := QIv.mem_mul (QIv.mem_mul (QIv.mem_mul (QIv.mem_mul (QIv.mem_const 140) hinvT2) hu1I) hu2I) hu3I
    have er3 : ((140 : ℚ) : ℝ) * (T ^ 2)⁻¹ * (arrhA ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) T /
        (((1 : ℚ) : ℝ) + arrhA ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) T)) *
        (arrhA ((60 : ℚ) : ℝ) ((163000 : ℚ) : ℝ) T /
        (((1 : ℚ) : ℝ) + arrhA ((60 : ℚ) : ℝ) ((163000 : ℚ) : ℝ) T)) *
        (arrhA ((140 : ℚ) : ℝ) ((1200000 : ℚ) : ℝ) T /
        (((1 : ℚ) : ℝ) + arrhA ((140 : ℚ) : ℝ) ((1200000 : ℚ) : ℝ) T)) = r3 := by
      dsimp [r3, p1, p2, p3, a1, a2, a3]; norm_num; simp only [div_eq_mul_inv, mul_inv]; ring
    have hr3I := er3 ▸ hr3_raw
    have hd4I := QIv.mem_sub (QIv.mem_sub (QIv.mem_sub (QIv.mem_const 1)
      (QIv.mem_mul (QIv.mem_const 2) hr1I)) (QIv.mem_mul (QIv.mem_const 4) hr2I))
      (QIv.mem_mul (QIv.mem_const 6) hr3I)
    have hm13 := QIv.mem_sub hr2I hr1I
    have hm23 := QIv.mem_sub hr3I hr2I
    have hm30 := QIv.mem_neg (QIv.mem_mul (QIv.mem_const 2) ha1I)
    have hm31 := QIv.mem_neg (QIv.mem_mul (QIv.mem_const 4) ha2I)
    have hm32 := QIv.mem_neg (QIv.mem_mul (QIv.mem_const 6) ha3I)
    have hc1I := QIv.mem_add (QIv.mem_add (QIv.mem_add hp1I hp2I) hp3I) hd4I
    have hc2I := QIv.mem_add
      (QIv.mem_add (QIv.mem_add (QIv.mem_mul hp1I hp2I) (QIv.mem_mul hp1I hp3I))
        (QIv.mem_sub (QIv.mem_mul hp1I hd4I) (QIv.mem_mul hr1I hm30)))
      (QIv.mem_add (QIv.mem_add (QIv.mem_mul hp2I hp3I)
        (QIv.mem_sub (QIv.mem_mul hp2I hd4I) (QIv.mem_mul hm13 hm31)))
        (QIv.mem_sub (QIv.mem_mul hp3I hd4I) (QIv.mem_mul hm23 hm32)))
    have hd012 := QIv.mem_mul (QIv.mem_mul hp1I hp2I) hp3I
    have hd013 := QIv.mem_add
      (QIv.mem_mul hp1I (QIv.mem_sub (QIv.mem_mul hp2I hd4I) (QIv.mem_mul hm13 hm31)))
      (QIv.mem_mul hr1I (QIv.mem_sub (QIv.mem_mul (QIv.mem_neg ha1I) hm31) (QIv.mem_mul hp2I hm30)))
    have hd023 := QIv.mem_sub
      (QIv.mem_mul hp1I (QIv.mem_sub (QIv.mem_mul hp3I hd4I) (QIv.mem_mul hm23 hm32)))
      (QIv.mem_mul hr1I (QIv.mem_mul hp3I hm30))
    have hd123 := QIv.mem_add
      (QIv.mem_mul hp2I (QIv.mem_sub (QIv.mem_mul hp3I hd4I) (QIv.mem_mul hm23 hm32)))
      (QIv.mem_mul hm13 (QIv.mem_sub (QIv.mem_mul (QIv.mem_neg ha2I) hm32) (QIv.mem_mul hp3I hm31)))
    have hc3I := QIv.mem_add (QIv.mem_add (QIv.mem_add hd012 hd013) hd023) hd123
    have hdFI := mem_arrh4DdF_iv hTmem hlo0 hI2 h1I h2I h3I
    have hc4I := QIv.mem_mul (QIv.mem_mul (QIv.mem_mul hp1I hp2I) hp3I) hdFI
    have hh2I := QIv.mem_sub (QIv.mem_mul hc1I hc2I) hc3I
    have hh3I := QIv.mem_sub (QIv.mem_mul hc3I hh2I) (QIv.mem_mul (QIv.mem_mul hc1I hc1I) hc4I)
    have ec1 : rh4C1 (arrh4DJac (arrh4DState T)) = p1 + p2 + p3 + d4 := by
      simp [rh4C1, arrh4DJac, arrh4DState, p1, p2, p3, d4, r1, r2, r3, a1, a2, a3]; ring
    have ec2 : rh4C2 (arrh4DJac (arrh4DState T)) =
        (p1 * p2 + p1 * p3 + (p1 * d4 - r1 * -(2 * a1))) +
        ((p2 * p3 + (p2 * d4 - (r2 - r1) * -(4 * a2))) + (p3 * d4 - (r3 - r2) * -(6 * a3))) := by
      simp [rh4C2, minor2, arrh4DJac, arrh4DState, p1, p2, p3, d4, r1, r2, r3, a1, a2, a3]; ring
    have ec3 : rh4C3 (arrh4DJac (arrh4DState T)) =
        p1 * p2 * p3 +
        (p1 * (p2 * d4 - (r2 - r1) * -(4 * a2)) + r1 * (-a1 * -(4 * a2) - p2 * -(2 * a1))) +
        (p1 * (p3 * d4 - (r3 - r2) * -(6 * a3)) - r1 * (p3 * -(2 * a1))) +
        (p2 * (p3 * d4 - (r3 - r2) * -(6 * a3)) + (r2 - r1) * (-a2 * -(6 * a3) - p3 * -(4 * a2))) := by
      simp [rh4C3, minor3, arrh4DJac, arrh4DState, p1, p2, p3, d4, r1, r2, r3, a1, a2, a3]; ring
    have ec4 : rh4C4 (arrh4DJac (arrh4DState T)) = p1 * p2 * p3 * arrh4DdF T := by
      unfold rh4C4; exact arrh4D_schur_det T
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [ec1]; simpa [arrh4DRHIv] using hc1I
    · rw [ec3]; simpa [arrh4DRHIv] using hc3I
    · rw [ec4]; simpa [arrh4DRHIv] using hc4I
    · rw [ec1, ec2, ec3]; simpa [arrh4DRHIv] using hh2I
    · rw [ec1, ec2, ec3, ec4, sq]; simpa [arrh4DRHIv] using hh3I
  cases stable with
  | true =>
    simp only [↓reduceIte, decide_eq_true_eq] at hcond
    have hneg : arrh4DF 1 (lo : ℝ) < 0 := by
      have := QIv.neg_of_hi_neg hfLo hcond.1; norm_num at this; exact this
    have hpos : 0 < arrh4DF 1 (hi : ℝ) := by
      have := QIv.pos_of_lo_pos hfHi hcond.2.1; norm_num at this; exact this
    rcases intermediate_value_Icc (le_of_lt hlohiR) hcont ⟨le_of_lt hneg, le_of_lt hpos⟩ with ⟨T, hTmem, hF0⟩
    have hTpos : 0 < T := by linarith [hTmem.1]
    have ⟨hc1m, hc3m, hc4m, hh2m, hh3m⟩ := hRH_mem T hTmem
    have hstab := (routh_hurwitz_stable_4x4 (arrh4DJac (arrh4DState T))
      (QIv.pos_of_lo_pos hc1m hcond.2.2.1)
      (QIv.pos_of_lo_pos hc3m hcond.2.2.2.1)
      (QIv.pos_of_lo_pos hc4m hcond.2.2.2.2.1)
      (QIv.pos_of_lo_pos hh2m hcond.2.2.2.2.2.1)
      (QIv.pos_of_lo_pos hh3m hcond.2.2.2.2.2.2)).2
    have hfmat : fderivMatrix (arrh4DRHS 1) (arrh4DState T) = arrh4DJac (arrh4DState T) :=
      fderivMatrix_arrh4D_eq 1 (by simp [arrh4DState]; exact ne_of_gt hTpos)
    refine ⟨T, hTmem.1, hTmem.2, hTpos, arrh4DState_steady hF0, hposState T hTpos,
      fun _ => by simpa [IsExpStable, hfmat] using hstab, fun h => Bool.noConfusion h⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcond
    have hpos : 0 < arrh4DF 1 (lo : ℝ) := by
      have := QIv.pos_of_lo_pos hfLo hcond.1; norm_num at this; exact this
    have hneg : arrh4DF 1 (hi : ℝ) < 0 := by
      have := QIv.neg_of_hi_neg hfHi hcond.2.1; norm_num at this; exact this
    rcases intermediate_value_Icc' (le_of_lt hlohiR) hcont ⟨le_of_lt hneg, le_of_lt hpos⟩ with ⟨T, hTmem, hF0⟩
    have hTpos : 0 < T := by linarith [hTmem.1]
    have ⟨_, _, hc4m, _, _⟩ := hRH_mem T hTmem
    have hdet_neg : (arrh4DJac (arrh4DState T)).det < 0 :=
      QIv.neg_of_hi_neg hc4m hcond.2.2
    have hunst := (unstable_4x4_of_det_neg (arrh4DJac (arrh4DState T)) hdet_neg).2
    have hfmat : fderivMatrix (arrh4DRHS 1) (arrh4DState T) = arrh4DJac (arrh4DState T) :=
      fderivMatrix_arrh4D_eq 1 (by simp [arrh4DState]; exact ne_of_gt hTpos)
    refine ⟨T, hTmem.1, hTmem.2, hTpos, arrh4DState_steady hF0, hposState T hTpos,
      fun h => Bool.noConfusion h, fun _ => by simpa [IsUnstable, hfmat] using hunst⟩

private lemma mem_arrh4Dd2F_iv {I : QIv} {t : ℝ} (hI : I.mem t) (hIpos : 0 < I.lo)
    (hI2 : 0 < (QIv.mul I I).lo) (hI3 : 0 < (QIv.mul (QIv.mul I I) I).lo)
    (h1 : 0 < (QIv.add (QIv.const 1) (QIv.mul (QIv.const 22000) (QIv.expNeg 8 (QIv.divPos (QIv.const 20) I)))).lo)
    (h2 : 0 < (QIv.add (QIv.const 1) (QIv.mul (QIv.const 163000) (QIv.expNeg 8 (QIv.divPos (QIv.const 60) I)))).lo)
    (h3 : 0 < (QIv.add (QIv.const 1) (QIv.mul (QIv.const 1200000) (QIv.expNeg 8 (QIv.divPos (QIv.const 140) I)))).lo) :
    (arrh4Dd2FIv I).mem (arrh4Dd2F t) := by
  have hu1 := mem_arrhU_iv (g := 20) (Da := 22000) (by norm_num) hI hIpos h1
  have hu2 := mem_arrhU_iv (g := 60) (Da := 163000) (by norm_num) hI hIpos h2
  have hu3 := mem_arrhU_iv (g := 140) (Da := 1200000) (by norm_num) hI hIpos h3
  have hdu1 := mem_arrhDU_iv (g := 20) (Da := 22000) (by norm_num) hI hIpos hI2 h1
  have hdu2 := mem_arrhDU_iv (g := 60) (Da := 163000) (by norm_num) hI hIpos hI2 h2
  have hdu3 := mem_arrhDU_iv (g := 140) (Da := 1200000) (by norm_num) hI hIpos hI2 h3
  have hd2u1 := mem_arrhD2U_iv (g := 20) (Da := 22000) (by norm_num) hI hIpos hI3 h1
  have hd2u2 := mem_arrhD2U_iv (g := 60) (Da := 163000) (by norm_num) hI hIpos hI3 h2
  have hd2u3 := mem_arrhD2U_iv (g := 140) (Da := 1200000) (by norm_num) hI hIpos hI3 h3
  have hh2 := QIv.mem_add (QIv.mem_const 4) (QIv.mem_mul (QIv.mem_const 6) hu3)
  have hh1 := QIv.mem_add (QIv.mem_const 2) (QIv.mem_mul hu2 hh2)
  have h := QIv.mem_neg (QIv.mem_add
    (QIv.mem_add (QIv.mem_add (QIv.mem_mul hd2u1 hh1)
      (QIv.mem_mul (QIv.mem_mul (QIv.mem_mul (QIv.mem_const 2) hdu1) hdu2) hh2))
      (QIv.mem_mul (QIv.mem_mul (QIv.mem_mul (QIv.mem_const 12) hdu1) hu2) hdu3))
    (QIv.mem_add (QIv.mem_add (QIv.mem_mul (QIv.mem_mul hu1 hd2u2) hh2)
      (QIv.mem_mul (QIv.mem_mul (QIv.mem_mul (QIv.mem_const 12) hu1) hdu2) hdu3))
      (QIv.mem_mul (QIv.mem_mul (QIv.mem_mul (QIv.mem_const 6) hu1) hu2) hd2u3)))
  simpa [arrh4Dd2FIv, arrh4Dd2F] using h

private lemma mem_arrh4DC3_iv {I : QIv} {T : ℝ} (hTmem : I.mem T) (hIpos : 0 < I.lo)
    (hI2 : 0 < (QIv.mul I I).lo)
    (h1I : 0 < (QIv.add (QIv.const 1) (QIv.mul (QIv.const 22000) (QIv.expNeg 8 (QIv.divPos (QIv.const 20) I)))).lo)
    (h2I : 0 < (QIv.add (QIv.const 1) (QIv.mul (QIv.const 163000) (QIv.expNeg 8 (QIv.divPos (QIv.const 60) I)))).lo)
    (h3I : 0 < (QIv.add (QIv.const 1) (QIv.mul (QIv.const 1200000) (QIv.expNeg 8 (QIv.divPos (QIv.const 140) I)))).lo) :
    (arrh4DRHIv I).2.1.mem (rh4C3 (arrh4DJac (arrh4DState T))) := by
  let a1 := arrhA 20 22000 T; let a2 := arrhA 60 163000 T; let a3 := arrhA 140 1200000 T
  let p1 := 1 + a1; let p2 := 1 + a2; let p3 := 1 + a3
  let r1 := a1 * (20 / T ^ 2) * (1 / p1)
  let r2 := a2 * (60 / T ^ 2) * (a1 / (p1 * p2))
  let r3 := a3 * (140 / T ^ 2) * (a1 * a2 / (p1 * p2 * p3))
  let d4 := 1 - 2 * r1 - 4 * r2 - 6 * r3
  have ha1I := mem_arrhA_iv (g := 20) (Da := 22000) (by norm_num) hTmem hIpos
  have ha2I := mem_arrhA_iv (g := 60) (Da := 163000) (by norm_num) hTmem hIpos
  have ha3I := mem_arrhA_iv (g := 140) (Da := 1200000) (by norm_num) hTmem hIpos
  have hp1I := QIv.mem_add (QIv.mem_const 1) ha1I
  have hp2I := QIv.mem_add (QIv.mem_const 1) ha2I
  have hp3I := QIv.mem_add (QIv.mem_const 1) ha3I
  have hu1I := QIv.mem_divPos ha1I hp1I h1I
  have hu2I := QIv.mem_divPos ha2I hp2I h2I
  have hu3I := QIv.mem_divPos ha3I hp3I h3I
  have hinvT2 := QIv.mem_invPos (by simpa [sq] using QIv.mem_mul hTmem hTmem : (QIv.mul I I).mem (T ^ 2)) hI2
  have hr1_raw := QIv.mem_mul (QIv.mem_mul (QIv.mem_const 20) hinvT2) hu1I
  have er1 : ((20 : ℚ) : ℝ) * (T ^ 2)⁻¹ * (arrhA ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) T /
      (((1 : ℚ) : ℝ) + arrhA ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) T)) = r1 := by
    dsimp [r1, p1, a1]; norm_num; ring
  have hr1I := er1 ▸ hr1_raw
  have hr2_raw := QIv.mem_mul (QIv.mem_mul (QIv.mem_mul (QIv.mem_const 60) hinvT2) hu1I) hu2I
  have er2 : ((60 : ℚ) : ℝ) * (T ^ 2)⁻¹ * (arrhA ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) T /
      (((1 : ℚ) : ℝ) + arrhA ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) T)) *
      (arrhA ((60 : ℚ) : ℝ) ((163000 : ℚ) : ℝ) T /
      (((1 : ℚ) : ℝ) + arrhA ((60 : ℚ) : ℝ) ((163000 : ℚ) : ℝ) T)) = r2 := by
    dsimp [r2, p1, p2, a1, a2]; norm_num; simp only [div_eq_mul_inv, mul_inv]; ring
  have hr2I := er2 ▸ hr2_raw
  have hr3_raw := QIv.mem_mul (QIv.mem_mul (QIv.mem_mul (QIv.mem_mul (QIv.mem_const 140) hinvT2) hu1I) hu2I) hu3I
  have er3 : ((140 : ℚ) : ℝ) * (T ^ 2)⁻¹ * (arrhA ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) T /
      (((1 : ℚ) : ℝ) + arrhA ((20 : ℚ) : ℝ) ((22000 : ℚ) : ℝ) T)) *
      (arrhA ((60 : ℚ) : ℝ) ((163000 : ℚ) : ℝ) T /
      (((1 : ℚ) : ℝ) + arrhA ((60 : ℚ) : ℝ) ((163000 : ℚ) : ℝ) T)) *
      (arrhA ((140 : ℚ) : ℝ) ((1200000 : ℚ) : ℝ) T /
      (((1 : ℚ) : ℝ) + arrhA ((140 : ℚ) : ℝ) ((1200000 : ℚ) : ℝ) T)) = r3 := by
    dsimp [r3, p1, p2, p3, a1, a2, a3]; norm_num; simp only [div_eq_mul_inv, mul_inv]; ring
  have hr3I := er3 ▸ hr3_raw
  have hd4I := QIv.mem_sub (QIv.mem_sub (QIv.mem_sub (QIv.mem_const 1)
    (QIv.mem_mul (QIv.mem_const 2) hr1I)) (QIv.mem_mul (QIv.mem_const 4) hr2I))
    (QIv.mem_mul (QIv.mem_const 6) hr3I)
  have hm13 := QIv.mem_sub hr2I hr1I
  have hm23 := QIv.mem_sub hr3I hr2I
  have hm30 := QIv.mem_neg (QIv.mem_mul (QIv.mem_const 2) ha1I)
  have hm31 := QIv.mem_neg (QIv.mem_mul (QIv.mem_const 4) ha2I)
  have hm32 := QIv.mem_neg (QIv.mem_mul (QIv.mem_const 6) ha3I)
  have hc3I := QIv.mem_add
    (QIv.mem_add (QIv.mem_add (QIv.mem_mul (QIv.mem_mul hp1I hp2I) hp3I)
      (QIv.mem_add
        (QIv.mem_mul hp1I (QIv.mem_sub (QIv.mem_mul hp2I hd4I) (QIv.mem_mul hm13 hm31)))
        (QIv.mem_mul hr1I (QIv.mem_sub (QIv.mem_mul (QIv.mem_neg ha1I) hm31) (QIv.mem_mul hp2I hm30)))))
      (QIv.mem_sub
        (QIv.mem_mul hp1I (QIv.mem_sub (QIv.mem_mul hp3I hd4I) (QIv.mem_mul hm23 hm32)))
        (QIv.mem_mul hr1I (QIv.mem_mul hp3I hm30))))
    (QIv.mem_add
      (QIv.mem_mul hp2I (QIv.mem_sub (QIv.mem_mul hp3I hd4I) (QIv.mem_mul hm23 hm32)))
      (QIv.mem_mul hm13 (QIv.mem_sub (QIv.mem_mul (QIv.mem_neg ha2I) hm32) (QIv.mem_mul hp3I hm31))))
  have ec3 : rh4C3 (arrh4DJac (arrh4DState T)) =
      p1 * p2 * p3 +
      (p1 * (p2 * d4 - (r2 - r1) * -(4 * a2)) + r1 * (-a1 * -(4 * a2) - p2 * -(2 * a1))) +
      (p1 * (p3 * d4 - (r3 - r2) * -(6 * a3)) - r1 * (p3 * -(2 * a1))) +
      (p2 * (p3 * d4 - (r3 - r2) * -(6 * a3)) + (r2 - r1) * (-a2 * -(6 * a3) - p3 * -(4 * a2))) := by
    simp [rh4C3, minor3, arrh4DJac, arrh4DState, p1, p2, p3, d4, r1, r2, r3, a1, a2, a3]; ring
  rw [ec3]; simpa [arrh4DRHIv] using hc3I

private lemma arrh4D_fold_of_check {lo hi : ℚ} {posToNeg : Bool}
    (hok : checkArrh4DFold lo hi posToNeg = true) :
    ∃ T Tc : ℝ, (lo : ℝ) ≤ T ∧ T ≤ (hi : ℝ) ∧ 0 < T ∧ 0 < Tc ∧
      (∀ i, 0 < arrh4DState T i) ∧
      arrh4DRHS Tc (arrh4DState T) = 0 ∧
      (fderivMatrix (arrh4DRHS Tc) (arrh4DState T)).det = 0 ∧
      0 < rh4C3 (fderivMatrix (arrh4DRHS Tc) (arrh4DState T)) ∧
      deriv arrh4DdF T ≠ 0 ∧
      deriv (fun tc => arrh4DF tc T) Tc = -1 := by
  unfold checkArrh4DFold at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hlo0, hlohi, htcPos, hlo2, hhi2, hI2, hI3, hc3pos⟩, ⟨h1Lo, h2Lo, h3Lo⟩⟩, ⟨h1Hi, h2Hi, h3Hi⟩⟩, ⟨h1I, h2I, h3I⟩⟩, hcond⟩
  have hloR : (0 : ℝ) < (lo : ℝ) := by exact_mod_cast hlo0
  have hlohiR : (lo : ℝ) < (hi : ℝ) := by exact_mod_cast hlohi
  have hcont : ContinuousOn arrh4DdF (Set.Icc (lo : ℝ) (hi : ℝ)) := fun t ht =>
    (hasDerivAt_arrh4DdF (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hdLo := mem_arrh4DdF_iv (QIv.mem_const lo) hlo0 hlo2 h1Lo h2Lo h3Lo
  have hdHi := mem_arrh4DdF_iv (QIv.mem_const hi) (lt_trans hlo0 hlohi) hhi2 h1Hi h2Hi h3Hi
  have hex : ∃ T ∈ Set.Icc (lo : ℝ) (hi : ℝ), arrh4DdF T = 0 := by
    cases posToNeg with
    | true =>
      simp only [↓reduceIte, decide_eq_true_eq] at hcond
      exact intermediate_value_Icc' (le_of_lt hlohiR) hcont
        ⟨le_of_lt (QIv.neg_of_hi_neg hdHi hcond.2.1), le_of_lt (QIv.pos_of_lo_pos hdLo hcond.1)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcond
      exact intermediate_value_Icc (le_of_lt hlohiR) hcont
        ⟨le_of_lt (QIv.neg_of_hi_neg hdLo hcond.1), le_of_lt (QIv.pos_of_lo_pos hdHi hcond.2.1)⟩
  rcases hex with ⟨T, hTmem, hd0⟩
  have hTpos : 0 < T := by linarith [hTmem.1]
  let Tc : ℝ := arrh4DF 0 T
  have hTc_pos : 0 < Tc := by
    have hm := mem_arrh4DF_iv (Tc := 0) (I := ⟨lo, hi⟩) hTmem hlo0 h1I h2I h3I
    have h := QIv.pos_of_lo_pos hm htcPos
    norm_num at h
    exact h
  have hF0 : arrh4DF Tc T = 0 := by dsimp [Tc, arrh4DF]; ring
  have hfmat : fderivMatrix (arrh4DRHS Tc) (arrh4DState T) = arrh4DJac (arrh4DState T) :=
    fderivMatrix_arrh4D_eq Tc (by simp [arrh4DState]; exact ne_of_gt hTpos)
  have hdet0 : (fderivMatrix (arrh4DRHS Tc) (arrh4DState T)).det = 0 := by
    rw [hfmat, arrh4D_schur_det T, hd0, mul_zero]
  have hc3_pos : 0 < rh4C3 (fderivMatrix (arrh4DRHS Tc) (arrh4DState T)) := by
    rw [hfmat]
    exact QIv.pos_of_lo_pos (mem_arrh4DC3_iv (I := ⟨lo, hi⟩) hTmem hlo0 hI2 h1I h2I h3I) hc3pos
  have hd2_ne : deriv arrh4DdF T ≠ 0 := by
    rw [(hasDerivAt_arrh4DdF (ne_of_gt hTpos)).deriv]
    have hm := mem_arrh4Dd2F_iv (I := ⟨lo, hi⟩) hTmem hlo0 hI2 hI3 h1I h2I h3I
    cases posToNeg with
    | true =>
      simp only [↓reduceIte, decide_eq_true_eq] at hcond
      exact ne_of_lt (QIv.neg_of_hi_neg hm hcond.2.2)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcond
      exact ne_of_gt (QIv.pos_of_lo_pos hm hcond.2.2)
  have hparam : deriv (fun tc => arrh4DF tc T) Tc = -1 := by
    have hfun : (fun tc => arrh4DF tc T) =
        fun tc => (T - arrhU 20 22000 T * (2 + arrhU 60 163000 T * (4 + 6 * arrhU 140 1200000 T))) - tc := by
      ext tc; unfold arrh4DF; ring
    rw [hfun]
    exact ((hasDerivAt_id Tc).const_sub _).deriv
  have hposState : ∀ i, 0 < arrh4DState T i := by
    intro i
    have ha1 := arrhA_pos (γ := 20) (T := T) (by norm_num : (0 : ℝ) < 22000)
    have ha2 := arrhA_pos (γ := 60) (T := T) (by norm_num : (0 : ℝ) < 163000)
    have ha3 := arrhA_pos (γ := 140) (T := T) (by norm_num : (0 : ℝ) < 1200000)
    fin_cases i <;> simp [arrh4DState] <;> positivity
  exact ⟨T, Tc, hTmem.1, hTmem.2, hTpos, hTc_pos, hposState, arrh4DState_steady hF0,
    hdet0, hc3_pos, hd2_ne, hparam⟩

private lemma cert_4D_E1 : checkArrh4DRoot 1 (101/100) true = true := by decide +kernel
private lemma cert_4D_E2 : checkArrh4DRoot 2 (201/100) false = true := by decide +kernel
private lemma cert_4D_E3 : checkArrh4DRoot (291/100) (73/25) true = true := by decide +kernel
private lemma cert_4D_E4 : checkArrh4DRoot 5 (501/100) false = true := by decide +kernel
private lemma cert_4D_E5 : checkArrh4DRoot (137/20) (343/50) true = true := by decide +kernel
private lemma cert_4D_E6 : checkArrh4DRoot (501/50) (1003/100) false = true := by decide +kernel
private lemma cert_4D_E7 : checkArrh4DRoot (1269/100) (127/10) true = true := by decide +kernel
private lemma cert_4D_F1 : checkArrh4DFold (79/50) (8/5) true = true := by decide +kernel
private lemma cert_4D_F2 : checkArrh4DFold (4753/2000) (951/400) false = true := by decide +kernel
private lemma cert_4D_F3 : checkArrh4DFold (207/50) (104/25) true = true := by decide +kernel
private lemma cert_4D_F4 : checkArrh4DFold (231/40) (2889/500) false = true := by decide +kernel
private lemma cert_4D_F5 : checkArrh4DFold (431/50) (216/25) true = true := by decide +kernel
private lemma cert_4D_F6 : checkArrh4DFold (56/5) (561/50) false = true := by decide +kernel

/-- Certified TETRASTABILITY (at least 7 steady states: 4 exponentially stable via 4x4 Routh-Hurwitz,
    3 unstable on Mathlib's `fderiv`) and 6 certified nondegenerate 4D saddle-node (fold)
    bifurcations (`f = 0`, `det J = 0`, simple zero eigenvalue `rh4C3 J > 0`, quadratic
    nondegeneracy `F4''(T*) ≠ 0`, and parameter transversality `∂_{Tc} F4 = -1`) for the
    3-reaction consecutive Arrhenius CSTR `A → B → C → D`. -/
theorem arrhenius_3rxn_tetrastable_7_and_folds :
    (∃ E : Fin 7 → (Fin 4 → ℝ),
      StrictMono (fun k => E k 3) ∧
      (∀ k i, 0 < E k i) ∧
      (∀ k, arrh4DRHS 1 (E k) = 0) ∧
      IsExpStable (arrh4DRHS 1) (E 0) ∧ IsUnstable (arrh4DRHS 1) (E 1) ∧
      IsExpStable (arrh4DRHS 1) (E 2) ∧ IsUnstable (arrh4DRHS 1) (E 3) ∧
      IsExpStable (arrh4DRHS 1) (E 4) ∧ IsUnstable (arrh4DRHS 1) (E 5) ∧
      IsExpStable (arrh4DRHS 1) (E 6)) ∧
    (∃ (X : Fin 6 → (Fin 4 → ℝ)) (Tc : Fin 6 → ℝ),
      StrictMono (fun k => X k 3) ∧
      (∀ k i, 0 < X k i) ∧ (∀ k, 0 < Tc k) ∧
      (∀ k, arrh4DRHS (Tc k) (X k) = 0) ∧
      (∀ k, (fderivMatrix (arrh4DRHS (Tc k)) (X k)).det = 0) ∧
      (∀ k, 0 < rh4C3 (fderivMatrix (arrh4DRHS (Tc k)) (X k))) ∧
      (∀ k, deriv arrh4DdF (X k 3) ≠ 0) ∧
      (∀ k, deriv (fun tc => arrh4DF tc (X k 3)) (Tc k) = -1)) := by
  rcases arrh4D_root_of_check cert_4D_E1 with ⟨T0, _, h0hi, _, hz0, hp0, hs0, _⟩
  rcases arrh4D_root_of_check cert_4D_E2 with ⟨T1, h1lo, h1hi, _, hz1, hp1, _, hs1⟩
  rcases arrh4D_root_of_check cert_4D_E3 with ⟨T2, h2lo, h2hi, _, hz2, hp2, hs2, _⟩
  rcases arrh4D_root_of_check cert_4D_E4 with ⟨T3, h3lo, h3hi, _, hz3, hp3, _, hs3⟩
  rcases arrh4D_root_of_check cert_4D_E5 with ⟨T4, h4lo, h4hi, _, hz4, hp4, hs4, _⟩
  rcases arrh4D_root_of_check cert_4D_E6 with ⟨T5, h5lo, h5hi, _, hz5, hp5, _, hs5⟩
  rcases arrh4D_root_of_check cert_4D_E7 with ⟨T6, h6lo, _, _, hz6, hp6, hs6, _⟩
  rcases arrh4D_fold_of_check cert_4D_F1 with ⟨Tf0, Tc0, _, hf0hi, _, htc0, hfp0, hfz0, hfd0, hfc0, hfn0, hft0⟩
  rcases arrh4D_fold_of_check cert_4D_F2 with ⟨Tf1, Tc1, hf1lo, hf1hi, _, htc1, hfp1, hfz1, hfd1, hfc1, hfn1, hft1⟩
  rcases arrh4D_fold_of_check cert_4D_F3 with ⟨Tf2, Tc2, hf2lo, hf2hi, _, htc2, hfp2, hfz2, hfd2, hfc2, hfn2, hft2⟩
  rcases arrh4D_fold_of_check cert_4D_F4 with ⟨Tf3, Tc3, hf3lo, hf3hi, _, htc3, hfp3, hfz3, hfd3, hfc3, hfn3, hft3⟩
  rcases arrh4D_fold_of_check cert_4D_F5 with ⟨Tf4, Tc4, hf4lo, hf4hi, _, htc4, hfp4, hfz4, hfd4, hfc4, hfn4, hft4⟩
  rcases arrh4D_fold_of_check cert_4D_F6 with ⟨Tf5, Tc5, hf5lo, _, _, htc5, hfp5, hfz5, hfd5, hfc5, hfn5, hft5⟩
  push_cast at h0hi h1lo h1hi h2lo h2hi h3lo h3hi h4lo h4hi h5lo h5hi h6lo
  push_cast at hf0hi hf1lo hf1hi hf2lo hf2hi hf3lo hf3hi hf4lo hf4hi hf5lo
  let E : Fin 7 → (Fin 4 → ℝ) :=
    ![arrh4DState T0, arrh4DState T1, arrh4DState T2, arrh4DState T3,
      arrh4DState T4, arrh4DState T5, arrh4DState T6]
  let X : Fin 6 → (Fin 4 → ℝ) :=
    ![arrh4DState Tf0, arrh4DState Tf1, arrh4DState Tf2,
      arrh4DState Tf3, arrh4DState Tf4, arrh4DState Tf5]
  let Tc : Fin 6 → ℝ := ![Tc0, Tc1, Tc2, Tc3, Tc4, Tc5]
  constructor
  · refine ⟨E, ?_, ?_, ?_, hs0 rfl, hs1 rfl, hs2 rfl, hs3 rfl, hs4 rfl, hs5 rfl, hs6 rfl⟩
    · apply strictMono_of_lt_succ
      intro i hi
      have hi' : i < 6 := by omega
      interval_cases i
      · change T0 < T1; linarith
      · change T1 < T2; linarith
      · change T2 < T3; linarith
      · change T3 < T4; linarith
      · change T4 < T5; linarith
      · change T5 < T6; linarith
    · intro k i; fin_cases k
      · exact hp0 i
      · exact hp1 i
      · exact hp2 i
      · exact hp3 i
      · exact hp4 i
      · exact hp5 i
      · exact hp6 i
    · intro k; fin_cases k
      · exact hz0
      · exact hz1
      · exact hz2
      · exact hz3
      · exact hz4
      · exact hz5
      · exact hz6
  · refine ⟨X, Tc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply strictMono_of_lt_succ
      intro i hi
      have hi' : i < 5 := by omega
      interval_cases i
      · change Tf0 < Tf1; linarith
      · change Tf1 < Tf2; linarith
      · change Tf2 < Tf3; linarith
      · change Tf3 < Tf4; linarith
      · change Tf4 < Tf5; linarith
    · intro k i; fin_cases k
      · exact hfp0 i
      · exact hfp1 i
      · exact hfp2 i
      · exact hfp3 i
      · exact hfp4 i
      · exact hfp5 i
    · intro k; fin_cases k
      · exact htc0
      · exact htc1
      · exact htc2
      · exact htc3
      · exact htc4
      · exact htc5
    · intro k; fin_cases k
      · exact hfz0
      · exact hfz1
      · exact hfz2
      · exact hfz3
      · exact hfz4
      · exact hfz5
    · intro k; fin_cases k
      · exact hfd0
      · exact hfd1
      · exact hfd2
      · exact hfd3
      · exact hfd4
      · exact hfd5
    · intro k; fin_cases k
      · exact hfc0
      · exact hfc1
      · exact hfc2
      · exact hfc3
      · exact hfc4
      · exact hfc5
    · intro k; fin_cases k
      · exact hfn0
      · exact hfn1
      · exact hfn2
      · exact hfn3
      · exact hfn4
      · exact hfn5
    · intro k; fin_cases k
      · exact hft0
      · exact hft1
      · exact hft2
      · exact hft3
      · exact hft4
      · exact hft5

end CRNTNonMass.Arrhenius
