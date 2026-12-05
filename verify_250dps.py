#!/usr/bin/env python3
"""
Standalone 250-digit mpmath + exact rational verifier for:
  "Sharp Multistability Thresholds, Certified Tetrastability, and Exact Fold
   Bifurcations in Non-Mass-Action Chemical Reaction Networks"

Verifies all three kinetic families independently at 250 decimal digits:
  1. Exact Arrhenius non-isothermal CSTRs (1D A->B cusp & bistability + 2 folds,
     3D A->B->C tristability + 4 folds, 4D A->B->C->D tetrastability + 6 folds).
  2. Real-exponent Hill 2-gene MISA networks (h = 3/2 quadrastability with 9
     equilibria + 2 symmetric and 2 asymmetric Moore-Spence folds; h = 5/4
     quadrastability with 9 equilibria; exact cusp-to-positivity window).
  3. Pure Michaelis-Menten 1-species networks (h = 1: exact rational identities
     for m = 4 tristability {1..5} + 4 folds and m = 6 tetrastability {1..7}).

Zero external solver dependencies; uses only Python stdlib + mpmath.
"""

from fractions import Fraction
import mpmath as mp

mp.mp.dps = 250
TOL_RES = mp.mpf("1e-235")


def check_eigenvalues_real_parts(J):
    """Compute eigenvalues of a small mpmath matrix J and return sorted Re(lambda)."""
    evals, _ = mp.eig(J)
    return sorted([mp.re(ev) for ev in evals])


def verify_arrhenius_1d():
    print("=" * 72)
    print("PILLAR 1A: 1-Reaction Exact Arrhenius CSTR (A -> B)")
    print("=" * 72)
    # Exact cusp at (Tc, B, gamma) = (1, 1, 8), (T*, Da*) = (4/3, (1/2) * exp(6))
    Tstar = mp.mpf(4) / 3
    Dastar = mp.mpf(1) / 2 * mp.exp(6)

    def G_cusp(T):
        a = Dastar * mp.exp(-8 / T)
        return T - 1 - a / (1 + a)

    g0 = G_cusp(Tstar)
    g1 = mp.diff(G_cusp, Tstar, 1)
    g2 = mp.diff(G_cusp, Tstar, 2)
    g3 = mp.diff(G_cusp, Tstar, 3)
    assert abs(g0) < TOL_RES
    assert abs(g1) < mp.mpf("1e-200")
    assert abs(g2) < mp.mpf("1e-180")
    assert abs(g3 - mp.mpf(81) / 8) < mp.mpf("1e-150")
    print(f"  [OK] Exact cusp at (Tc,B,g)=(1,1,8), T*=4/3, Da*=exp(6)/2: "
          f"|G|={mp.nstr(abs(g0),3)}, G'''={mp.nstr(g3,10)} (= 81/8)")

    # Bistable witness (Tc, B, gamma, Da) = (1, 2, 10, 150)
    def rhs1(T, Tc=mp.mpf(1)):
        a = mp.mpf(150) * mp.exp(-10 / T)
        return Tc - T + 2 * a / (1 + a)

    def drhs1(T):
        a = mp.mpf(150) * mp.exp(-10 / T)
        u = a / (1 + a)
        return -1 + 2 * (10 / T**2) * u * (1 - u)

    seeds = [mp.mpf("1.015"), mp.mpf("1.98"), mp.mpf("2.395")]
    roots = []
    stable_cnt = 0
    for idx, s in enumerate(seeds, 1):
        T = mp.findroot(rhs1, s)
        res = abs(rhs1(T))
        lam = drhs1(T)
        assert T > 0 and res < TOL_RES
        is_stab = lam < 0
        if is_stab:
            stable_cnt += 1
        roots.append(T)
        print(f"  [OK] 1D E{idx}: T={mp.nstr(T, 16)}, |res|={mp.nstr(res, 3)}, "
              f"f'={mp.nstr(lam, 8)} ({'STABLE' if is_stab else 'UNSTABLE'})")
    assert stable_cnt == 2 and all(roots[i] < roots[i + 1] for i in range(2))

    # 2 Exact folds in Tc
    for idx, s in enumerate([mp.mpf("1.41"), mp.mpf("2.185")], 1):
        Tf = mp.findroot(drhs1, s)
        a = mp.mpf(150) * mp.exp(-10 / Tf)
        Tcf = Tf - 2 * a / (1 + a)
        assert Tf > 0 and Tcf > 0 and abs(rhs1(Tf, Tcf)) < TOL_RES and abs(drhs1(Tf)) < TOL_RES
        print(f"  [OK] 1D Fold F{idx}: T*={mp.nstr(Tf, 16)}, Tc*={mp.nstr(Tcf, 16)}, "
              f"|F'|={mp.nstr(abs(drhs1(Tf)), 3)}")


def verify_arrhenius_consecutive(dim, Bs, gs, Das, root_seeds, fold_seeds, exp_stable):
    print("\n" + "=" * 72)
    print(f"PILLAR 1{'B' if dim == 3 else 'C'}: {dim - 1}-Reaction {dim}D Consecutive Arrhenius CSTR")
    print("=" * 72)
    n = dim - 1
    Bs_m = [mp.mpf(b) for b in Bs]
    gs_m = [mp.mpf(g) for g in gs]
    Das_m = [mp.mpf(d) for d in Das]

    def state_of_T(T):
        xs = []
        prod_u = mp.mpf(1)
        for g, Da in zip(gs_m, Das_m):
            a = Da * mp.exp(-g / T)
            xs.append(prod_u / (1 + a))
            prod_u = prod_u * (a / (1 + a))
        return xs + [T]

    def rhs_full(X, Tc=mp.mpf(1)):
        T = X[-1]
        rates = [Da * mp.exp(-g / T) * X[i] for i, (g, Da) in enumerate(zip(gs_m, Das_m))]
        out = [mp.mpf(1) - X[0] - rates[0]]
        for i in range(1, n):
            out.append(rates[i - 1] - X[i] - rates[i])
        out.append(Tc - T + sum(B * r for B, r in zip(Bs_m, rates)))
        return out

    def jac_full(X):
        T = X[-1]
        a = [Da * mp.exp(-g / T) for g, Da in zip(gs_m, Das_m)]
        r = [a[i] * (gs_m[i] / T**2) * X[i] for i in range(n)]
        J = mp.zeros(dim, dim)
        for i in range(n):
            J[i, i] = -(1 + a[i])
            if i > 0:
                J[i, i - 1] = a[i - 1]
            J[i, n] = -r[0] if i == 0 else (r[i - 1] - r[i])
            J[n, i] = Bs_m[i] * a[i]
        J[n, n] = sum(Bs_m[i] * r[i] for i in range(n)) - 1
        return J

    def scalar_F(T, Tc=mp.mpf(1)):
        v = mp.mpf(0)
        for B, g, Da in reversed(list(zip(Bs_m, gs_m, Das_m))):
            a = Da * mp.exp(-g / T)
            u = a / (1 + a)
            v = u * (B + v)
        return T - Tc - v

    def scalar_dF(T):
        us, dus = [], []
        for g, Da in zip(gs_m, Das_m):
            a = Da * mp.exp(-g / T)
            u = a / (1 + a)
            us.append(u)
            dus.append((g / T**2) * u * (1 - u))
        if n == 2:
            dH = dus[0] * (Bs_m[0] + Bs_m[1] * us[1]) + us[0] * dus[1] * Bs_m[1]
        else:
            h2 = Bs_m[1] + Bs_m[2] * us[2]
            h1 = Bs_m[0] + us[1] * h2
            dH = dus[0] * h1 + us[0] * dus[1] * h2 + us[0] * us[1] * dus[2] * Bs_m[2]
        return 1 - dH

    roots = []
    stable_cnt = 0
    for idx, s in enumerate(root_seeds, 1):
        T = mp.findroot(scalar_F, mp.mpf(s))
        X = state_of_T(T)
        res = max(abs(v) for v in rhs_full(X, mp.mpf(1)))
        assert all(v > 0 for v in X) and res < TOL_RES
        J = jac_full(X)
        re_eigs = check_eigenvalues_real_parts(J)
        is_stab = max(re_eigs) < 0
        if is_stab:
            stable_cnt += 1
        else:
            assert max(re_eigs) > 0
        # Verify Schur-complement identity det(-J) = prod(1+a_i) * F'(T)
        prod_1a = mp.mpf(1)
        for g, Da in zip(gs_m, Das_m):
            prod_1a *= (1 + Da * mp.exp(-g / T))
        schur_err = abs(mp.det(-J) - prod_1a * scalar_dF(T))
        assert schur_err < mp.mpf("1e-220") * (1 + abs(mp.det(-J)))
        roots.append(T)
        print(f"  [OK] {dim}D E{idx}: T={mp.nstr(T, 16)}, |res|_inf={mp.nstr(res, 3)}, "
              f"max Re(lam)={mp.nstr(max(re_eigs), 8)} ({'STABLE' if is_stab else 'UNSTABLE'})")
    assert stable_cnt == exp_stable
    assert all(roots[i] < roots[i + 1] for i in range(len(roots) - 1))

    folds = []
    for idx, s in enumerate(fold_seeds, 1):
        Tf = mp.findroot(scalar_dF, mp.mpf(s))
        Tcf = scalar_F(Tf, Tc=mp.mpf(0))
        Xf = state_of_T(Tf)
        res = max(abs(v) for v in rhs_full(Xf, Tcf))
        J = jac_full(Xf)
        detJ = mp.det(J)
        assert all(v > 0 for v in Xf) and Tcf > 0 and res < TOL_RES
        assert abs(detJ) < mp.mpf("1e-220") * (1 + mp.norm(J))
        folds.append((Tf, Tcf))
        print(f"  [OK] {dim}D Fold F{idx}: T*={mp.nstr(Tf, 16)}, Tc*={mp.nstr(Tcf, 16)}, "
              f"|det J|={mp.nstr(abs(detJ), 3)}")
    assert all(folds[i][0] < folds[i + 1][0] for i in range(len(folds) - 1))


def verify_hill_misa(h_num, h_den, a_frac, b_frac, K_val, x_seeds, check_folds=False):
    print("\n" + "=" * 72)
    print(f"PILLAR 2: 2-Gene Hill MISA at Non-Integer h = {h_num}/{h_den}, "
          f"(a, b, K) = ({a_frac}, {b_frac}, {K_val})")
    print("=" * 72)
    h = mp.mpf(h_num) / h_den
    a = mp.mpf(a_frac.numerator) / a_frac.denominator
    b = mp.mpf(b_frac.numerator) / b_frac.denominator
    K = mp.mpf(K_val)
    Kh = K**h

    # Verify exact cusp-to-positivity window a_fold(h) < a < a_0(h)
    a_fold = 4 * h / ((h + 1) ** (1 + 1 / h) * (h - 1) ** (1 - 1 / h))
    a_zero = h * (h - 1) ** (1 / h - 1)
    assert a_fold < a < a_zero
    print(f"  [OK] Cusp window: a_fold={mp.nstr(a_fold, 12)} < a={mp.nstr(a, 12)} < a_0={mp.nstr(a_zero, 12)}")

    def F(x, y, b_cur=b):
        xh, yh = x**h, y**h
        return (a * xh / (1 + xh) + b_cur / (Kh + yh) - x,
                a * yh / (1 + yh) + b_cur / (Kh + xh) - y)

    def Jmat(x, y, b_cur=b):
        xh, yh = x**h, y**h
        xh1, yh1 = x ** (h - 1), y ** (h - 1)
        j11 = a * h * xh1 / (1 + xh) ** 2 - 1
        j12 = -b_cur * h * yh1 / (Kh + yh) ** 2
        j21 = -b_cur * h * xh1 / (Kh + xh) ** 2
        j22 = a * h * yh1 / (1 + yh) ** 2 - 1
        return mp.matrix([[j11, j12], [j21, j22]])

    sols = []
    counts = {"STABLE": 0, "SADDLE": 0, "UNSTABLE": 0}
    for sx in x_seeds:
        for sy in x_seeds:
            sol = mp.findroot(lambda x, y: F(x, y), (mp.mpf(sx), mp.mpf(sy)))
            x, y = sol[0], sol[1]
            r1, r2 = F(x, y)
            res = max(abs(r1), abs(r2))
            assert x > 0 and y > 0 and res < TOL_RES
            J = Jmat(x, y)
            tr, det = J[0, 0] + J[1, 1], mp.det(J)
            if det > 0 and tr < 0:
                kind = "STABLE"
            elif det < 0:
                kind = "SADDLE"
            elif det > 0 and tr > 0:
                kind = "UNSTABLE"
            else:
                raise AssertionError("Degenerate equilibrium")
            counts[kind] += 1
            sols.append((x, y, kind))
            print(f"  [OK] E{len(sols)}: x={mp.nstr(x, 14)}, y={mp.nstr(y, 14)}, "
                  f"|res|={mp.nstr(res, 3)}, tr={mp.nstr(tr, 8)}, det={mp.nstr(det, 8)} ({kind})")
    assert len(sols) == 9 and counts == {"STABLE": 4, "SADDLE": 4, "UNSTABLE": 1}
    # Pairwise separation check
    min_sep = min(
        max(abs(sols[i][0] - sols[j][0]), abs(sols[i][1] - sols[j][1]))
        for i in range(9) for j in range(i + 1, 9)
    )
    assert min_sep > mp.mpf("1e-2")
    print(f"  [OK] 9 distinct equilibria verified: {counts}, min l_inf sep = {mp.nstr(min_sep, 6)}")

    if check_folds:
        # 2 exact symmetric 2D Moore-Spence folds (x = y, J11 + J12 = 0)
        def sym_b(x):
            xh = x**h
            return (Kh + xh) * (x - a * xh / (1 + xh))

        def sym_eig(x):
            J = Jmat(x, x, sym_b(x))
            return J[0, 0] + J[0, 1]

        sym_folds = []
        for idx, br in enumerate([(mp.mpf("0.09"), mp.mpf("0.25")),
                                  (mp.mpf("0.25"), mp.mpf("0.7225"))], 1):
            xf = mp.findroot(sym_eig, br, solver="anderson")
            bf = sym_b(xf)
            r1, r2 = F(xf, xf, bf)
            detJ = mp.det(Jmat(xf, xf, bf))
            assert xf > 0 and bf > 0 and max(abs(r1), abs(r2)) < TOL_RES and abs(detJ) < TOL_RES
            sym_folds.append((xf, bf))
            print(f"  [OK] 2D Symmetric Fold S{idx}: x*=y*={mp.nstr(xf, 16)}, "
                  f"b*={mp.nstr(bf, 16)}, |det J|={mp.nstr(abs(detJ), 3)}")
        assert sym_folds[0][0] < sym_folds[1][0]

        # 2 exact asymmetric 2D Moore-Spence folds (x != y, F=0, J*v=0, v0=1)
        def ms_sys(x, y, bc, v2):
            f1, f2 = F(x, y, bc)
            J = Jmat(x, y, bc)
            return (f1, f2, J[0, 0] + J[0, 1] * v2, J[1, 0] + J[1, 1] * v2)

        asym_seeds = [
            (mp.mpf("0.11"), mp.mpf("0.55"), mp.mpf("0.35"), mp.mpf("10.0")),
            (mp.mpf("0.55"), mp.mpf("0.11"), mp.mpf("0.35"), mp.mpf("0.1")),
        ]
        for idx, sd in enumerate(asym_seeds, 1):
            sol = mp.findroot(ms_sys, sd, maxsteps=120)
            xf, yf, bf, v2 = sol
            r1, r2 = F(xf, yf, bf)
            detJ = mp.det(Jmat(xf, yf, bf))
            assert xf > 0 and yf > 0 and bf > 0 and abs(xf - yf) > mp.mpf("1e-2")
            assert max(abs(r1), abs(r2)) < TOL_RES and abs(detJ) < TOL_RES
            print(f"  [OK] 2D Asymmetric Fold A{idx}: x*={mp.nstr(xf, 14)}, y*={mp.nstr(yf, 14)}, "
                  f"b*={mp.nstr(bf, 14)}, |det J|={mp.nstr(abs(detJ), 3)}")


def verify_michaelis_menten():
    print("\n" + "=" * 72)
    print("PILLAR 3: Pure Michaelis-Menten 1-Species Networks (h = 1)")
    print("=" * 72)

    # m = 4 exact rational verification at {1, 2, 3, 4, 5}
    def f4_exact(x: Fraction):
        return (5 - x - Fraction(120) * x / (1 + x) + Fraction(630) * x / (2 + x)
                - Fraction(1120) * x / (3 + x) + Fraction(630) * x / (4 + x))

    def df4_exact(x: Fraction):
        return (-1 - Fraction(120) / (1 + x) ** 2 + Fraction(1260) / (2 + x) ** 2
                - Fraction(3360) / (3 + x) ** 2 + Fraction(2520) / (4 + x) ** 2)

    expected_d4 = {1: Fraction(-1, 5), 2: Fraction(1, 60), 3: Fraction(-1, 210),
                   4: Fraction(1, 280), 5: Fraction(-1, 126)}
    for r in range(1, 6):
        assert f4_exact(Fraction(r)) == 0
        d = df4_exact(Fraction(r))
        assert d == expected_d4[r]
        print(f"  [OK] m=4 exact root x={r}: f({r})=0, f'({r})={d} "
              f"({'STABLE' if d < 0 else 'UNSTABLE'})")

    # 4 exact folds of m = 4 in v0
    def f4_mp(x, v0=mp.mpf(5)):
        return (v0 - x - 120 * x / (1 + x) + 630 * x / (2 + x)
                - 1120 * x / (3 + x) + 630 * x / (4 + x))

    def df4_mp(x):
        return (-1 - 120 / (1 + x) ** 2 + 1260 / (2 + x) ** 2
                - 3360 / (3 + x) ** 2 + 2520 / (4 + x) ** 2)

    for idx in range(1, 5):
        xf = mp.findroot(df4_mp, (mp.mpf(idx), mp.mpf(idx + 1)), solver="anderson")
        v0f = mp.mpf(5) - f4_mp(xf)
        assert idx < xf < idx + 1 and v0f > 0
        assert abs(f4_mp(xf, v0f)) < TOL_RES and abs(df4_mp(xf)) < TOL_RES
        print(f"  [OK] m=4 Fold F{idx}: x*={mp.nstr(xf, 16)}, v0*={mp.nstr(v0f, 16)}, "
              f"|f'|={mp.nstr(abs(df4_mp(xf)), 3)}")

    # m = 6 exact rational verification at {1, 2, 3, 4, 5, 6, 7}
    def f6_exact(x: Fraction):
        return (7 - x - Fraction(336) * x / (1 + x) + Fraction(3780) * x / (2 + x)
                - Fraction(16800) * x / (3 + x) + Fraction(34650) * x / (4 + x)
                - Fraction(33264) * x / (5 + x) + Fraction(12012) * x / (6 + x))

    def df6_exact(x: Fraction):
        return (-1 - Fraction(336) / (1 + x) ** 2 + Fraction(7560) / (2 + x) ** 2
                - Fraction(50400) / (3 + x) ** 2 + Fraction(138600) / (4 + x) ** 2
                - Fraction(166320) / (5 + x) ** 2 + Fraction(72072) / (6 + x) ** 2)

    for r in range(1, 8):
        assert f6_exact(Fraction(r)) == 0
        d = df6_exact(Fraction(r))
        assert (d < 0) if (r % 2 == 1) else (d > 0)
        print(f"  [OK] m=6 exact root x={r}: f({r})=0, f'({r})={d} "
              f"({'STABLE' if d < 0 else 'UNSTABLE'})")


if __name__ == "__main__":
    verify_arrhenius_1d()
    verify_arrhenius_consecutive(
        dim=3, Bs=[2, 4], gs=[20, 60], Das=[22000, 163000],
        root_seeds=["1.0001", "2.007", "2.915", "5.004", "6.843"],
        fold_seeds=["1.584", "2.377", "4.141", "5.776"],
        exp_stable=3,
    )
    verify_arrhenius_consecutive(
        dim=4, Bs=[2, 4, 6], gs=[20, 60, 140], Das=[22000, 163000, 1200000],
        root_seeds=["1.0001", "2.007", "2.915", "5.004", "6.854", "10.025", "12.695"],
        fold_seeds=["1.584", "2.377", "4.141", "5.776", "8.622", "11.205"],
        exp_stable=4,
    )
    verify_hill_misa(
        3, 2, Fraction(7, 4), Fraction(2, 5), 4,
        x_seeds=["0.1175", "0.3505", "0.6662"],
        check_folds=True,
    )
    verify_hill_misa(
        5, 4, Fraction(8, 5), Fraction(2, 5), 16,
        x_seeds=["0.045", "0.215", "0.60"],
        check_folds=False,
    )
    verify_michaelis_menten()
    print("\n" + "=" * 72)
    print("ALL 250-DIGIT & EXACT RATIONAL CHECKS PASSED 100%!")
    print("=" * 72)
