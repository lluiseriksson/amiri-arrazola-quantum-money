"""50-digit mpmath high-precision verification of all algebraic quantities,
asymmetric Pareto frontier coordinates, 1->3 cloning fidelities, q>=3 dichotomy
gaps, and hidden-matching quantum money noise thresholds.
"""

import json
from pathlib import Path
import mpmath as mp

mp.mp.dps = 50


def f12_q2(n):
    n = mp.mpf(n)
    return mp.mpf(1) / 2 + mp.mpf(1) / n


def f12_q3(n):
    n = mp.mpf(n)
    return (mp.mpf(4) + n - 2 + mp.sqrt(n * n + 4 * n - 4)) / (4 * n)


def f13_q2(n):
    n = mp.mpf(n)
    return (n + 6 + mp.sqrt(n * n + 12 * n - 12)) / (6 * n)


def mp_q2(n):
    n = mp.mpf(n)
    return mp.mpf(3) / n - mp.mpf(2) / (n * n)


def mp_q3(n):
    n = mp.mpf(n)
    return mp.mpf(2) / n - mp.mpf(1) / (n * n)


def e_hm_exact(n):
    n = mp.mpf(n)
    return mp.mpf(1) / 4 - mp.mpf(1) / (4 * (n - 1))


def e_hm_univ(n):
    n = mp.mpf(n)
    return mp.mpf(1) / 4 - mp.mpf(1) / (4 * (n + 1))


def pareto_point(n_int, lam_val):
    """Given n >= 3 and lam in (0, 1), solve P_n(t, lam) = 0 for largest root t in [(n+2)/2, n],
    and compute exact (F, G) on the Pareto frontier."""
    n = mp.mpf(n_int)
    lam = mp.mpf(lam_val)
    s = lam * (1 - lam)

    def P(t):
        return t * (t - 2) * (t - n) + s * ((n * n - 2 * n + 4) * t - n * (n + 2))

    def dP_dt(t):
        return 3 * t * t - 2 * (n + 2) * t + 2 * n + s * (n * n - 2 * n + 4)

    def dP_dlam(t):
        return (1 - 2 * lam) * ((n * n - 2 * n + 4) * t - n * (n + 2))

    # Largest root lies in [(n+2)/2, n]
    lo = (n + 2) / 2
    hi = n
    if abs(lam - mp.mpf("0.5")) < mp.mpf("1e-40"):
        t = lo
    elif lam == 0 or lam == 1:
        t = hi
    else:
        # Bisect + Newton polish to 50 digits
        a, b = lo, hi
        fa = P(a)
        for _ in range(180):
            mid = (a + b) / 2
            fm = P(mid)
            if (fa <= 0 and fm <= 0) or (fa >= 0 and fm >= 0):
                a, fa = mid, fm
            else:
                b = mid
        t = (a + b) / 2
        for _ in range(8):
            t = t - P(t) / dP_dt(t)
    assert abs(P(t)) < mp.mpf("1e-45")
    dt_dlam = -dP_dlam(t) / dP_dt(t)
    F = (t + (1 - lam) * dt_dlam) / n
    G = (t - lam * dt_dlam) / n
    assert abs(lam * F + (1 - lam) * G - t / n) < mp.mpf("1e-45")
    return t, F, G


def main():
    out = {"table_even_n": {}, "table_all_n": {}, "pareto_samples": {}, "protocol_limits": {}}

    # Table 1: even n in {4, 6, 8, 10, 12, 14, 16, 20, 50, 100}
    for n in [4, 6, 8, 10, 12, 14, 16, 20, 50, 100]:
        f2 = f12_q2(n)
        f3 = f12_q3(n)
        gap = f2 - f3
        gap_rat = mp.mpf(2) / (n * (n + 2 + mp.sqrt(n * n + 4 * n - 4)))
        assert abs(gap - gap_rat) < mp.mpf("1e-46")
        f13 = f13_q2(n)
        e_ex = e_hm_exact(n)
        e_997 = (mp.mpf(997) / 999) * e_ex
        e_un = e_hm_univ(n)
        # Check M=3 exact single-game adversary bound: (n/(2(n-1)))*(1 - f13)
        e_m3 = (mp.mpf(n) / (2 * (n - 1))) * (1 - f13)
        out["table_even_n"][str(n)] = {
            "F12_q2": mp.nstr(f2, 15),
            "F12_q3": mp.nstr(f3, 15),
            "delta_F": mp.nstr(gap, 15),
            "F13_q2": mp.nstr(f13, 15),
            "F_MP_q2": mp.nstr(mp_q2(n), 15),
            "F_MP_q3": mp.nstr(mp_q3(n), 15),
            "e_hm_exact_pct": mp.nstr(100 * e_ex, 12),
            "e_hm_997_pct": mp.nstr(100 * e_997, 12),
            "e_hm_univ_pct": mp.nstr(100 * e_un, 12),
            "e_m3_exact_pct": mp.nstr(100 * e_m3, 12),
        }

    # Check Amiri-Arrazola n=14 benchmark numbers specifically!
    assert abs(100 * (mp.mpf(997) / 999) * e_hm_exact(14) - mp.mpf("23.03072303072303")) < mp.mpf("1e-10")
    assert abs(100 * e_hm_exact(14) - mp.mpf("23.07692307692308")) < mp.mpf("1e-10")
    assert abs(100 * e_hm_univ(14) - mp.mpf("23.33333333333333")) < mp.mpf("1e-10")

    # Table 2: all n in {2, 3, 4, 5, 6, 7, 8, 10, 14} including odd n
    for n in [2, 3, 4, 5, 6, 7, 8, 10, 14]:
        # Verify W0_max > W2_max for n >= 3 via exact 4x4 Sylvester determinant
        w0 = (n + 6 + mp.sqrt(n * n + 12 * n - 12)) / 2
        d4 = 2 * (n - 2) * (n * w0 - 12)
        if n == 2:
            assert abs(d4) < mp.mpf("1e-45")
        else:
            assert d4 > 0
        out["table_all_n"][str(n)] = {
            "F12_q2": mp.nstr(f12_q2(n), 15),
            "F12_q3": mp.nstr(f12_q3(n), 15),
            "delta_F": mp.nstr(f12_q2(n) - f12_q3(n), 15),
            "F13_q2": mp.nstr(f13_q2(n), 15),
            "F_MP_q2": mp.nstr(mp_q2(n), 15),
            "F_MP_q3": mp.nstr(mp_q3(n), 15),
            "W0_max": mp.nstr(w0, 15),
            "D4_at_W0": mp.nstr(d4, 15),
        }

    # Asymmetric Pareto frontier samples for n = 4, 6, 14
    for n in [4, 6, 14]:
        pts = {}
        for lam_str in ["0.5", "0.6", "0.7", "0.8", "0.9", "1.0"]:
            t, F, G = pareto_point(n, lam_str)
            p1 = (mp.mpf(n) / (2 * (n - 1))) * (1 - F)
            p2 = (mp.mpf(n) / (2 * (n - 1))) * (1 - G)
            pts[lam_str] = {
                "t": mp.nstr(t, 15),
                "F": mp.nstr(F, 15),
                "G": mp.nstr(G, 15),
                "p1": mp.nstr(p1, 15),
                "p2": mp.nstr(p2, 15),
            }
        out["pareto_samples"][str(n)] = pts

    out["protocol_limits"] = {
        "asymptotic_single_game_pct": "25.0000000000",
        "asymptotic_fixed_997_999_pct": mp.nstr(mp.mpf(997) / 999 * 25, 12),
        "asymptotic_M3_single_game_pct": mp.nstr(mp.mpf(100) / 3, 12),
    }

    out_path = Path(__file__).resolve().parent / "hp_values.json"
    out_path.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"n=14: e_single={out['table_even_n']['14']['e_hm_exact_pct']}%, e_997={out['table_even_n']['14']['e_hm_997_pct']}%, e_univ={out['table_even_n']['14']['e_hm_univ_pct']}%")
    print(f"Asymptotic fixed 997/999 limit: {out['protocol_limits']['asymptotic_fixed_997_999_pct']}%")
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
