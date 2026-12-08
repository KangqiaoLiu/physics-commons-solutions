#!/usr/bin/env python3
"""Standard-library-only independent verification of PC-3403 analytical bounds and thresholds."""
import json
import math
import random
from pathlib import Path

def D_func(t, gamma, a):
    if abs(gamma - a) < 1e-14:
        return t * math.exp(-gamma * t)
    return (math.exp(-a * t) - math.exp(-gamma * t)) / (gamma - a)

def q_J(t, gamma, kappa, g):
    a = gamma / 2.0 + 2.0 * kappa
    B = (g * g / (a * gamma)) * (-math.expm1(-gamma * t)) - g * (1.0 + g / a) * D_func(t, gamma, a)
    return math.exp(-gamma * t) + 2.0 * max(B, 0.0), B

def constants(gamma, kappa, g):
    a = gamma / 2.0 + 2.0 * kappa
    lam = min(gamma + 2.0 * g, 2.0 * gamma - 16.0 * kappa)
    K = max((a - 2.0 * g) ** 2 / (4.0 * gamma) + g, (a + 2.0 * g) ** 2 / (4.0 * gamma) - g)
    return a, lam, K

def q_q(t, gamma, kappa, g):
    a, lam, K = constants(gamma, kappa, g)
    return math.exp(-lam * t) + (2.0 * g * K / (lam * lam)) * (lam * t + math.expm1(-lam * t))

def bisect(f, lo, hi, tol=1e-12):
    flo, fhi = f(lo), f(hi)
    assert flo * fhi <= 0, (lo, hi, flo, fhi)
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if f(mid) * flo <= 0:
            hi = mid
        else:
            lo = mid
            flo = f(lo)
        if hi - lo < tol:
            break
    return 0.5 * (lo + hi)

def rk4_infidelity_ratio(t, gamma, kappa, g, u, e0, steps=400):
    a = gamma / 2.0 + 2.0 * kappa
    x, e = u, e0
    h = t / steps
    for _ in range(steps):
        def f(xv, ev):
            return (-a * xv - g * u * (1.0 - ev), -gamma * ev - g * u * xv)
        k1x, k1e = f(x, e)
        k2x, k2e = f(x + 0.5 * h * k1x, e + 0.5 * h * k1e)
        k3x, k3e = f(x + 0.5 * h * k2x, e + 0.5 * h * k2e)
        k4x, k4e = f(x + h * k3x, e + h * k3e)
        x += (h / 6.0) * (k1x + 2 * k2x + 2 * k3x + k4x)
        e += (h / 6.0) * (k1e + 2 * k2e + 2 * k3e + k4e)
    return e / e0

def main():
    gamma, kappa = 1.0, 0.025
    table_checks = []
    for g in [0.2, 0.8, 1.5]:
        a, lam, K = constants(gamma, kappa, g)
        suff = lam / (2.0 * g * K)
        root = bisect(lambda t: q_q(t, gamma, kappa, g) - 1.0, 1e-7, 2.0 * suff + 2.0 / lam)
        obs = math.log((g + a) / (g - a)) / a if g > a else None
        table_checks.append({
            "g": g, "lambda": lam, "K": K,
            "sufficient_period_eq12": suff,
            "positive_root_q_q_eq_1": root,
            "obstruction_eq17": obs
        })

    rng = random.Random(20261208)
    max_viol = 0.0
    max_sharp_err = 0.0
    n_cases = 300
    for _ in range(n_cases):
        gm = math.exp(rng.uniform(-1, 1))
        kp = rng.uniform(0, 2) * gm
        gg = rng.uniform(0, 3) * gm
        dt = math.exp(rng.uniform(-3, 2)) / gm
        e0 = rng.uniform(1e-5, 2.0)
        u = rng.uniform(0, 1) * math.sqrt(e0 * (2.0 - e0))
        qval, Bval = q_J(dt, gm, kp, gg)
        rat = rk4_infidelity_ratio(dt, gm, kp, gg, u, e0)
        max_viol = max(max_viol, rat - qval)
        assert rat <= qval + 1e-7
        e_small = 1e-8
        u_small = math.sqrt(e_small * (2.0 - e_small)) if Bval > 0 else 0.0
        rat_s = rk4_infidelity_ratio(dt, gm, kp, gg, u_small, e_small)
        max_sharp_err = max(max_sharp_err, abs(rat_s - qval))

    a0 = gamma / 2.0 + 2.0 * kappa
    gc = math.sqrt(a0 * gamma / 2.0)
    dc_08 = bisect(lambda t: q_J(t, gamma, kappa, 0.8)[0] - 1.0, 1e-5, 50.0)
    dc_15 = bisect(lambda t: q_J(t, gamma, kappa, 1.5)[0] - 1.0, 1e-5, 50.0)

    out = {
        "verifier": "stdlib-only independent audit (no numpy/scipy)",
        "section5_table_checks": table_checks,
        "mean_infidelity_random_cases": n_cases,
        "max_bound_violation": max_viol,
        "max_sharpness_error": max_sharp_err,
        "critical_gain_g_c": gc,
        "critical_period_g_0.8": dc_08,
        "critical_period_g_1.5": dc_15,
        "all_assertions_passed": True
    }
    txt = json.dumps(out, indent=2) + "\n"
    Path(__file__).with_name("independent_stdlib_verification_output.txt").write_text(txt)
    print(txt, end="")

if __name__ == "__main__":
    main()
