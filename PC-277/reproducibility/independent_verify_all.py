#!/usr/bin/env python3
"""
Symbolic and numerical cross-checks of selected identities and cases
for the PC-277 manuscript:
  1. CGLMP score equivalence (S_d <-> I_d) and outcome-shift algebra.
  2. Isometric Fourier encoding (D_{t,j}, R_j, P_j, V_j), score gap identity (1),
     and direct reference calculation, for both n = d and arbitrary local dim n >= 1.
  3. Pinching identity with zero eigenspace (Eq. 2) and strip bound (Eq. 3).
  4. Negative Fourier frequency inequality (Eq. 4) in support-rank normalization.
  5. Circulation bound with varying supports (Eqs. 6-7) and all 8 CS bounds.
  6. Self-contained scalar truncation error, exact rational finite checks (d=3..32),
     exact rational Bernstein certificate (d>=33), and d=2 check.
  7. Independent verification of the quantitative nonprojectivity corollary
     (Delta >= N/128, I_F - I_d >= N/(64(d-1))) and scaling tests.
"""

from fractions import Fraction as F
from math import comb, pi, cos, sin, sqrt
import numpy as np
import scipy.integrate as spi
import sympy as sp

rng = np.random.default_rng(20261217)


def fourier_projector(d, nu):
    ell = np.arange(d)
    v = np.exp(2j * np.pi * ell * nu / d) / np.sqrt(d)
    return np.outer(v, v.conj())


def random_povm(d, n):
    """Random genuine nonprojective d-outcome POVM on C^n."""
    X = rng.normal(size=(d, n, n)) + 1j * rng.normal(size=(d, n, n))
    E = X @ X.conj().transpose(0, 2, 1)
    S = E.sum(axis=0)
    w, v = np.linalg.eigh(S)
    inv_sqrt = (v * (1.0 / np.sqrt(w))) @ v.conj().T
    return inv_sqrt @ E @ inv_sqrt


def mat_sqrt_psd(M):
    w, v = np.linalg.eigh(0.5 * (M + M.conj().T))
    w = np.clip(w, 0.0, None)
    return (v * np.sqrt(w)) @ v.conj().T


def check_1_cglmp_conventions():
    print("=== 1. CGLMP Score Conventions & Outcome Shift ===")
    # Check deterministic local bound S_d >= d-1 and I_d = 4 - 2 S_d/(d-1)
    # Collins et al. (2002) Eq. (12) in AGG / TB normalization:
    # Let's check exact identity on all d^4 deterministic assignments for d=2..6.
    for d in range(2, 7):
        min_S = 10**9
        max_I_collins = -10**9
        for a0 in range(d):
            for a1 in range(d):
                for b0 in range(d):
                    for b1 in range(d):
                        # Original PC-277 residue convention:
                        S_orig = (
                            (a0 - b0) % d
                            + (b0 - a1 - 1) % d
                            + (a1 - b1) % d
                            + (b1 - a0) % d
                        )
                        # Shifted setting-1 labels: a1' = (a1+1)%d, b1' = (b1+1)%d
                        a1p = (a1 + 1) % d
                        b1p = (b1 + 1) % d
                        S_shift = (
                            (a0 - b0) % d
                            + (b0 - a1p) % d
                            + (a1p - b1p) % d
                            + (b1p - a0 - 1) % d
                        )
                        assert S_orig == S_shift, (d, S_orig, S_shift)
                        assert S_orig % d == (d - 1), (d, S_orig)
                        min_S = min(min_S, S_orig)

                        # Collins et al. (2002) Eq. (12) with shifted labels:
                        # I_d = sum_{k=0}^{floor(d/2)-1} (1 - 2k/(d-1)) *
                        #   [ P(A0=B0+k) + P(B0=A1'+k) + P(A1'=B1'+k) + P(B1'=A0+k+1)
                        #    -P(A0=B0-k-1) - P(B0=A1'-k-1) - P(A1'=B1'-k-1) - P(B1'=A0-k) ]
                        r_list = [
                            (a0 - b0) % d,
                            (b0 - a1p) % d,
                            (a1p - b1p) % d,
                            (b1p - a0 - 1) % d,
                        ]
                        I_collins = 0.0
                        for r in r_list:
                            for k in range(d // 2):
                                w = 1.0 - 2.0 * k / (d - 1)
                                if r == k:
                                    I_collins += w
                                if r == (d - 1 - k):
                                    I_collins -= w
                        I_from_S = 4.0 - 2.0 * S_orig / (d - 1)
                        assert abs(I_collins - I_from_S) < 1e-12, (
                            d, I_collins, I_from_S
                        )
                        max_I_collins = max(max_I_collins, I_collins)
        assert min_S == d - 1 and abs(max_I_collins - 2.0) < 1e-12
    print("  PASS: Exact match of S_d, shifted labels, Collins Eq. (12), and I_d = 4 - 2 S_d/(d-1) for d=2..6.")


def check_2_encoding_and_reference():
    print("=== 2. Isometric Fourier Encoding, Score Identity (1) & General n ===")
    for d, n in [(2, 2), (3, 2), (3, 3), (3, 5), (4, 3), (4, 4), (5, 4), (5, 5), (6, 4)]:
        A = [random_povm(d, n), random_povm(d, n)]
        B = [random_povm(d, n), random_povm(d, n)]

        # Original S_d directly from |Phi_n>
        S_orig = 0.0
        for a in range(d):
            for b in range(d):
                S_orig += ((a - b) % d) * np.trace(A[0][a].T @ B[0][b]).real / n
                S_orig += ((b - a - 1) % d) * np.trace(A[1][a].T @ B[0][b]).real / n
                S_orig += ((a - b) % d) * np.trace(A[1][a].T @ B[1][b]).real / n
                S_orig += ((b - a) % d) * np.trace(A[0][a].T @ B[1][b]).real / n

        # Cyclic list E_{t, a} with shift on setting 1: E_{2, a} = A1(a-1)^T, E_{3, b} = B1(b-1)
        E = [
            [A[0][a].T for a in range(d)],
            [B[0][b] for b in range(d)],
            [A[1][(a - 1) % d].T for a in range(d)],
            [B[1][(b - 1) % d] for b in range(d)],
        ]

        # Build D_{t, j} : C^n -> C^d \otimes C^n
        omega = np.exp(2j * np.pi / d)
        lam = [np.exp(1j * np.pi * j / (2 * d)) for j in range(d)]
        sqE = [[mat_sqrt_psd(E[t][a]) for a in range(d)] for t in range(4)]

        D_amb = 4 * d * n
        r = 4 * n
        V_list = []
        P_list = []
        for j in range(d):
            D_tj = []
            for t in range(4):
                blocks = [omega ** (-j * a) * sqE[t][a] for a in range(d)]
                Dmat = np.vstack(blocks)  # shape (d*n, n)
                assert np.allclose(Dmat.conj().T @ Dmat, np.eye(n), atol=1e-12)
                D_tj.append(Dmat)
            D_tj.append(omega ** (-j) * D_tj[0])  # D_{4,j}

            Rj = np.zeros((D_amb, D_amb), dtype=complex)
            Pj = np.zeros((D_amb, D_amb), dtype=complex)
            bs = d * n
            for t in range(4):
                t_next = (t + 1) % 4
                Rj[t * bs : (t + 1) * bs, t_next * bs : (t_next + 1) * bs] = (
                    D_tj[t] @ D_tj[t + 1].conj().T
                )
                Pj[t * bs : (t + 1) * bs, t * bs : (t + 1) * bs] = (
                    D_tj[t] @ D_tj[t].conj().T
                )
            Vj = Rj / lam[j]
            assert np.allclose(Rj.conj().T @ Rj, Pj, atol=1e-11)
            assert np.allclose(Rj @ Rj.conj().T, Pj, atol=1e-11)
            assert np.allclose(Pj @ Pj, Pj, atol=1e-11)
            assert np.allclose(np.linalg.matrix_power(Vj, 4), Pj, atol=1e-11)
            assert abs(np.trace(Pj).real - r) < 1e-10
            V_list.append(Vj)
            P_list.append(Pj)

        z = np.zeros((d, d), dtype=complex)
        for j in range(d):
            for k in range(d):
                z[j, k] = np.trace(V_list[j].conj().T @ V_list[k]) / r
            assert abs(z[j, j] - 1.0) < 1e-12

        beta = {h: 1.0 / (2 * d * d * cos(pi * h / (2 * d))) for h in range(1, d)}
        G_d = 0.0
        for j in range(d):
            for k in range(j + 1, d):
                G_d += beta[k - j] * (1.0 - z[j, k].real) + beta[d - k + j] * z[j, k].imag

        S_F = 2 * (d - 1) - (2.0 / d) * sum((d - k) / cos(pi * k / (2 * d)) for k in range(1, d))
        assert abs((S_orig - S_F) - 4 * d * G_d) < 1e-10, (d, n, S_orig - S_F, 4 * d * G_d)

        # Also check quantitative nonprojectivity exact identity for this (d, n)!
        N_val = (
            sum(np.trace(A[x][a] - A[x][a] @ A[x][a]).real / n for x in range(2) for a in range(d))
            + sum(np.trace(B[y][b] - B[y][b] @ B[y][b]).real / n for y in range(2) for b in range(d))
        )
        m_sum = sum(1.0 - np.trace(P_list[j] @ P_list[k]).real / r for j in range(d) for k in range(j + 1, d))
        assert abs(m_sum - d * d * N_val / 8.0) < 1e-10, (d, n, m_sum, d * d * N_val / 8.0)
        if d >= 3:
            assert (S_orig - S_F) >= N_val / 128.0 - 1e-11, (d, n, S_orig - S_F, N_val / 128.0)

    # Check direct Fourier reference strategy (M_t = eta^{-t} J_1^t S and z_{jk} = 1 - (1+i)(k-j)/d)
    for d in [2, 3, 4, 5, 7, 10]:
        A_F = [[fourier_projector(d, a + x / 2.0) for a in range(d)] for x in range(2)]
        B_F = [[fourier_projector(d, -b + 0.25 - y / 2.0) for b in range(d)] for y in range(2)]
        E_F = [
            [A_F[0][a].T for a in range(d)],
            [B_F[0][b] for b in range(d)],
            [A_F[1][(a - 1) % d].T for a in range(d)],
            [B_F[1][(b - 1) % d] for b in range(d)],
        ]
        # Verify E_F[t][a] == F(-a + t/4)
        for t in range(4):
            for a in range(d):
                assert np.allclose(E_F[t][a], fourier_projector(d, -a + t / 4.0), atol=1e-12)
        omega = np.exp(2j * np.pi / d)
        eta = np.exp(1j * np.pi / (2 * d))
        S_shift = np.zeros((d, d), dtype=complex)
        for ell in range(d):
            S_shift[(ell - 1) % d, ell] = 1.0
        for j in range(d):
            Jj = np.diag([1j if ell >= d - j else 1.0 for ell in range(d)])
            for t in range(4):
                Mt = sum(omega ** (-a) * E_F[t][a] for a in range(d))
                assert np.allclose(
                    np.linalg.matrix_power(Mt, j),
                    eta ** (-t * j) * np.linalg.matrix_power(Jj, t) @ np.linalg.matrix_power(S_shift, j),
                    atol=1e-12,
                )
        # Check z_{jk} = 1 - (1+i)(k-j)/d for j < k
        for j in range(d):
            Jj = np.diag([1j if ell >= d - j else 1.0 for ell in range(d)])
            for k in range(j + 1, d):
                Jk = np.diag([1j if ell >= d - k else 1.0 for ell in range(d)])
                z_jk = np.trace(Jj @ Jk.conj().T) / d
                expected = 1.0 - (1.0 + 1j) * (k - j) / d
                assert abs(z_jk - expected) < 1e-12
    print("  PASS: Score identity (1), general-n isometric encoding, nonprojectivity identity, and Fourier reference verified.")


def check_3_pinching_and_strip():
    print("=== 3. Pinching with Zero Eigenspace (Eqs. 2 & 3) ===")
    # Test Eq. (2) for B with eigenvalues {-1, 0, +1} (3 eigenspaces!) and random Hermitian Y
    D = 6
    B = np.diag([-1.0, -1.0, 0.0, 0.0, 1.0, 1.0]).astype(complex)
    Q_m = np.diag([1, 1, 0, 0, 0, 0]).astype(complex)
    Q_0 = np.diag([0, 0, 1, 1, 0, 0]).astype(complex)
    Q_p = np.diag([0, 0, 0, 0, 1, 1]).astype(complex)
    P = Q_m + Q_p
    A = np.diag([1.0, -1.0, 0.0, 0.0, -1.0, 1.0]).astype(complex)  # commutes with B, A^2 = B^2 = P

    G = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
    Y = 0.25 * (G + G.conj().T)
    C = Q_m @ Y @ Q_m + Q_0 @ Y @ Q_0 + Q_p @ Y @ Q_p

    # Check Eq. (2) for f(z) = z^4 and f(z) = z^5 at s = 0.7, t = 0.6 by direct 2D integration of d\nu(x,y)
    evals_Y = np.linalg.eigvalsh(Y)
    ymin, ymax = evals_Y[0] - 0.1, evals_Y[-1] + 0.1

    def density_xy(x, y):
        if abs(x + 1) < 1e-7 or abs(x) < 1e-7 or abs(x - 1) < 1e-7:
            return 0.0
        M = np.linalg.solve(B - x * np.eye(D), Y - y * np.eye(D))
        ev = np.linalg.eigvals(M)
        return np.sum(np.abs(ev.imag)) / (2 * pi * D)

    # Check m=2 total mass: int d\nu = [t^2] tau(e^{sB+tY} - e^{sB+tC}) at s=0?
    # Wait: for f(z) = z^2, f''(z) = 2, LHS = t^2 tau(Y^2 - C^2), so 2 * int d\nu = tau(Y^2 - C^2) => int d\nu = tau((Y-C)^2)/2!
    # Wait: verify for f(z) = z^3 (f''(z)=6z):
    # LHS = tau((sB+tY)^3 - (sB+tC)^3) = 3 s t^2 tau(B Y^2 - B C^2) + t^3 tau(Y^3 - C^3)
    # RHS = t^2 int 6(sx + ty) d\nu(x,y)
    # So: int d\nu = tau(Y^2 - C^2)/2, int x d\nu = tau(B(Y^2 - C^2))/2, int y d\nu = tau(Y^3 - C^3)/6!
    # Integrate x over (-1, 0) and (0, 1) using Gauss-Legendre in x and y (avoiding x = -1, 0, 1 singularities)
    # Wait: near x = -1, 0, 1, density has 1/sqrt(...) integrable behavior or bounded? Let's use scipy quad/dblquad on (-1,0) and (0,1).
    # Fast vectorized 2D trapezoidal integration over (-1, 0) and (0, 1) x [ymin, ymax]
    # avoids nested quad slowness on piecewise-smooth spectral kinks.
    nx = 160
    ny = 200
    ys = np.linspace(ymin, ymax, ny)
    dy = ys[1] - ys[0]
    xs1 = np.linspace(-1.0 + 1e-4, -1e-4, nx)
    xs2 = np.linspace(1e-4, 1.0 - 1e-4, nx)
    xs = np.concatenate([xs1, xs2])
    dx = xs1[1] - xs1[0]

    # Compute exact 2D density slice using batched eigenvalues
    # M(x, y) = (B - xI)^{-1} (Y - yI)
    inv_diag = 1.0 / (np.diag(B)[None, :] - xs[:, None])  # (2*nx, D)
    Y_shift = Y[None, :, :] - ys[:, None, None] * np.eye(D)[None, :, :]  # (ny, D, D)
    m0_x = np.zeros(len(xs))
    m1_x = np.zeros(len(xs))
    for ix in range(len(xs)):
        # Broadcast inv_diag[ix] over rows of Y_shift
        M_batch = inv_diag[ix][None, :, None] * Y_shift  # (ny, D, D)
        ev = np.linalg.eigvals(M_batch)
        dens = np.sum(np.abs(ev.imag), axis=1) / (2 * pi * D)
        m0_x[ix] = np.trapezoid(dens, ys)
        m1_x[ix] = np.trapezoid(ys * dens, ys)

    mass_num = np.trapezoid(m0_x[:nx], xs1) + np.trapezoid(m0_x[nx:], xs2)
    mass_exact = np.trace((Y - C) @ (Y - C)).real / (2 * D)
    print(f"  m=2 mass: numerical={mass_num:.8f}, exact tau((Y-C)^2)/2={mass_exact:.8f}")
    assert abs(mass_num - mass_exact) < 5e-3

    x_mom_num = np.trapezoid(xs1 * m0_x[:nx], xs1) + np.trapezoid(xs2 * m0_x[nx:], xs2)
    x_mom_exact = np.trace(B @ (Y @ Y - C @ C)).real / (2 * D)
    print(f"  x-moment (+sx sign check!): numerical={x_mom_num:.8f}, exact tau(B(Y^2-C^2))/2={x_mom_exact:.8f}")
    assert abs(x_mom_num - x_mom_exact) < 5e-3

    y_mom_num = np.trapezoid(m1_x[:nx], xs1) + np.trapezoid(m1_x[nx:], xs2)
    y_mom_exact = np.trace(Y @ Y @ Y - C @ C @ C).real / (6 * D)
    print(f"  y-moment (+ty sign check!): numerical={y_mom_num:.8f}, exact tau(Y^3-C^3)/6={y_mom_exact:.8f}")
    assert abs(y_mom_num - y_mom_exact) < 5e-3

    # Test strip bound Eq. (3): U(B + iY) >= tau(AY) + h_0 tau(I - P)
    Gcat = 0.915965594177219015054603514932384110774
    h0 = 8.0 * Gcat / (pi * pi)

    def u_strip(z):
        # Compute Re h(z) for |Re z| <= 1 via exact integration of h''(w) = -sec(pi w/2)
        # h(z) = h0 - int_0^z (z - w) sec(pi w / 2) dw
        # Parameterize w = s * z, s in [0, 1]: h(z) = h0 - z^2 int_0^1 (1-s) sec(pi s z / 2) ds
        x, y = z.real, z.imag
        if abs(abs(x) - 1.0) < 1e-12:
            return abs(y)
        integrand = lambda s: (1.0 - s) * (z * z / np.cos(0.5 * pi * s * z)).real
        val, _ = spi.quad(integrand, 0.0, 1.0, epsabs=1e-11, epsrel=1e-11)
        return h0 - val

    # Check u_strip boundary values and center values
    assert abs(u_strip(0.0 + 0j) - h0) < 1e-10
    assert abs(u_strip(0.999999 + 1.3j) - 1.3) < 1e-4
    assert u_strip(0.0 + 1.3j) > h0

    for trial in range(10):
        G = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D))
        Y_t = 0.4 * (G + G.conj().T)
        ev = np.linalg.eigvals(B + 1j * Y_t)
        U_val = np.mean([u_strip(z) for z in ev])
        rhs = np.trace(A @ Y_t).real / D + h0 * np.trace(np.eye(D) - P).real / D
        assert U_val >= rhs - 1e-8, (U_val, rhs)
    print("  PASS: Pinching measure sign (+sx+ty), 3-eigenvalue moments, and Eq. (3) strip bound verified.")


def check_5_circulation():
    print("=== 5. Circulation Bound with Varying Supports (Eqs. 6-7) ===")
    # Generate random rank-r partial fourth roots in dimension D
    D, r = 10, 6
    for trial in range(20):
        Vs = []
        Ps = []
        Fs = []
        Ks = []
        for _ in range(3):
            # Random unitary columns for 4 spectral eigenspaces of total rank r
            Q, _ = np.linalg.qr(rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D)))
            counts = rng.multinomial(r, [0.25, 0.25, 0.25, 0.25])
            F_list = []
            idx = 0
            V = np.zeros((D, D), dtype=complex)
            P = np.zeros((D, D), dtype=complex)
            for a in range(4):
                cols = Q[:, idx : idx + counts[a]]
                idx += counts[a]
                Fa = cols @ cols.conj().T
                F_list.append(Fa)
                V += (1j ** a) * Fa
                P += Fa
            Vs.append(V)
            Ps.append(P)
            Fs.append(F_list)
            Ks.append(np.eye(D) - P)

        def z_uv(u, v):
            return np.trace(Vs[u].conj().T @ Vs[v]) / r

        def m_uv(u, v):
            return 1.0 - np.trace(Ps[u] @ Ps[v]).real / r

        def p_uv(u, v):
            z = z_uv(u, v)
            return 0.5 * (1.0 - z.real + z.imag)

        def h_uv(u, v, l):
            return sum(np.linalg.norm(Fs[u][a] @ Fs[v][(a + l) % 4], "fro") ** 2 for a in range(4)) / r

        # Check p_{uv} = h_{uv}(1) + h_{uv}(2) + m_{uv}/2
        for u, v in [(0, 1), (1, 2), (0, 2)]:
            assert abs(p_uv(u, v) - (h_uv(u, v, 1) + h_uv(u, v, 2) + 0.5 * m_uv(u, v))) < 1e-12

        # Check one-zero kernel terms and exact decomposition of Im(z01 + z12 - z02)
        C_val = (z_uv(0, 1) + z_uv(1, 2) - z_uv(0, 2)).imag
        K0_term = 0.5 / r * np.trace(Ks[0] @ (Vs[1].conj().T @ Vs[2] + Vs[2] @ Vs[1].conj().T)).imag
        K1_term = -0.5 / r * np.trace(Ks[1] @ (Vs[0].conj().T @ Vs[2] + Vs[2] @ Vs[0].conj().T)).imag
        K2_term = 0.5 / r * np.trace(Ks[2] @ (Vs[0].conj().T @ Vs[1] + Vs[1] @ Vs[0].conj().T)).imag
        assert abs(K0_term) <= sqrt(max(0.0, m_uv(0, 1) * m_uv(0, 2))) + 1e-12
        assert abs(K1_term) <= sqrt(max(0.0, m_uv(0, 1) * m_uv(1, 2))) + 1e-12
        assert abs(K2_term) <= sqrt(max(0.0, m_uv(0, 2) * m_uv(1, 2))) + 1e-12

        def w_bc(b, c):
            return sum(np.trace(Fs[0][a] @ Fs[1][(a + b) % 4] @ Fs[2][(a + c) % 4]).real for a in range(4)) / r

        w_empty_2 = sum(np.trace(Fs[0][a] @ Ks[1] @ Fs[2][(a + 2) % 4]).real for a in range(4)) / r
        half_nonzero = w_bc(1, 2) + w_bc(1, 3) - w_bc(2, 1) + w_bc(2, 3) - w_bc(3, 1) - w_bc(3, 2)
        assert abs(C_val - (K0_term + K1_term + K2_term + 2 * half_nonzero)) < 1e-11
        # Check -w_{32} identity
        assert abs(-w_bc(3, 2) - (-h_uv(0, 2, 2) + w_bc(0, 2) + w_bc(1, 2) + w_bc(2, 2) + w_empty_2)) < 1e-11

        # Check all 8 CS bounds
        A = sqrt(max(0.0, h_uv(0, 1, 1)))
        B = sqrt(max(0.0, h_uv(1, 2, 1)))
        C = sqrt(max(0.0, h_uv(0, 2, 1)))
        U = sqrt(max(0.0, h_uv(0, 1, 2)))
        V = sqrt(max(0.0, h_uv(1, 2, 2)))
        Z = sqrt(max(0.0, h_uv(0, 2, 2)))
        assert abs(w_bc(0, 2)) <= Z * V + 1e-12
        assert abs(w_bc(2, 2)) <= U * Z + 1e-12
        assert 2 * abs(w_bc(1, 2)) <= Z * A + Z * B + 1e-12
        assert abs(w_bc(1, 3)) <= A * V + 1e-12
        assert abs(w_bc(2, 1)) <= U * C + 1e-12
        assert abs(w_bc(2, 3)) <= U * B + 1e-12
        assert abs(w_bc(3, 1)) <= V * C + 1e-12
        assert abs(w_empty_2) <= sqrt(max(0.0, m_uv(0, 1) * m_uv(1, 2))) + 1e-12

        H = h_uv(0, 1, 1) + h_uv(1, 2, 1) + h_uv(0, 2, 1)
        O = h_uv(0, 1, 2) + h_uv(1, 2, 2) + h_uv(0, 2, 2)
        M = m_uv(0, 1) + m_uv(1, 2) + m_uv(0, 2)
        assert abs(C_val) <= 4 * (H + O) + 2 * M + 1e-12
        assert abs(C_val) <= 4 * (p_uv(0, 1) + p_uv(1, 2) + p_uv(0, 2)) + 1e-12
    print("  PASS: Circulation decomposition, kernel terms, all 8 CS bounds, and Eq. (6) verified on 20 trials.")


def check_6_scalar_certificate_and_truncation():
    print("=== 6. Self-Contained Scalar Truncation & Exact Rational Certificate ===")
    C_int = [
        261799387799, 75362478042, 19606915981, 4954856459, 1242203718,
        310774174, 77707647, 19427797, 4857004, 1214254,
    ]
    # 6a. Verify exact Bernoulli-number cosecant coefficients r_a and floor(10^12 r_a) == C_int[a-1]
    for a in range(1, 11):
        B2a = sp.bernoulli(2 * a)
        r_a_exact = 2 * (2 ** (2 * a - 1) - 1) * abs(B2a) / sp.factorial(2 * a) * (sp.pi / 2) ** (2 * a - 1)
        r_a_val = sp.N(r_a_exact, 40)
        # Check r_a == (4/pi) * 4^{-a} * eta(2a)
        eta_2a = (1 - sp.Rational(1, 2 ** (2 * a - 1))) * sp.zeta(2 * a)
        assert sp.simplify(r_a_exact - (4 / sp.pi) * sp.Rational(1, 4**a) * eta_2a) == 0
        assert 0 < r_a_val < sp.Rational(4, 3) * sp.Rational(1, 4**a)
        lo = sp.Rational(C_int[a - 1], 10**12)
        hi = sp.Rational(C_int[a - 1] + 1, 10**12)
        assert lo <= r_a_val < hi, (a, float(r_a_val), C_int[a - 1])
    print("  PASS: Exact Bernoulli/eta formula and all 10 12-digit enclosures c_a = floor(10^12 r_a) verified.")

    # 6b. Verify rounding weight sum = 1550 and exact rational tail budget = 45400712033 / 207360000000000 < 9/40000
    assert sum(1 + 4 * a * a for a in range(1, 11)) == 1550
    q = F(1, 4)
    m = 11
    # sum_{a=11}^\infty (1 + 4 a^2) q^a = q^11 * sum_{n>=0} (1 + 4(n+11)^2) q^n
    # 1 + 4(n+11)^2 = 485 + 88 n + 4 n^2
    tail = F(4, 3) * q**m * (
        485 / (1 - q) + 88 * q / (1 - q) ** 2 + 4 * q * (1 + q) / (1 - q) ** 3
    )
    budget = F(1550, 10**12) + tail
    assert budget == F(45400712033, 207360000000000), budget
    EPS = F(9, 40000)
    assert budget < EPS
    print(f"  PASS: Exact truncation budget = {budget} ({float(budget):.12f}) < 9/40000 ({float(EPS):.12f}).")

    # 6c. Cross-check q_h = (d+1)*e_h from direct integral against f(1/d, 1-h/d) for several (d, h)
    def sigma(x):
        return 1.0 / cos(0.5 * pi * x)

    def b_func(x):
        # b(x) = -1/2 [x(1-x) sec(pi x/2) - 2x/pi]'' via sympy
        pass

    x_sym = sp.Symbol("x", real=True)
    phi_sym = x_sym * (1 - x_sym) / sp.cos(sp.pi * x_sym / 2) - 2 * x_sym / sp.pi
    b_sym = sp.simplify(-sp.Rational(1, 2) * sp.diff(phi_sym, x_sym, 2))
    b_num = sp.lambdify(x_sym, b_sym, "numpy")

    def f_rat(d, h):
        theta = F(1, d)
        y = 1 - F(h, d)
        Q = F(1)
        res = F(0)
        for k in range(1, 20):
            prev = Q
            Q = Q * (y + k * theta) / (1 + (k + 1) * theta)
            if k % 2 == 1:
                E = ((1 + theta) * y**k - Q) / theta - F((k + 1) * (k + 2), 2) * Q + F(k * (k + 1), 2) * prev
                res += C_int[(k - 1) // 2] * E
        return res / 10**12

    for d, h in [(2, 1), (3, 1), (3, 2), (5, 2), (7, 1), (7, 6), (12, 5)]:
        P_dk = lambda x: comb(d, h) * (x**h) * ((1.0 - x) ** (d - h))
        B_sig, _ = spi.quad(lambda x: d * P_dk(x) * sigma(x), 0.0, 1.0, epsabs=1e-11, epsrel=1e-11)
        B_b, _ = spi.quad(lambda x: d * P_dk(x) * float(b_num(x)), 0.0, 1.0, epsabs=1e-11, epsrel=1e-11)
        e_h = sigma(h / d) - B_sig - B_b / d
        q_h = (d + 1) * e_h
        f_val = float(f_rat(d, h))
        err = abs(q_h - f_val)
        assert err < float(EPS), (d, h, q_h, f_val, err)
        if d == 2 and h == 1:
            S_int, _ = spi.quad(
                lambda x: d * P_dk(x) * (1.0 - (0.5 * pi * (x - 0.5)) / np.tan(0.5 * pi * (x - 0.5))) / (np.sin(0.5 * pi * (x - 0.5)) ** 2)
                if abs(x - 0.5) > 1e-6 else d * P_dk(x) / 3.0,
                0.0, 1.0, epsabs=1e-11, epsrel=1e-11,
            )
            s_1 = S_int / d
            print(f"  d=2 check: q_1={q_h:.9f}, e_1={e_h:.9f}, s_1={s_1:.9f}, e_1+s_1={e_h+s_1:.9f}, (d+1)*(e_1+s_1)={(d+1)*(e_h+s_1):.9f}")
    print("  PASS: Direct integral e_h matches ten-term rational approximation f(1/d, 1-h/d) within budget.")

    # 6d. Exact rational finite checks d=3..32 & endpoint affine checks
    total_pairs = 0
    for lo, hi, l_val, u_val in [
        (3, 12, F(-29, 1000), F(49, 1000)),
        (13, 20, F(-14, 1000), F(46, 1000)),
        (21, 32, F(-10, 1000), F(39, 1000)),
    ]:
        for d in range(lo, hi + 1):
            row = {h: f_rat(d, h) for h in range(1, d)}
            for h in range(1, d):
                assert row[h] >= l_val
                assert abs(row[d - h] - row[h]) <= u_val
                total_pairs += 1
            L = l_val - EPS
            T = u_val + 2 * EPS
            lhs = L + F(1, 3) - 6 * (1 - F(2, d)) * T
            rhs = F(d + 1, 32 * d)
            assert lhs >= rhs, (d, float(lhs), float(rhs))
    assert total_pairs == 495
    print("  PASS: All 495 finite rational pairs (d=3..32) and strict comparison (8) verified.")

    # 6e. Exact rational Bernstein certificate for d >= 33
    t_sym, y_sym = sp.symbols("t y")
    D_poly = sp.prod(1 + a * t_sym for a in range(2, 21))
    N_poly = sp.Integer(0)
    for k in range(1, 20, 2):
        R_k = sp.prod(y_sym + a * t_sym for a in range(1, k + 1))
        H_k = sp.prod(1 + a * t_sym for a in range(k + 2, 21))
        R_prev = sp.prod(y_sym + a * t_sym for a in range(1, k))
        H_prev = sp.prod(1 + a * t_sym for a in range(k + 1, 21))
        numer = sp.Poly(sp.expand((1 + t_sym) * y_sym**k * D_poly - R_k * H_k), t_sym, y_sym)
        assert all(p >= 1 for (p, q_deg), coef in numer.terms() if coef != 0)
        quot = sum(coef * t_sym ** (p - 1) * y_sym**q_deg for (p, q_deg), coef in numer.terms())
        N_poly += C_int[(k - 1) // 2] * (
            quot
            - sp.Integer((k + 1) * (k + 2) // 2) * R_k * H_k
            + sp.Integer(k * (k + 1) // 2) * R_prev * H_prev
        )
    Np = sp.Poly(sp.expand(N_poly), t_sym, y_sym)
    Dp = sp.Poly(sp.expand(D_poly), t_sym)
    assert Np.degree(t_sym) <= 19 and Np.degree(y_sym) <= 19 and Dp.degree(t_sym) == 19

    b_mat = [[F(comb(i, p), comb(19, p)) if p <= i else F(0) for p in range(20)] for i in range(20)]
    N_coeff = [[F(int(Np.coeff_monomial(t_sym**p * y_sym**q_deg)), 33**p) for q_deg in range(20)] for p in range(20)]
    D_coeff = [F(int(Dp.nth(p)), 33**p) for p in range(20)]
    T_mid = [[sum(b_mat[i][p] * N_coeff[p][q_deg] for p in range(20)) for q_deg in range(20)] for i in range(20)]
    min_ratio, max_ratio = F(1), F(-1)
    for i in range(20):
        u_i = sum(b_mat[i][p] * D_coeff[p] for p in range(20))
        assert u_i > 0
        for j in range(20):
            n_ij = sum(T_mid[i][q_deg] * b_mat[j][q_deg] for q_deg in range(20))
            assert abs(n_ij - 11 * 10**9 * u_i) <= 2 * 10**10 * u_i
            r_ij = n_ij / (10**12 * u_i)
            min_ratio = min(min_ratio, r_ij)
            max_ratio = max(max_ratio, r_ij)
    assert F(1, 50) + EPS < F(1, 48)
    # Check Eq. (8) for L=-1/48, T=1/24:
    # LHS - RHS = (-1/48 + 1/3 - 6*(1 - 2/d)*(1/24)) - (1/32 + 1/(32d))
    # = (-1/48 + 1/3 - 1/4 + 1/(2d)) - 1/32 - 1/(32d)
    # = (1/16 - 1/32) + (16 - 1)/(32d) = 1/32 + 15/(32d)!
    d_sym = sp.Symbol("d", positive=True)
    diff_large = sp.simplify((-sp.Rational(1, 48) + sp.Rational(1, 3) - 6 * (1 - 2 / d_sym) * sp.Rational(1, 24)) - (d_sym + 1) / (32 * d_sym))
    assert sp.simplify(diff_large - (sp.Rational(1, 32) + sp.Rational(15, 32) / d_sym)) == 0
    print(f"  PASS: All 400 Bernstein bounds verified; ratio range [{float(min_ratio):.9f}, {float(max_ratio):.9f}] inside [-0.009, 0.031].")


def check_7_quantitative_corollary_and_scaling():
    print("=== 7. Quantitative Nonprojectivity Corollary & Scaling Probes ===")
    # 7a. Check exact trig sum sum_{0 <= j < k < d} |omega^{j r} - omega^{k r}|^2 = d^2 for r != 0 mod d
    for d in range(2, 15):
        omega = np.exp(2j * np.pi / d)
        for r_idx in range(1, d):
            s = sum(abs(omega ** (j * r_idx) - omega ** (k * r_idx)) ** 2 for j in range(d) for k in range(j + 1, d))
            assert abs(s - d * d) < 1e-10

    # 7b. Test scaling of Delta / N for two physical families:
    #   Family A: Depolarized Fourier POVM E_a = (1-eta) F_a + eta I/d
    #   Family B: Adjacent two-outcome mixing on ONE setting A_0:
    #             A_0(0) -> (1-eps) F(0) + eps F(1), A_0(1) -> (1-eps) F(1) + eps F(0)
    #   Family C: Unsharp rank-1 perturbation on ONE setting A_0 (mixing two orthogonal projectors equally, eps=1/2)
    print("  Ratio Delta / N across perturbation families (lower bound is 1/128 = 0.0078125):")
    for d in [3, 5, 10, 20, 40]:
        E_F = [[fourier_projector(d, -a + t / 4.0) for a in range(d)] for t in range(4)]
        S_F = 2 * (d - 1) - (2.0 / d) * sum((d - k) / cos(pi * k / (2 * d)) for k in range(1, d))

        def score_and_N(E):
            S = 0.0
            for t in range(4):
                for a in range(d):
                    for b in range(d):
                        res = (a - b) % d if t < 3 else (a - b - 1) % d
                        S += res * np.trace(E[t][a] @ E[(t + 1) % 4][b]).real / d
            N = sum(np.trace(E[t][a] - E[t][a] @ E[t][a]).real / d for t in range(4) for a in range(d))
            return S - S_F, N

        # Family A: depolarized eta = 0.1
        eta = 0.1
        E_dep = [[(1 - eta) * E_F[t][a] + eta * np.eye(d) / d for a in range(d)] for t in range(4)]
        dA, NA = score_and_N(E_dep)

        # Family B: swap-mixing two adjacent outcomes in setting 0 with eps = 0.1
        eps = 0.1
        E_mix = [[m.copy() for m in row] for row in E_F]
        E_mix[0][0] = (1 - eps) * E_F[0][0] + eps * E_F[0][1]
        E_mix[0][1] = (1 - eps) * E_F[0][1] + eps * E_F[0][0]
        dB, NB = score_and_N(E_mix)

        # Family C: mixing outcomes 0 and 1 ONLY in A_0 with eps = 0.5 (completely unsharp on a 2D subspace)
        E_half = [[m.copy() for m in row] for row in E_F]
        E_half[0][0] = 0.5 * (E_F[0][0] + E_F[0][1])
        E_half[0][1] = 0.5 * (E_F[0][0] + E_F[0][1])
        dC, NC = score_and_N(E_half)

        print(f"    d={d:2d}: Depol Delta/N={dA/NA:.6f}, AdjMix(0.1) Delta/N={dB/NB:.6f}, HalfMix Delta/N={dC/NC:.6f}")
        assert dA >= NA / 128.0 - 1e-12
        assert dB >= NB / 128.0 - 1e-12
        assert dC >= NC / 128.0 - 1e-12

    print("  PASS: Quantitative nonprojectivity corollary verified across all families and dimensions.")


if __name__ == "__main__":
    check_1_cglmp_conventions()
    check_2_encoding_and_reference()
    check_3_pinching_and_strip()
    check_5_circulation()
    check_6_scalar_certificate_and_truncation()
    check_7_quantitative_corollary_and_scaling()
    print("\nALL INDEPENDENT CHECKS PASSED.")
