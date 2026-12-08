#!/usr/bin/env python3
"""Standard-library-only independent mirror check of all mathematical obligations of PC-2620."""
import cmath
import json
import math
from collections import deque
from pathlib import Path

radius = 1
channels = 4
rx, ry = 0.5, 1.0
C_bound, q_bound, gap = 32.0, 0.5, 0.2

def hopping(dx, dy, a, b):
    if dx == -1 and dy == 0 and a == b: return 3j / 160
    if dx == 1 and dy == 0 and a == b: return -3j / 160
    if dx == 0 and dy == 0 and ((a == 0 and b == 1) or (a == 1 and b == 0)): return 1.0 + 0j
    if dx == 0 and dy == 1 and a == 0 and b == 1: return 2.0 + 0j
    if dx == 0 and dy == -1 and a == 1 and b == 0: return 2.0 + 0j
    return 0j

def loss(ch, dx, dy, a):
    if ch == 0 and a == 0 and dx == 0 and dy == 0: return 1.0 + 0j
    if ch == 2 and a == 1 and dx == 0 and dy == 0: return 1.5 + 0j
    if ch == 1 and a == 0:
        if dx == 0 and dy == 0: return 0.25 + 0j
        if dx == 1 and dy == 0: return -0.25 + 0j
    if ch == 3 and a == 1:
        if dx == 0 and dy == 0: return 0.25 + 0j
        if dx == 1 and dy == 0: return -0.25 + 0j
    return 0j

def main():
    for dx in range(-2, 3):
        for dy in range(-2, 3):
            within = (abs(dx) <= radius and abs(dy) <= radius)
            for a in range(2):
                for b in range(2):
                    assert hopping(-dx, -dy, b, a) == hopping(dx, dy, a, b).conjugate()
                    if not within:
                        assert hopping(dx, dy, a, b) == 0j
                if not within:
                    for ch in range(channels):
                        assert loss(ch, dx, dy, a) == 0j

    summary = []
    for N in [2, 3, 4, 5, 6]:
        sites = [(a, x, y) for a in range(2) for x in range(N) for y in range(N - (1 if a == 1 else 0))]
        M = len(sites)
        idx = {s: i for i, s in enumerate(sites)}

        H = [[hopping(p[1] - q[1], p[2] - q[2], p[0], q[0]) for q in sites] for p in sites]
        jumps = [(ch, kx, ky) for ch in range(channels) for kx in range(N + 2 * radius) for ky in range(N + 2 * radius)]
        L_rows = []
        for ch, kx, ky in jumps:
            row = [loss(ch, p[1] - kx + radius, p[2] - ky + radius, p[0]) for p in sites]
            if any(v != 0j for v in row):
                L_rows.append(row)
        G = [[sum(row[i].conjugate() * row[j] for row in L_rows) for j in range(M)] for i in range(M)]
        K = [[-1j * H[i][j] - 0.5 * G[i][j] for j in range(M)] for i in range(M)]

        for i in range(M):
            seen = {i}
            dq = deque([i])
            while dq:
                u = dq.popleft()
                for v in range(M):
                    if v not in seen and abs(K[u][v]) > 1e-12:
                        seen.add(v); dq.append(v)
            assert len(seen) == M
        has_asym_x = any(sites[i][1] + 1 == sites[j][1] and sites[i][2] == sites[j][2] and abs(abs(K[i][j]) ** 2 - abs(K[j][i]) ** 2) > 1e-12 for i in range(M) for j in range(M))
        has_step_y = any(sites[i][1] == sites[j][1] and sites[i][2] + 1 == sites[j][2] and abs(K[i][j]) > 1e-12 for i in range(M) for j in range(M))
        assert has_asym_x and has_step_y

        gauge = [rx ** p[1] * ry ** p[2] for p in sites]
        Krec = [[(1.0 / gauge[i]) * K[i][j] * gauge[j] for j in range(M)] for i in range(M)]
        max_sym_err = max(abs(Krec[i][j] - Krec[j][i]) for i in range(M) for j in range(M))
        assert max_sym_err < 1e-14

        Z_N = sum(4.0 ** (-y) for y in range(N))
        def X_val(k, x):
            return math.sqrt(2.0 / (N + 1)) * math.sin((x + 1) * k * math.pi / (N + 1))

        v_sites = [(0, y) for y in range(N)] + [(1, y) for y in range(N - 1)]
        Y_map, Yi_map, lam_y = {}, {}, {}
        lam_y[(0, 0)] = -9.0 / 16.0 + 0j
        for a, y in v_sites:
            val = ((-0.5) ** y / math.sqrt(Z_N)) if a == 0 else 0.0
            Y_map[((a, y), (0, 0))] = val + 0j
            Yi_map[((0, 0), (a, y))] = val + 0j
        for l in range(1, N):
            b = [math.sqrt(2.0 / N) * math.sin((y + 1) * l * math.pi / N) for y in range(N - 1)]
            s = math.sqrt(5.0 + 4.0 * math.cos(l * math.pi / N))
            a_vec = [0.0] * N
            for y in range(N - 1):
                a_vec[y] += 1.0 * b[y] / s
                a_vec[y + 1] += 2.0 * b[y] / s
            w = math.sqrt(s * s - (5.0 / 16.0) ** 2)
            zp = (5.0 / 16.0 - 1j * w) / (1j * s)
            zm = (5.0 / 16.0 + 1j * w) / (1j * s)
            lam_y[(0, l)] = -7.0 / 8.0 + 1j * w
            lam_y[(1, l - 1)] = -7.0 / 8.0 - 1j * w
            s2 = math.sqrt(2.0)
            for y in range(N):
                Y_map[((0, y), (0, l))] = a_vec[y] / s2
                Y_map[((0, y), (1, l - 1))] = a_vec[y] / s2
            for y in range(N - 1):
                Y_map[((1, y), (0, l))] = zp * b[y] / s2
                Y_map[((1, y), (1, l - 1))] = zm * b[y] / s2
            denom = zm - zp
            for y in range(N):
                Yi_map[((0, l), (0, y))] = (s2 / denom) * zm * a_vec[y]
                Yi_map[((1, l - 1), (0, y))] = (s2 / denom) * (-zp) * a_vec[y]
            for y in range(N - 1):
                Yi_map[((0, l), (1, y))] = (s2 / denom) * (-1.0) * b[y]
                Yi_map[((1, l - 1), (1, y))] = (s2 / denom) * (1.0) * b[y]

        V = [[0j] * M for _ in range(M)]
        W = [[0j] * M for _ in range(M)]
        eigs = [0j] * M
        for j_idx, jm in enumerate(sites):
            k = jm[1] + 1
            eigs[j_idx] = (math.cos(k * math.pi / (N + 1)) / 20.0) + lam_y[(jm[0], jm[2])]
            for p_idx, p in enumerate(sites):
                V[p_idx][j_idx] = (rx ** p[1]) * X_val(k, p[1]) * Y_map[((p[0], p[2]), (jm[0], jm[2]))]
                W[j_idx][p_idx] = (rx ** (-p[1])) * X_val(k, p[1]) * Yi_map[((jm[0], jm[2]), (p[0], p[2]))]

        def matmul(A, B):
            return [[sum(A[i][r] * B[r][j] for r in range(M)) for j in range(M)] for i in range(M)]
        VW, WV, KV = matmul(V, W), matmul(W, V), matmul(K, V)
        err_vw = max(abs(VW[i][j] - (1 if i == j else 0)) for i in range(M) for j in range(M))
        err_wv = max(abs(WV[i][j] - (1 if i == j else 0)) for i in range(M) for j in range(M))
        err_kv = max(abs(KV[i][j] - V[i][j] * eigs[j]) for i in range(M) for j in range(M))
        assert err_vw < 1e-12 and err_wv < 1e-12 and err_kv < 1e-12

        edge = {i for i, jm in enumerate(sites) if jm[0] == 0 and jm[2] == 0}
        target = idx[(0, 0, 0)]
        assert len(edge) == N and target in edge
        rates = [-2.0 * e.real for e in eigs]
        assert rates[target] > 0
        for j in range(M):
            if j != target:
                assert rates[target] < rates[j]
        for j in edge:
            for k in range(M):
                if k not in edge:
                    assert rates[j] + 2 * gap <= rates[k]

        for j in range(M):
            v_col = [V[p][j] for p in range(M)]
            w_col = [V[p][j] / gauge[p] for p in range(M)]
            tv = sum(abs(z) ** 2 for z in v_col)
            tw = sum(abs(z) ** 2 for z in w_col)
            if j in edge:
                for l in range(N + 1):
                    assert sum(abs(w_col[p]) ** 2 for p in range(M) if sites[p][2] >= l) <= C_bound * (q_bound ** l) * tw + 1e-12
                    assert sum(abs(w_col[p]) ** 2 for p in range(M) if sites[p][1] == l) <= (C_bound / N) * tw + 1e-12
                for l in range(2 * N):
                    assert sum(abs(v_col[p]) ** 2 for p in range(M) if sites[p][1] + sites[p][2] >= l) <= C_bound * (q_bound ** l) * tv + 1e-12
            else:
                for l in range(N + 1):
                    assert sum(abs(w_col[p]) ** 2 for p in range(M) if sites[p][1] == l) <= (C_bound / N) * tw + 1e-12
                    assert sum(abs(w_col[p]) ** 2 for p in range(M) if sites[p][2] == l) <= (C_bound / N) * tw + 1e-12

        s_idx = idx[(0, 0, 0)]
        weight = abs(V[s_idx][target] * W[target][s_idx]) ** 2
        expected_w = (2.0 * math.sin(math.pi / (N + 1)) ** 2 / ((N + 1) * Z_N)) ** 2
        assert weight > 0 and abs(weight - expected_w) < 1e-14
        for t in [0.0, 0.5, 2.0]:
            u = [sum(V[p][j] * cmath.exp(eigs[j] * t) * W[j][s_idx] for j in range(M)) for p in range(M)]
            du = [sum(V[p][j] * eigs[j] * cmath.exp(eigs[j] * t) * W[j][s_idx] for j in range(M)) for p in range(M)]
            assert sum(abs(z) ** 2 for z in u) <= 1.0 + 1e-12
            vac_lhs = -2.0 * sum((u[p].conjugate() * du[p]).real for p in range(M))
            vac_rhs = sum(abs(sum(row[p] * u[p] for p in range(M))) ** 2 for row in L_rows)
            assert abs(vac_lhs - vac_rhs) < 1e-12

        summary.append({
            "N": N, "sites": M, "err_vw": err_vw, "err_wv": err_wv,
            "err_kv": err_kv, "max_sym_err": max_sym_err,
            "target_rate": rates[target], "target_weight": weight
        })

    out = {
        "verifier": "stdlib-only direct mirror of registered mathematical obligations (not Lean kernel)",
        "sizes_verified": summary,
        "all_assertions_passed": True
    }
    txt = json.dumps(out, indent=2) + "\n"
    Path(__file__).with_name("challenge_mirror_verification_output.txt").write_text(txt)
    print(txt, end="")

if __name__ == "__main__":
    main()
