"""Numerical checks of the spectrum and occupations in uniform_filling_construction.md."""
from pathlib import Path
from fractions import Fraction
import json
import numpy as np
import scipy
from scipy.linalg import expm, eigh
from scipy import sparse

R = 4 / 5
W = 9 / 20
DX, DA, DB = 1 / 2, 1 / 2, 11 / 10
HERE = Path(__file__).resolve().parent


def chains(n):
    hx = np.diag(np.ones(n - 1), 1) + np.diag(np.ones(n - 1), -1)
    bonds = np.where(np.arange(n - 1) % 2 == 0, 1., 2.)
    hy = np.diag(bonds, 1) + np.diag(bonds, -1)
    d = np.where(np.arange(n) % 2 == 0, DA, DB)
    s = R ** np.arange(n)
    kx = -1j * (s[:, None] * hx / s[None, :]) - DX * np.eye(n)
    ky = -1j * hy - np.diag(d)
    return hx, hy, kx, ky, s, d


def lattice(n):
    hx, hy, kx, ky, _, d = chains(n)
    ident = np.eye(n)
    h = (41 / 40) * np.kron(hx, ident) + np.kron(ident, hy)
    k = np.kron(kx, ident) + np.kron(ident, ky)
    # Construct the actual jump amplitudes, independently of the damping matrix.
    jumps = []
    for j in range(n):
        degree = 1 if j in (0, n - 1) else 2
        for y in range(n):
            a = np.zeros(n * n, complex)
            a[j * n + y] = np.sqrt(2 * DX + 2 * d[y] - W * degree)
            jumps.append(a)
            if j < n - 1:
                a = np.zeros(n * n, complex)
                a[j * n + y] = np.sqrt(W)
                a[(j + 1) * n + y] = 1j * np.sqrt(W)
                jumps.append(a)
    jumps = np.array(jumps)
    gram = jumps.conj().T @ jumps
    error = np.max(np.abs(k + 1j * h + gram / 2))
    assert error < 1e-12
    assert np.linalg.eigvalsh(gram)[0] >= 1.1 - 1e-12
    return k, h, jumps, float(error)


def fock_annihilators(nsites):
    dim = 1 << nsites
    out = []
    for site in range(nsites):
        mask = 1 << site
        cols = [v for v in range(dim) if v & mask]
        rows = [v ^ mask for v in cols]
        vals = [(-1) ** ((v & (mask - 1)).bit_count()) for v in cols]
        out.append(sparse.csr_matrix((vals, (rows, cols)), shape=(dim, dim), dtype=complex))
    return out


def max_sparse(a):
    return float(np.max(np.abs(a.data))) if a.nnz else 0.


def check_full_fock_adjoint():
    n = 3
    k, h, jumps, _ = lattice(n)
    a = fock_annihilators(n * n)
    adag = [o.getH() for o in a]
    obs = [[adag[v] @ a[u] for v in range(n*n)] for u in range(n*n)]
    h_many = sum(h[u, v] * obs[v][u] for u, v in zip(*np.nonzero(h)))
    l_many = [sum(row[u] * a[u] for u in np.flatnonzero(row)) for row in jumps]
    g_many = [l.getH() @ l for l in l_many]
    error = 0.
    # Check every quadratic number-conserving observable as an operator identity
    # on the entire 512-dimensional many-body Fock space.
    for u in range(n*n):
        for v in range(n*n):
            o = obs[u][v]
            lhs = 1j * (h_many @ o - o @ h_many)
            for l, g in zip(l_many, g_many):
                lhs = lhs + l.getH() @ o @ l - (g @ o + o @ g) / 2
            rhs = sum(k[u, z] * obs[z][v] for z in np.flatnonzero(k[u]))
            rhs = rhs + sum(k[v, z].conjugate() * obs[u][z] for z in np.flatnonzero(k[v]))
            error = max(error, max_sparse(lhs - rhs))
    assert error < 1e-11
    return error


def check_full_master_equation():
    n = 3
    k, h, jumps, _ = lattice(n)
    dim = n*n + 1
    ident = np.eye(dim)
    h1 = np.zeros((dim, dim), complex)
    h1[1:, 1:] = h
    generator = -1j * (np.kron(ident, h1) - np.kron(h1.T, ident))
    for row in jumps:
        l = np.zeros((dim, dim), complex)
        l[0, 1:] = row
        g = l.conj().T @ l
        generator += np.kron(l.conj(), l) - (np.kron(ident, g) + np.kron(g.T, ident)) / 2
    # A spatially uniform incoherent single-particle preparation.
    rho = np.zeros((dim, dim), complex)
    rho[1:, 1:] = np.eye(n*n) / (n*n)
    time = 0.83
    full = (expm(generator*time) @ rho.ravel(order='F')).reshape(dim, dim, order='F')
    prop = expm(k*time)
    c = prop @ rho[1:, 1:] @ prop.conj().T
    expected = np.zeros_like(rho)
    expected[1:, 1:] = c
    expected[0, 0] = 1 - np.trace(c)
    err = float(np.max(abs(full-expected)))
    assert err < 1e-12 and abs(np.trace(full)-1) < 1e-12
    return err


def check_size(n):
    hx, hy, kx, ky, s, _ = chains(n)
    m = (n-1)//2
    q = np.arange(1, n+1)*np.pi/(n+1)
    x_spec = -DX-2j*np.cos(q)
    sv = np.sqrt(5+4*np.cos(np.arange(1,m+1)*np.pi/(m+1)))
    y_spec = np.r_[-DA, -0.8+1j*np.sqrt(sv**2-0.09), -0.8-1j*np.sqrt(sv**2-0.09)]
    spec = (x_spec[:,None]+y_spec[None,:]).ravel()
    assert np.max(np.min(abs(np.linalg.eigvals(kx)[:,None]-x_spec[None,:]),axis=1)) < 1e-8
    assert np.max(np.min(abs(np.linalg.eigvals(ky)[:,None]-y_spec[None,:]),axis=1)) < 1e-10
    v = np.zeros(n); v[::2] = (-0.5)**np.arange(m+1)
    p = np.outer(v,v)/np.dot(v,v)
    qproj = np.eye(n)-p
    assert np.max(abs(ky@p+DA*p)) < 1e-12
    assert np.max(abs(ky.conj().T@p+DA*p)) < 1e-12
    u = s[:,None]*np.sin(np.arange(1,n+1)[:,None]*q)
    u /= np.linalg.norm(u,axis=0)
    corner_weights = abs(u[0])**2*p[0,0]
    lower = 0.75*(1-R**2)**3/(1+R**2)
    assert min(corner_weights) >= lower-1e-14
    assert np.count_nonzero(np.isclose(spec.real,-1)) == n
    assert np.count_nonzero(np.isclose(spec.real,-1.3)) == n*(n-1)
    # For small systems, check the spectrum of the assembled two-dimensional model.
    direct_error = None
    if n<=9:
        k, _, _, _ = lattice(n)
        direct = np.linalg.eigvals(k)
        direct_error = float(np.max(np.min(abs(direct[:,None]-spec[None,:]),axis=1)))
        assert direct_error < 1e-8
    # Diagonalize the reciprocal horizontal chain for stable evaluation at long times.
    energies, modes = eigh(hx)
    # Orthogonal decomposition of the vertical dynamics avoids subtraction of nearly equal matrices.
    rows = []
    p0 = float(p[0,0])
    for time in [0.,0.25,0.5,1.,2.,5.,7.,10.,15.,20.]:
        # The scaled bulk propagator is exp[(Ky+0.8 I)t] Q.
        ybulk = expm((ky+0.8*np.eye(n))*time) @ qproj
        scaled_bulk = float(np.sum(abs(ybulk[0])**2))
        relative = scaled_bulk*np.exp(-0.6*time)/p0
        bound = (13/21)*np.exp(-0.6*time)
        assert relative <= bound + 1e-12
        assert np.linalg.norm(ybulk,2)**2 <= 13/7+1e-11
        # Uniform filling: the scaled horizontal corner occupation is at least one.
        row = (modes[0]*np.exp(-1j*energies*time)) @ modes.T
        uniform_scaled_x = float(np.sum(abs(row/s)**2))
        assert uniform_scaled_x >= 1-1e-12
        # The first value is n_c^b e^{2t}; the second is n_c e^{2t}.
        rows.append(dict(t=time,bulk_to_boundary=relative,analytic_upper_bound=bound,
                         uniform_boundary_scaled=p0*uniform_scaled_x,
                         uniform_corner_scaled=p0*uniform_scaled_x*(1+relative),
                         geometric_corner_scaled=p0*(1+relative)))
    return dict(N=n,boundary_population_modes=n,bulk_population_modes=n*(n-1),
                covariance_rate_counts=[n*n,2*n*n*(n-1),n*n*(n-1)**2],
                min_corner_weight=float(min(corner_weights)),corner_weight_lower_bound=lower,
                direct_spectrum_error=direct_error,
                geometric_limiting_corner_fraction=float(p0/np.sum(s**2)),
                data=rows)


def main():
    # Exact rational checks of the hopping and loss coefficients and constants.
    r=Fraction(4,5); w=1/r-r
    assert w==Fraction(9,20) and (1/r+r)/2==Fraction(41,40)
    assert 2-2*w==Fraction(11,10)
    assert (1+Fraction(3,10))/(1-Fraction(3,10))==Fraction(13,7)
    assert Fraction(13,7)/3==Fraction(13,21)
    rows=[check_size(n) for n in [3,5,9,17,33,65]]
    err_fock=check_full_fock_adjoint()
    err_master=check_full_master_equation()
    out=dict(python=__import__('sys').version.split()[0],numpy=np.__version__,scipy=scipy.__version__,
             full_fock_adjoint_max_error=err_fock,full_master_equation_max_error=err_master,
             sizes=rows)
    (HERE/'verification.json').write_text(json.dumps(out,indent=2)+'\n')
    print('All checks passed.')
    print('Maximum full-Fock adjoint discrepancy:',err_fock)
    print('Maximum full master-equation discrepancy:',err_master)
    for row in rows:
        print(f"N={row['N']:2d}: minimum corner weight {row['min_corner_weight']:.9f}; "
              f"limiting corner fraction {row['geometric_limiting_corner_fraction']:.9f}; "
              f"relative bulk contribution at t=7: {row['data'][6]['bulk_to_boundary']:.9f}")


if __name__=='__main__':
    main()
