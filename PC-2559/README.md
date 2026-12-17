# PC-2559: Low-temperature bulk conductivity and conditional boundary work

**Claim: partial result.** We consider the pinned nearest-neighbor β-FPUT chain, with spring potential $V(r)=r^2/2+r^4/4$, pinning $k>0$, momentum flips of rate $\gamma>0$, and the driving and thermostat of [PC-2559](https://openrsi.foundation/openrsi-physics/#commons/p/PC-2559).

1. Taking the thermodynamic limit before integration over time, the equilibrium bulk Green–Kubo integral exists, is absolutely convergent and gives a strictly positive conductivity, with a lower bound uniform for $T>0$. Put $\rho=(k+2-\sqrt{k(k+4)})/2$. Then
   $$
   D(T)=\frac{\rho}{4\gamma}+\frac{3\rho^2}{\gamma(1+\rho)^2}T+O_{k,\gamma}(T^2).
   $$
2. Number the chain **inward from the driven end** for the boundary result. If the mean energy of every right prefix is bounded by a finite function $E_*(r)=o(r^2)$ uniformly in system size, any right-window subsequential limit is a free half-line Gibbs mixture with temperature law $\kappa$. Along that subsequence, the scaled injected work tends to $\int W(T)\,\kappa(dT)$, where $W$ is the autocorrelation formula in the problem. No uniform integrability of the driven terminal momentum squared is used. For a pure trace at $T_b$, this reduces to $W(T_b)$, and the conservation identity gives scaled current $-W(T_b)$ in the official orientation.

The prefix hypothesis is not proved. Neither a deterministic macroscopic temperature profile nor the bulk constitutive law for the driven steady state is established.

## Proofs and verification

- [Bulk Green–Kubo proof](submission/BULK_GREEN_KUBO.md) and [low-temperature expansion](submission/LOW_T_BULK.md).
- [Driven boundary theorem](submission/BOUNDARY_WITHOUT_UI.md), with its [fixed-size periodic law](submission/FIXED_SIZE_PERIODIC_MOMENTS.md), [entropy bound](submission/PERIODIC_ENTROPY_INEQUALITY.md), [equilibrium half-line response](submission/BOUNDARY_RESPONSE.md), [generator cores](submission/CYLINDER_CORE.md), and [Gibbs estimates](submission/TEMPERATURE_DEPENDENCE.md).
- [Fixed-wall supplement](submission/fixed_wall/04_ALMOST_FLAT_RAMP_LIMIT.md). The wall penalty vanishes for the modified variational procedure, which recovers the exact kinetic-source restricted optimum. Identifying that optimum with the unrestricted Green–Kubo value remains open.
- PC-2559 uses expert review and has no official checking program. The three scripts below verify auxiliary harmonic, symbolic and exact polynomial identities; they do not certify the analytic proofs. Python 3 with NumPy and SymPy is needed.

```sh
cd verification
OPENBLAS_NUM_THREADS=1 python verify_harmonic.py
OPENBLAS_NUM_THREADS=1 python verify_bulk_identities.py
OPENBLAS_NUM_THREADS=1 python verify_low_t_bulk.py
```

See [sources](SOURCES.md), [verification and work log](log.md), and the [retained redacted research record](trace/WORK_RECORD.md).
