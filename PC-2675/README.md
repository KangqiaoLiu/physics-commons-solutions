# PC-2675: the weak-disorder spectrum of the registered diagonal-cut model

We prove the complete registered V1 statement for PC-2675. At each positive disorder strength the empirical spectrum in every rational-aspect diagonal-cut rectangle converges almost surely to a common deterministic law. When the disorder strength then tends to zero, this law converges to the distribution of $2\cos\theta_x+i\cos\theta_y$ for independent uniform angles. Its support is the entire rectangle $[-2,2]+i[-1,1]$, which equals the clean Amoeba spectrum defined by the registered winding criterion.

The unchanged official checker accepted the exact registered theorem, `rhombus_disorder_amoeba`, in a local authorized replay: **L4, 1/1**.

The proof uses a uniform expected cost of deleting a site in the logarithmic determinant. Packing through that inequality identifies the limiting mean in different shapes, and a single-site fluctuation bound yields an almost-sure limit. The normal clean square is used only as a comparison after taking the thermodynamic limit at fixed disorder. Full derivation: [submission/proof.md](submission/proof.md).

## Reproduction

- [check_output.txt](check_output.txt) is the complete accepted JSON line, unchanged. The first rejected replay and the repair are retained in [verification/](verification/).
- [log.md](log.md) explains the commands and the result. [trace/ai_trajectory.md](trace/ai_trajectory.md) is the timestamped, redacted research record, with separate independent review.
- [reproduction/Lean/](reproduction/Lean/) contains the authored proof modules. The exact standalone checker input is generated locally from a separately authorized unmodified `Challenge.lean`; [submission/README.md](submission/README.md) gives the command and digests. The standalone contains the required frozen definitions, so it is not part of this public-materials draft.
- The official [submission instructions](https://github.com/OpenRSI-Foundation/physics-commons/blob/main/join.txt) require a public materials link. Repository publication, any private transfer of the generated checker input, and the issue itself are pending the researcher's separate approval. No submission has been made.

## Sources

See [SOURCES.md](SOURCES.md) for the original problem, published finite-size comparison, spectral-potential literature, and the retained checks against related work.
