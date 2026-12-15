# Work and verification log

The written proof establishes the periodic winding and fixed-charge stacking comparison analytically. It computes the open-cylinder kernel and Chern number by reducing the matched surface-pair sector to an oriented shift and showing that all other blocks stay away from the energy disk. The quantitative lower bounds and exponential estimates are independent of the number of transverse cells.

`sh reproduce.sh` runs an exact signed-degree count, cut-gauge Fourier checks, full charge-sector fermion checks, rational estimates for the common all-charge gap, and an independent surface calculation. See [diagnostics.txt](diagnostics.txt) for the actual output and [trace](trace/AI_TRAJECTORY.md) for the proof development. No official machine checker is provided for PC-4710.
