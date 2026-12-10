# PC-3072 formal proof map

The open-end branch is `OfficialOpenConclusion.official_open_target`. It uses the
literal end projector and bulk local constraints to restrict the common kernel
to the all-plus and one-zero configurations; the common-weight theorem then
yields an affine restriction of any eligible Hamiltonian to that kernel.

For periodic boundaries:
1. `OfficialCoherentTrace`, `OfficialTowerModes`, `OfficialOneZeroModes`,
   and `OfficialPeriodicBasis` construct the explicit periodic states and show
   they span the official common kernel.
2. `OfficialInitialEnergy` uses an even-phase cyclic cut and rank-one marker
   factorization. Its normalized local rows depend on at most one active bit.
   Summing and comparing the energy of a fixed weight makes the initial
   sequence affine. The argument works termwise for nonuniform terms.
3. `OfficialLocalRaising` and `OfficialTowerRaising` give the two physical
   identities for extending this affine sequence: a commutator of order
   `2*r+1` vanishes on a sum of range-`r` terms, and the physical staggered
   raising operator relates consecutive charge components. The latter proof
   telescopes a two-dimensional virtual-charge commutator rather than
   enumerating subset expansions. `OfficialTowerAffine` derives the resulting
   finite-difference recurrence, restricted to the nonzero sequence.
4. `OfficialExtraEnergy` proves exact isolated-defect row ratios and
   additivity directly from the official embeddings. `OfficialExtraModes`
   identifies these exact vectors with the maintained coherent states and
   applies the common-weight energy theorem. The extra energy is the midpoint
   for `n = 0 mod 4` or the linear extrapolation for `n = 2 mod 4`.
5. `OfficialEnergyFinish` combines the even sequence and the extra energies
   with the spanning theorem. `OfficialBondCompletion` and
   `OfficialKernelScalars` convert the affine common-kernel restriction into
   actual membership of the remaining Hermitian operator in the official bond
   algebra at the original locality range.

`OfficialMain` combines the two boundary cases at the sufficient explicit
size bound `max (max 4 r) (4 * (2*r+1) * (r+4))`. The standalone assembler uses
only the local import DAG and the exact registered definitions, not the
registered theorem's placeholder. See actual compiler/checker logs for status.
