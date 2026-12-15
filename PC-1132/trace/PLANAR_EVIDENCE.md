# Recovered evidence for the Gaussian minorant

These are verbatim compiler excerpts with retrospective descriptions of the corresponding proof steps. Timestamps are the ends of the recorded runs. The event index includes the source and log hashes. Times in these excerpts refer to development builds, not to the comparison of the single-file answer.

The build driver selected the pinned Mathlib installation and ran the following command with one module name at a time. Local paths are shortened:

~~~sh
lean -j2 -R src -o "<build>/$module.olean" "src/$module.lean"
~~~

### 2026-12-15T15:27:13Z · Bernstein checks on rounded intervals

The first group checked signs on a 21-by-8 coefficient table with directed rounding. It includes the four exceptional comparisons on all their subintervals. These tests establish inequalities for interval inputs. A further proof is needed to show that the actual analytic coefficients lie in those intervals.

Receipt: new_Sign00_20261215-152647.log.

~~~text
'OAI.AtomicTriangular.FiniteCertificate.ord000' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.AtomicTriangular.FiniteCertificate.exc0' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.AtomicTriangular.FiniteCertificate.exc1' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.AtomicTriangular.FiniteCertificate.exc2' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.AtomicTriangular.FiniteCertificate.exc3' depends on axioms: [propext, Classical.choice, Quot.sound]
child wall=25.953s; max_rss_kib=4100428; user=24.656s; sys=1.348s; exit=0
~~~

### 2026-12-15T15:26:44Z · Spectral entries

The spectral tables use interval estimates for the Fourier columns. This is the receipt for one block. The proof later combines all blocks with the physical matrix and the two inverse calculations.

Receipt: new_Spectrum11_20261215-152617.log.

~~~text
'FiniteBlock.spe11' depends on axioms: [propext, Classical.choice, Quot.sound]
child wall=27.881s; max_rss_kib=6389468; user=26.427s; sys=1.362s; exit=0
~~~

### 2026-12-15T14:30:14Z · First packed matrix proof failed

The packed check computed many matrix entries together. Bounding the error in replacing their factors by interval endpoints left a numerical equality open. This failed invocation does not contribute to the proof.

Receipt: new_FastJet_20261215-142918.log.

~~~text
src/FastJet.lean:18:54: error: unsolved goals
⊢ 200000000000000000000000000 * (13 * ↑scale) = 2 * 10 ^ 26 * (13 * ↑scale)
child wall=56.391s; max_rss_kib=5250200; user=50.129s; sys=6.394s; exit=1
~~~

### 2026-12-15T14:33:40Z · The endpoint estimate closes

Applying arithmetic normalization to both conversion goals resolved the numerical mismatch. The resulting lemma controls the error for all rows of the packed product.

Receipt: new_FastJet_20261215-143252.log.

~~~text
'OAI.AtomicTriangular.FiniteCertificate.JetProof.jetMatrixTable_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
child wall=48.483s; max_rss_kib=5461836; user=45.367s; sys=3.333s; exit=0
~~~

### 2026-12-15T14:58:39Z · Analytic membership of the coefficient table

The interval inverse estimates and right-hand side bounds yield enclosures for both solution arrays. Adding and subtracting these arrays and including the endpoint rows proves the coefficient bounds used in the sign checks.

Receipt: new_VerifyA_20261215-145834.log.

~~~text
'OAI.AtomicTriangular.FiniteCertificate.A2Table_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'OAI.AtomicTriangular.FiniteCertificate.verifiedA' depends on axioms: [propext, Classical.choice, Quot.sound]
child wall=5.046s; max_rss_kib=3741496; user=4.531s; sys=0.654s; exit=0
~~~

### 2026-12-15T15:33:18Z · All positive Gaussian parameters

The finite inequalities are combined with analytic curvature and remainder estimates. The final theorem supplies a radial Schwartz minorant, nonnegative Fourier transform, contact on every nonzero primal lattice point and zeros on the nonzero dual lattice. The spherical comparison uses this precise conclusion.

Receipt: new_AnalyticConclusion_20261215-153248.log.

~~~text
'OAI.AtomicTriangular.sharp_gaussian_minorants' depends on axioms: [propext, Classical.choice, Quot.sound]
child wall=29.820s; max_rss_kib=7112964; user=34.490s; sys=3.416s; exit=0
~~~

