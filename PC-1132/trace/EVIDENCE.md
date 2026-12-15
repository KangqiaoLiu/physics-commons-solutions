# Recovered evidence for the spherical argument

Times refer to actual logged runs on 2026-12-15 (UTC). Method descriptions are retrospective summaries tied to the artifacts below, not reconstructed conversations. The fenced blocks reproduce selected lines of the compiler output. Original receipt names and SHA-256 digests are indexed in REDACTED_COMPILE_EVENTS.jsonl.

**Commands.** The following shell commands are normalized from the retained build scripts, with absolute compiler and build paths replaced and the environment setup omitted. The module loop supplied each real module name in turn. The second command checks the assembled sphere implication alone.

~~~sh
lean -j2 -R src -o "<build>/$module.olean" "src/$module.lean"
lean -j2 RecheckSphere.lean
~~~

### 2026-12-15T13:27:23Z · TriangularHeatFinitePart

A hard radial cutoff and an exponentially damped sum differ by a finite constant. Averaging the actual cutoff against an exponential variable kept the logarithmic singularity integrable and produced the shift minus pi times Euler’s constant. Omitting the shift would prevent the small-parameter and large-parameter lower estimates from meeting.

Source receipt: new_TriangularHeatFinitePart_20261215-132714.log.

~~~text
'PC1132Rebuild.triangularHeatFinitePart_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
child wall=2.474s; max_rss_kib=3278580; user=2.409s; sys=0.563s; exit=0
~~~

### 2026-12-15T13:37:09Z · ModThreeGammaOne

To attach a closed value to the lattice finite part, the arithmetic proof factored the lattice series by counting Eisenstein norms. It evaluated a derivative at zero using telescoping character blocks, then transported it to one by the odd-character functional equation. This connects the finite part to the Gamma expression without a numerical fit.

Source receipt: new_ModThreeGammaOne_20261215-133659.log.

~~~text
'PC1132Rebuild.threeLFunction_deriv_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC1132Rebuild.triangularGamma_bhs' depends on axioms: [propext, Classical.choice, Quot.sound]
child wall=2.558s; max_rss_kib=3864440; user=2.422s; sys=0.586s; exit=0
~~~

### 2026-12-15T13:56:28Z · SphereGridPacking

Knowing the density of points in a patch does not make their differences lattice vectors. For the upper bound the construction actually places lattice points, in ordered charts with a boundary margin. The cover of the complement of the boundary strips proves that at least N eligible centers exist. These statements are uniformly quantified and do not extrapolate from a finite sample.

Source receipt: new_SphereGridPacking_20261215-135505.log.

~~~text
'PC1132Rebuild.SphereNet.cover_tiles' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC1132Rebuild.Mesh.grid' depends on axioms: [propext, Classical.choice, Quot.sound]
child wall=4.166s; max_rss_kib=3899640; user=4.881s; sys=0.649s; exit=0
~~~

### 2026-12-15T14:05:04Z · SphereUpperAsymptotic

Within a chart, the short differences in each row inject into a lattice disk. Across charts there is no such identification. The far-row inequality instead compares each weight with the area integral over the partner’s disjoint tile. The cap integral supplies the constant term that a local replacement would miss.

Source receipt: new_SphereUpperAsymptotic_20261215-140142.log.

~~~text
'PC1132Rebuild.Mesh.far_row_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC1132Rebuild.Mesh.row_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC1132Rebuild.upperEnergy_eventual' depends on axioms: [propext, Classical.choice, Quot.sound]
child wall=5.476s; max_rss_kib=3901176; user=6.341s; sys=0.798s; exit=0
~~~

### 2026-12-15T14:09:58Z · SphereDiffuseIntegral

The singularity near Gaussian parameter zero is controlled directly on the sphere. Positivity for the difference between the point measure and uniform area gives an integrable short-range-in-parameter comparison. The diagonal is subtracted exactly, contributing minus T after integration.

Source receipt: new_SphereDiffuseIntegral_20261215-140542.log.

~~~text
'PC1132Rebuild.sphereDensity_background' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC1132Rebuild.sphereDensity_short' depends on axioms: [propext, Classical.choice, Quot.sound]
child wall=3.533s; max_rss_kib=3932216; user=3.633s; sys=0.717s; exit=0
~~~

### 2026-12-15T14:15:07Z · Assembly failure

The lower estimates were combined into a scalar inequality. An unnecessary simplification remained after a rewrite. The failed attempt is recorded as new_SphereAssembly_20261215-141501.log. The repair removed that simplification, retaining the same inequality.

~~~text
src/SphereAssembly.lean:509:2: error: `dsimp` made no progress
child wall=6.810s; max_rss_kib=3923472; user=9.171s; sys=0.918s; exit=1
~~~

### 2026-12-15T14:18:42Z · SphereAssembly

For arbitrary configurations the lower argument averages a planar positive-definiteness estimate over all cap centers. The planar comparison depends on the Fourier minorant theorem, and Poisson summation fixes its value through contact and dual zeros. The long-time integral uses a pointwise minimum dominated by the planar heat sum. Together with the short-time estimate this gives the exact limit conditional on the stated minorant family.

Source receipt: new_SphereAssembly_20261215-141834.log.

~~~text
'PC1132Rebuild.DualTest.density_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC1132Rebuild.triangular_match' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC1132Rebuild.sphereLimit_of_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC1132Rebuild.exactSphereLimit_of_real_tests' depends on axioms: [propext, Classical.choice, Quot.sound]
child wall=7.457s; max_rss_kib=3943600; user=10.290s; sys=0.875s; exit=0
~~~

### 2026-12-15T14:23:43Z · Full-import lexical failure

A narrow import and a full Mathlib import tokenized the same expression differently. With all Mathlib declarations available the less-than sign and initial m of meshScale were parsed as the strict matroid minor notation. Receipt: probe_assembled_20261215-141919.log.

~~~text
RecheckSphere.lean:5272:40: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  OfNat (Matroid ?m.6) 0
RecheckSphere.lean:5272:43: error: Function expected at
  eshScale
RecheckSphere.lean:5292:20: error(lean.unknownIdentifier): Unknown identifier `meshScale_pos`
child wall=88.854s; max_rss_kib=6922484; user=152.220s; sys=3.754s; exit=1
~~~

### 2026-12-15T14:28:43Z · Verified sphere-only file

Two spaces were inserted: “0<meshScale N” became “0 < meshScale N”. The module source was unchanged; the corrected standalone file had SHA-256 eedc6d3e13019665ac1ed0bd290dfcbeae768cba535fb330093baf3168ffc0cc. The compiler now accepted the implication. Receipt: probe_assembled_20261215-142420.log.

~~~text
'PC1132Rebuild.exactSphereLimit_of_real_tests' depends on axioms: [propext, Classical.choice, Quot.sound]
child wall=92.490s; max_rss_kib=7012576; user=160.631s; sys=3.509s; exit=0
~~~

