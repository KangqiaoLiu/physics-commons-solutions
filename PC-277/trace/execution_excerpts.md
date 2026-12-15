# Dated execution excerpts

The following are selected lines of authoring logs, in UTC. They include
earlier failed checks and the correction sequence. Temporary build-directory
prefixes have been replaced, and repeated warnings, long diagnostic contexts
and unrelated environment data are omitted. A section's label identifies
the underlying authoring step; the timestamps and retained commands, errors
and exit values come from the recorded output. The modular steps refer to
intermediate files assembled into the standalone source; they are not
additional inputs to the final proof. These receipts do not substitute for
the benchmark verifier's own report.

## PSIContourCore_0

```text
2026-12-15T13:24:20Z
d54b90e0246d07747a1ac0c92a49d9158525651a9dd484da88a50fc38dbc7438  PSIContourCore.lean
lean -j2 -o PSIContourCore.olean PSIContourCore.lean
status=0
2026-12-15T13:24:28Z
```

## PSIDensityCore_0

```text
2026-12-15T13:24:28Z
fcb75944cafeff3eafb2bb5e987c18431cec892dd15d91deefc689222f621038  PSIDensityCore.lean
lean -j2 -o PSIDensityCore.olean PSIDensityCore.lean
status=0
2026-12-15T13:25:20Z
```

## DiagonallyPinchedTrace_0

```text
2026-12-15T13:25:20Z
3f8d4aad745fc593491de269b98e15d748704039c2c4b6b389827b7bc5068341  PC277Rebuild/DiagonallyPinchedTrace.lean
lean -j2 -o PC277Rebuild/DiagonallyPinchedTrace.olean PC277Rebuild/DiagonallyPinchedTrace.lean
'PC277Rebuild.nodePolynomial_dvd_traceDifferenceNumerator' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T13:25:40Z
```

## MixedResolventFraction_0

```text
2026-12-15T13:25:40Z
2fff6ac32bf0d3dc1e80721dbdc4e5b1f86a95bf050968cd629fa992a821f531  PC277Rebuild/MixedResolventFraction.lean
lean -j2 -o PC277Rebuild/MixedResolventFraction.olean PC277Rebuild/MixedResolventFraction.lean
'PC277Rebuild.diagonalMixedTrace_reduced_denominator' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T13:25:53Z
```

## DensityCutoff_0

```text
2026-12-15T13:25:53Z
27c688171417b75a99cab5f7007a209d21e777c49c4aed5e7dec2d687e23928e  PC277Rebuild/DensityCutoff.lean
lean -j2 -o PC277Rebuild/DensityCutoff.olean PC277Rebuild/DensityCutoff.lean
'PC277Rebuild.densityCutoff_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC277Rebuild.integral_density_weight_eq_cutoffs' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T13:26:04Z
```

## MixedCircleTransport_0

```text
2026-12-15T13:26:04Z
131319a14e1444693cb4dd29a224a83ea865117bf022e3db2726fe87feab062e  PC277Rebuild/MixedCircleTransport.lean
lean -j2 -o PC277Rebuild/MixedCircleTransport.olean PC277Rebuild/MixedCircleTransport.lean
'PC277Rebuild.record_mixedTrace_circle_residues' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC277Rebuild.mixedTrace_whole_circle_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T13:26:19Z
```

## MixedDensityEndpoint_0

```text
2026-12-15T13:26:19Z
e100ef965813dfdc2e768be7027cc1b7b726360c17bb287b93611906a30602c0  PC277Rebuild/MixedDensityEndpoint.lean
lean -j2 -o PC277Rebuild/MixedDensityEndpoint.olean PC277Rebuild/MixedDensityEndpoint.lean
'PC277Rebuild.mixedDensity_cutoff_endpoint_integral_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T13:26:27Z
```

## DensityContourFubini_0

```text
2026-12-15T13:26:27Z
2c8a13e95d5824d2c8789cf081adaa40c87b82e98e088cfd9f300975936de98d  PC277Rebuild/DensityContourFubini.lean
lean -j2 -o PC277Rebuild/DensityContourFubini.olean PC277Rebuild/DensityContourFubini.lean
'PC277Rebuild.mixedTrace_integrated_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T13:26:36Z
```

## IntegratedNodeContours_0

```text
2026-12-15T13:26:36Z
4941209af1e96282119f07f42c17a721ac3a661285d03e0e161471832452d11b  PC277Rebuild/IntegratedNodeContours.lean
lean -j2 -o PC277Rebuild/IntegratedNodeContours.olean PC277Rebuild/IntegratedNodeContours.lean
'PC277Rebuild.integrated_mixed_all_node_contours' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T13:26:47Z
```

## RealDiagonalDensity_0

```text
2026-12-15T13:26:47Z
c2faaaf56ee1169be025f9381292675db8d2ca17a61a33af138f57686acbdc79  PC277Rebuild/RealDiagonalDensity.lean
lean -j2 -o PC277Rebuild/RealDiagonalDensity.olean PC277Rebuild/RealDiagonalDensity.lean
'PC277Rebuild.traceDensity_pinched_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC277Rebuild.resolvent_shiftDiagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T13:26:58Z
```

## ThreeNodeSlice_0

```text
2026-12-15T13:26:58Z
ce66494a4bd40636dae8077e22de0109b44a2d9f1b2107c99a1885e717855c39  PC277Rebuild/ThreeNodeSlice.lean
lean -j2 -o PC277Rebuild/ThreeNodeSlice.olean PC277Rebuild/ThreeNodeSlice.lean
'PC277Rebuild.densityMoment_threeNode_positive_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC277Rebuild.densityMoment_threeNode_negative_half' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T13:27:07Z
```

## ActualDensityIntegrated_0

```text
2026-12-15T13:27:07Z
f40922af656f5792147e0eade607be365fd8e15885db2dde903c5b0d989e681f  PC277Rebuild/ActualDensityIntegrated.lean
lean -j2 -o PC277Rebuild/ActualDensityIntegrated.olean PC277Rebuild/ActualDensityIntegrated.lean
'PC277Rebuild.actualDensity_integrated_mixed_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T13:27:12Z
```

## BetaTaylor_0

```text
2026-12-15T13:27:12Z
0ce0658c833d02cdf09ccf2cf9260a6e1bde7e4c8fdc6bb721746c82716c80b6  PC277Rebuild/BetaTaylor.lean
lean -j2 -o PC277Rebuild/BetaTaylor.olean PC277Rebuild/BetaTaylor.lean
PC277Rebuild/BetaTaylor.lean:38:61: error: failed to prove nonzeroness
'PC277Rebuild.cutoff_choose' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'PC277Rebuild.actualDensity_mixed_taylor' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
status=1
2026-12-15T13:27:20Z
```

## BetaTaylor_1

```text
2026-12-15T13:27:26Z
159769e311435e7cd7a2e4326129cc9e10f46fbf9cea3e0ed00d7347e6356414  PC277Rebuild/BetaTaylor.lean
lean -j2 -o PC277Rebuild/BetaTaylor.olean PC277Rebuild/BetaTaylor.lean
[2026-12-15T13:27:31Z] PC277-BetaTaylor acquired common build lock
'PC277Rebuild.cutoff_choose' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC277Rebuild.actualDensity_mixed_taylor' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T13:27:33Z] PC277-BetaTaylor exit=0
status=0
2026-12-15T13:27:33Z
```

## DensityMeasure_0

```text
2026-12-15T13:30:04Z
f5a1f42dc29cbb65cf3cfd9c27528cc0816124c67bf398708563a1ca9e6c0977  PC277Rebuild/DensityMeasure.lean
lean -j2 -o PC277Rebuild/DensityMeasure.olean PC277Rebuild/DensityMeasure.lean
[2026-12-15T13:30:04Z] PC277-DensityMeasure acquired common build lock
PC277Rebuild/DensityMeasure.lean:71:28: error(lean.synthInstanceFailed): failed to synthesize instance of type class
'PC277Rebuild.threeMeasure_finite' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'PC277Rebuild.threeMeasure_continuous_integrable' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
[2026-12-15T13:30:07Z] PC277-DensityMeasure exit=1
status=1
2026-12-15T13:30:07Z
```

## DensityMeasure_1

```text
2026-12-15T13:30:21Z
53cb2b9b3e6d7c0e75dbef930cae69d98f6754e6c5ae8d2815cfbd7d56b119de  PC277Rebuild/DensityMeasure.lean
lean -j2 -o PC277Rebuild/DensityMeasure.olean PC277Rebuild/DensityMeasure.lean
[2026-12-15T13:30:21Z] PC277-DensityMeasure acquired common build lock
PC277Rebuild/DensityMeasure.lean:71:28: error(lean.synthInstanceFailed): failed to synthesize instance of type class
PC277Rebuild/DensityMeasure.lean:58:74: error: unsolved goals
'PC277Rebuild.threeMeasure_finite' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'PC277Rebuild.threeMeasure_continuous_integrable' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
[2026-12-15T13:30:25Z] PC277-DensityMeasure exit=1
status=1
2026-12-15T13:30:25Z
```

## DensityMeasure_2

```text
2026-12-15T13:30:37Z
5cc7ea8d5834b7ccefb4a8565a07991aa97e2d265e5ecc3545daa8c107b624c4  PC277Rebuild/DensityMeasure.lean
lean -j2 -o PC277Rebuild/DensityMeasure.olean PC277Rebuild/DensityMeasure.lean
[2026-12-15T13:30:37Z] PC277-DensityMeasure acquired common build lock
'PC277Rebuild.threeMeasure_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC277Rebuild.threeMeasure_continuous_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T13:30:40Z] PC277-DensityMeasure exit=0
status=0
2026-12-15T13:30:40Z
```

## DensityWeighted_0

```text
2026-12-15T13:31:13Z
139502b48c5a768057219cf94afe3fb773ea3b836df6d7e2933184f590c4e2c2  PC277Rebuild/DensityWeighted.lean
lean -j2 -o PC277Rebuild/DensityWeighted.olean PC277Rebuild/DensityWeighted.lean
[2026-12-15T13:31:13Z] PC277-DensityWeighted acquired common build lock
'PC277Rebuild.threeMeasure_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T13:31:16Z] PC277-DensityWeighted exit=0
status=0
2026-12-15T13:31:16Z
```

## PSIPolynomialCore_0

```text
2026-12-15T13:31:39Z
2a2c0ba73197ace8ef2d9b055dab8e1b9441999325f076ad82bd84d4de72a9c4  PSIPolynomialCore.lean
lean -j2 -o PSIPolynomialCore.olean PSIPolynomialCore.lean
[2026-12-15T13:31:39Z] PC277-PSIPolynomialCore acquired common build lock
PSIPolynomialCore.lean:44:6: error(lean.unknownIdentifier): Unknown identifier `iteratedDeriv_polynomial_eval`
PSIPolynomialCore.lean:42:81: error: unsolved goals
[2026-12-15T13:31:42Z] PC277-PSIPolynomialCore exit=1
status=1
2026-12-15T13:31:42Z
```

## PSIPolynomialCore_1

```text
2026-12-15T13:33:17Z
c70fe848f0bf0516ebcc8bdce3a8b45d56b0ce62d87f2d71a81e547b0c8137c1  PSIPolynomialCore.lean
lean -j2 -o PSIPolynomialCore.olean PSIPolynomialCore.lean
[2026-12-15T13:33:17Z] PC277-PSIPolynomialCore acquired common build lock
[2026-12-15T13:33:20Z] PC277-PSIPolynomialCore exit=0
status=0
2026-12-15T13:33:20Z
```

## DensityPolynomial_0

```text
2026-12-15T13:34:00Z
67a323b09c546a78bc0b53fc58c3617f5c840a5b5a950c92bf8fa29ec562f52f  PC277Rebuild/DensityPolynomial.lean
lean -j2 -o PC277Rebuild/DensityPolynomial.olean PC277Rebuild/DensityPolynomial.lean
[2026-12-15T13:34:04Z] PC277-DensityPolynomial acquired common build lock
PC277Rebuild/DensityPolynomial.lean:57:6: error: Application type mismatch: The argument
PC277Rebuild/DensityPolynomial.lean:57:7: error(lean.synthInstanceFailed): failed to synthesize instance of type class
PC277Rebuild/DensityPolynomial.lean:56:53: error: Tactic `unfold` failed to unfold `f` in
[2026-12-15T13:34:07Z] PC277-DensityPolynomial exit=1
status=1
2026-12-15T13:34:07Z
```

## DensityPolynomial_1

```text
2026-12-15T13:34:12Z
d384b7497af9c588947bf8a9e8e7693e2eb11387ffe4dd733c9b96e1aacf94c9  PC277Rebuild/DensityPolynomial.lean
lean -j2 -o PC277Rebuild/DensityPolynomial.olean PC277Rebuild/DensityPolynomial.lean
[2026-12-15T13:34:12Z] PC277-DensityPolynomial acquired common build lock
[2026-12-15T13:34:15Z] PC277-DensityPolynomial exit=0
status=0
2026-12-15T13:34:15Z
```

## DensityPolynomial_2

```text
2026-12-15T13:34:36Z
13a2e7ec6b252471208bf7a3bdd5a8b83f6bf549d018f9c41866bb69cad6486e  PC277Rebuild/DensityPolynomial.lean
lean -j2 -o PC277Rebuild/DensityPolynomial.olean PC277Rebuild/DensityPolynomial.lean
[2026-12-15T13:34:36Z] PC277-DensityPolynomial acquired common build lock
PC277Rebuild/DensityPolynomial.lean:102:73: error: unsolved goals
[2026-12-15T13:34:38Z] PC277-DensityPolynomial exit=1
status=1
2026-12-15T13:34:38Z
```

## DensityPolynomial_3

```text
2026-12-15T13:34:54Z
a7431bdc407881a07e801e8903ab2ac4fd389e9ee8317fa8bd695cec113ca500  PC277Rebuild/DensityPolynomial.lean
lean -j2 -o PC277Rebuild/DensityPolynomial.olean PC277Rebuild/DensityPolynomial.lean
[2026-12-15T13:34:57Z] PC277-DensityPolynomial acquired common build lock
'PC277Rebuild.threePinching_polynomial_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T13:35:00Z] PC277-DensityPolynomial exit=0
status=0
2026-12-15T13:35:00Z
```

## PSIAnalyticCore_0

```text
2026-12-15T13:35:51Z
ace8eeb06129f32d993e7b609efb7b262a6b5a938a88ed9752e18600be9f1ecb  PSIAnalyticCore.lean
lean -j2 -o PSIAnalyticCore.olean PSIAnalyticCore.lean
[2026-12-15T13:35:52Z] PC277-PSIAnalyticCore acquired common build lock
PSIAnalyticCore.lean:39:30: error: unknown namespace `Matrix.Norms.L2Operator`
PSIAnalyticCore.lean:77:45: error(lean.synthInstanceFailed): failed to synthesize instance of type class
PSIAnalyticCore.lean:78:27: error(lean.unknownIdentifier): Unknown constant `Matrix.toEuclideanCLM`
[2026-12-15T13:36:00Z] PC277-PSIAnalyticCore exit=1
status=1
2026-12-15T13:36:00Z
```

## PSIAnalyticCore_1

```text
2026-12-15T13:36:11Z
9413daf6e7c2762a506dfcf55ed3557881ae59cc0e9ade9f443c48d17e6090cf  PSIAnalyticCore.lean
lean -j2 -o PSIAnalyticCore.olean PSIAnalyticCore.lean
[2026-12-15T13:36:11Z] PC277-PSIAnalyticCore acquired common build lock
[2026-12-15T13:36:20Z] PC277-PSIAnalyticCore exit=0
status=0
2026-12-15T13:36:20Z
```

## ThreeStrip_0

```text
2026-12-15T13:36:45Z
817fc0f27ba53d61585f9e9558fac93fe3b41089f37e18edb99da49461d968b8  PC277Rebuild/ThreeStrip.lean
lean -j2 -o PC277Rebuild/ThreeStrip.olean PC277Rebuild/ThreeStrip.lean
[2026-12-15T13:36:55Z] PC277-ThreeStrip acquired common build lock
'CGLMPBounds.Hardy.hardyPotential_interior_pinching_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T13:37:03Z] PC277-ThreeStrip exit=0
status=0
2026-12-15T13:37:03Z
```

## PSIBoundaryCore_0

```text
2026-12-15T13:37:28Z
dcc5f66f6570cbd2a2526f47b3245042e71ed9c8eba35c99c7f803d07b4635e6  PSIBoundaryCore.lean
lean -j2 -o PSIBoundaryCore.olean PSIBoundaryCore.lean
[2026-12-15T13:37:44Z] PC277-PSIBoundaryCore acquired common build lock
PSIBoundaryCore.lean:921:5: error(lean.unknownIdentifier): Unknown constant `Real.one_le_cosh`
[2026-12-15T13:37:52Z] PC277-PSIBoundaryCore exit=1
status=1
2026-12-15T13:37:52Z
```

## PSIBoundaryCore_1

```text
2026-12-15T13:38:02Z
11a61aab9f5b9cb231f436c129d72a8974afd69db280a32791686f89cce320b7  PSIBoundaryCore.lean
lean -j2 -o PSIBoundaryCore.olean PSIBoundaryCore.lean
[2026-12-15T13:38:05Z] PC277-PSIBoundaryCore acquired common build lock
[2026-12-15T13:38:13Z] PC277-PSIBoundaryCore exit=0
status=0
2026-12-15T13:38:13Z
```

## SupportHardy_0

```text
2026-12-15T13:38:27Z
41c665ff0e4a40d86c4e9a0937882c30dc85d75bfe73c8d25865058f48af5236  PC277Rebuild/SupportHardy.lean
lean -j2 -o PC277Rebuild/SupportHardy.olean PC277Rebuild/SupportHardy.lean
[2026-12-15T13:38:36Z] PC277-SupportHardy acquired common build lock
PC277Rebuild/SupportHardy.lean:62:20: error(lean.unknownIdentifier): Unknown constant `Real.arctan_le_arctan`
PC277Rebuild/SupportHardy.lean:57:19: error: unsolved goals
[2026-12-15T13:38:39Z] PC277-SupportHardy exit=1
status=1
2026-12-15T13:38:39Z
```

## SupportHardy_1

```text
2026-12-15T13:38:54Z
5104c4cd374527f511940c9dc001fa6bcc32fbc84bd77c327ba59abafda47129  PC277Rebuild/SupportHardy.lean
lean -j2 -o PC277Rebuild/SupportHardy.olean PC277Rebuild/SupportHardy.lean
[2026-12-15T13:39:06Z] PC277-SupportHardy acquired common build lock
[2026-12-15T13:39:09Z] PC277-SupportHardy exit=0
status=0
2026-12-15T13:39:09Z
```

## PSICircleCore_0

```text
2026-12-15T13:39:28Z
3fe1058ea97783c2278de690a13c88e014a15331023b58a85f6267221aaec6ce  PSICircleCore.lean
lean -j2 -o PSICircleCore.olean PSICircleCore.lean
[2026-12-15T13:39:39Z] PC277-PSICircleCore acquired common build lock
PSICircleCore.lean:1464:60: error(lean.unknownIdentifier): Unknown constant `Real.logb`
PSICircleCore.lean:1483:40: error(lean.unknownIdentifier): Unknown constant `Real.logb`
PSICircleCore.lean:1520:19: error(lean.unknownIdentifier): Unknown constant `Real.logb`
[2026-12-15T13:40:58Z] PC277-PSICircleCore exit=1
status=1
2026-12-15T13:40:58Z
```

## SupportHardyBasis_0

```text
2026-12-15T13:39:59Z
2e47c2caa44fa7d581ae4c398ccdfd4f1fc1cec011e2108e5f218a92df5a292b  PC277Rebuild/SupportHardyBasis.lean
lean -j2 -o PC277Rebuild/SupportHardyBasis.olean PC277Rebuild/SupportHardyBasis.lean
[2026-12-15T13:41:15Z] PC277-SupportHardyBasis acquired common build lock
PC277Rebuild/SupportHardyBasis.lean:42:4: error: Type mismatch: After simplification, term
PC277Rebuild/SupportHardyBasis.lean:79:4: error: Type mismatch: After simplification, term
PC277Rebuild/SupportHardyBasis.lean:98:2: error: linarith failed to find a contradiction
[2026-12-15T13:41:18Z] PC277-SupportHardyBasis exit=1
status=1
2026-12-15T13:41:18Z
```

## SupportHardyBasis_1

```text
2026-12-15T13:41:40Z
52d75755b4bada93e6d2889be659f3155cbb768e0aee293de617526be48f1b4d  PC277Rebuild/SupportHardyBasis.lean
lean -j2 -o PC277Rebuild/SupportHardyBasis.olean PC277Rebuild/SupportHardyBasis.lean
[2026-12-15T13:41:47Z] PC277-SupportHardyBasis acquired common build lock
PC277Rebuild/SupportHardyBasis.lean:158:6: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
'PC277Rebuild.three_node_support_Hardy' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
[2026-12-15T13:41:50Z] PC277-SupportHardyBasis exit=1
status=1
2026-12-15T13:41:50Z
```

## SupportHardyBasis_2

```text
2026-12-15T13:41:54Z
f75886648cf7e6a1f6c13fb13802b0e56e17b42d2de5f6b823960456ed9b018b  PC277Rebuild/SupportHardyBasis.lean
lean -j2 -o PC277Rebuild/SupportHardyBasis.olean PC277Rebuild/SupportHardyBasis.lean
[2026-12-15T13:41:57Z] PC277-SupportHardyBasis acquired common build lock
'PC277Rebuild.three_node_support_Hardy' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T13:42:00Z] PC277-SupportHardyBasis exit=0
status=0
2026-12-15T13:42:00Z
```

## PSICircleCore_1

```text
2026-12-15T13:42:10Z
0782a4456463b9d0fcf7105414ff29ee0d996fa4deb82c6fc6f3b7d8f8959c47  PSICircleCore.lean
lean -j2 -o PSICircleCore.olean PSICircleCore.lean
[2026-12-15T13:42:29Z] PC277-PSICircleCore acquired common build lock
[2026-12-15T13:43:39Z] PC277-PSICircleCore exit=0
status=0
2026-12-15T13:43:39Z
```

## SupportedFourthRoot_0

```text
2026-12-15T13:43:19Z
a65f014c43ba1892033343fee793aa62b6b083ee7879add305b67de8504ea00b  PC277Rebuild/SupportedFourthRoot.lean
lean -j2 -o PC277Rebuild/SupportedFourthRoot.olean PC277Rebuild/SupportedFourthRoot.lean
[2026-12-15T13:44:00Z] PC277-SupportedFourthRoot acquired common build lock
PC277Rebuild/SupportedFourthRoot.lean:97:63: error: Function expected at
PC277Rebuild/SupportedFourthRoot.lean:101:15: error: Function expected at
'PC277Rebuild.partial_Hermitian_parts' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T13:44:03Z] PC277-SupportedFourthRoot exit=1
status=1
2026-12-15T13:44:03Z
```

## SupportedFourthRoot_1

```text
2026-12-15T13:44:14Z
672f836c4c09ab8cdfa51ac88894c265a8f099473af7273187335823897c6603  PC277Rebuild/SupportedFourthRoot.lean
lean -j2 -o PC277Rebuild/SupportedFourthRoot.olean PC277Rebuild/SupportedFourthRoot.lean
[2026-12-15T13:44:18Z] PC277-SupportedFourthRoot acquired common build lock
'PC277Rebuild.partial_Hermitian_parts' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T13:44:21Z] PC277-SupportedFourthRoot exit=0
status=0
2026-12-15T13:44:21Z
```

## SupportedFourthRootCircle_0

```text
2026-12-15T13:44:21Z
7fab31d7e89d018cc3e2f68be9537b39938b564143231aa7ef7d6f1984568f17  PC277Rebuild/SupportedFourthRootCircle.lean
lean -j2 -o PC277Rebuild/SupportedFourthRootCircle.olean PC277Rebuild/SupportedFourthRootCircle.lean
[2026-12-15T13:44:21Z] PC277-SupportedFourthRootCircle acquired common build lock
'CGLMPBounds.Hardy.fourthRootCircle_boundary_potential_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T13:44:26Z] PC277-SupportedFourthRootCircle exit=0
status=0
2026-12-15T13:44:26Z
```

## SupportCircle_0

```text
2026-12-15T13:44:35Z
045365970c5c71899a2b034694b3712ff4f2a151a9fe99c3b12045f562126d93  PC277Rebuild/SupportCircle.lean
lean -j2 -o PC277Rebuild/SupportCircle.olean PC277Rebuild/SupportCircle.lean
[2026-12-15T13:44:51Z] PC277-SupportCircle acquired common build lock
'PC277Rebuild.supported_fourth_root_interval_Hardy' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T13:44:53Z] PC277-SupportCircle exit=0
status=0
2026-12-15T13:44:53Z
```

## PSIScalarStructure_0

```text
2026-12-15T13:47:05Z
d73c9c38913e2e728bc8d465e9795468da4c6e3e69e50a082ba0926f900485de  PSIScalarStructure.lean
lean -j2 -o PSIScalarStructure.olean PSIScalarStructure.lean
[2026-12-15T13:47:28Z] PC277-PSIScalarStructure acquired common build lock
[2026-12-15T13:47:39Z] PC277-PSIScalarStructure exit=0
status=0
2026-12-15T13:47:39Z
```

## PSIScalarSeriesA_0

```text
2026-12-15T13:47:39Z
e497885a838eae9ff35ab7ac0b29de57680504c52a556bb5bff7e0d7a16f0543  PSIScalarSeriesA.lean
lean -j2 -o PSIScalarSeriesA.olean PSIScalarSeriesA.lean
[2026-12-15T13:48:54Z] PC277-PSIScalarSeriesA acquired common build lock
[2026-12-15T13:49:05Z] PC277-PSIScalarSeriesA exit=0
status=0
2026-12-15T13:49:05Z
```

## Projection_0

```text
2026-12-15T13:48:35Z
e7a42cbebf91427323bf2da591226ce250df975fefa56a0c2e8266ce4420c7a7  PC277Rebuild/Projection.lean
lean -j2 -o PC277Rebuild/Projection.olean PC277Rebuild/Projection.lean
[2026-12-15T13:49:20Z] PC277-Projection acquired common build lock
'PC277.idem_of_support_agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T13:49:22Z] PC277-Projection exit=0
status=0
2026-12-15T13:49:22Z
```

## PSIScalarSeriesB_0

```text
2026-12-15T13:49:05Z
e6a6db027ae767d1fc8d4954b51a9b4a7c7ab9f10f1cd8c4867f8f4b06727c55  PSIScalarSeriesB.lean
lean -j2 -o PSIScalarSeriesB.olean PSIScalarSeriesB.lean
[2026-12-15T13:49:28Z] PC277-PSIScalarSeriesB acquired common build lock
[2026-12-15T13:49:32Z] PC277-PSIScalarSeriesB exit=0
status=0
2026-12-15T13:49:32Z
```

## Projection_1

```text
2026-12-15T13:49:29Z
61abca360cc46f5d3348d89ce98dae9e08dcad7b1a182472b13beff81a280336  PC277Rebuild/Projection.lean
lean -j2 -o PC277Rebuild/Projection.olean PC277Rebuild/Projection.lean
[2026-12-15T13:49:57Z] PC277-Projection acquired common build lock
'PC277.idem_of_support_agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T13:50:00Z] PC277-Projection exit=0
status=0
2026-12-15T13:50:00Z
```

## scalar_root_reduction

```text
[2026-12-15T13:49:54Z] PC277RootReduction acquired common build lock
ScalarRootReduction.lean:51:56: error: unsolved goals
ScalarRootReduction.lean:56:58: error: No goals to be solved
ScalarRootReduction.lean:60:29: error(lean.invalidField): Invalid field `mp`: The environment does not contain `Function.mp`, so it is not possible to project the field `mp` from an expression
'PC277.scalar_margin_from_uniform' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
[2026-12-15T13:49:57Z] PC277RootReduction exit=1
```

## PSIBell_0

```text
2026-12-15T13:50:00Z
887c5825c17c09ac4c11f1fd5f66f04d898183f14c9b1f4949867552d366315c  PSIBell.lean
lean -j2 -o PSIBell.olean PSIBell.lean
[2026-12-15T13:50:18Z] PC277-PSIBell acquired common build lock
PSIBell.lean:428:15: error(lean.unknownIdentifier): Unknown constant `Real.logb`
PSIBell.lean:469:17: error(lean.unknownIdentifier): Unknown constant `Real.pi_lt_d4`
PSIBell.lean:469:32: error: unsolved goals
[2026-12-15T13:50:26Z] PC277-PSIBell exit=1
status=1
2026-12-15T13:50:26Z
```

## Cycle_0

```text
2026-12-15T13:50:10Z
f3c77b30458cbca967e5ed14616f543fcf0373942c1686c545f4b04cb6658597  PC277Rebuild/Cycle.lean
lean -j2 -o PC277Rebuild/Cycle.olean PC277Rebuild/Cycle.lean
[2026-12-15T13:50:29Z] PC277-Cycle acquired common build lock
PC277Rebuild/Cycle.lean:26:76: error: unsolved goals
PC277Rebuild/Cycle.lean:35:2: error: unsolved goals
PC277Rebuild/Cycle.lean:69:2: error: Type mismatch: After simplification, term
'PC277.cycleCarrier_fourth' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T13:50:32Z] PC277-Cycle exit=1
status=1
2026-12-15T13:50:32Z
```

## PSIBell_1

```text
2026-12-15T13:50:35Z
d1ae3605ae9cea3225fbca0be7b6d0dfb6bcf3c0cbd9856585682776806965e1  PSIBell.lean
lean -j2 -o PSIBell.olean PSIBell.lean
[2026-12-15T13:51:14Z] PC277-PSIBell acquired common build lock
[2026-12-15T13:51:21Z] PC277-PSIBell exit=0
status=0
2026-12-15T13:51:21Z
```

## scalar_root_reduction_02

```text
[2026-12-15T13:50:35Z] PC277Root-ScalarRootReduction acquired common build lock
ScalarRootReduction.lean:62:9: error(lean.unknownIdentifier): Unknown identifier `mul_le_mul_left₀`
ScalarRootReduction.lean:63:2: error: No goals to be solved
'PC277.scalar_margin_from_uniform' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
[2026-12-15T13:50:38Z] PC277Root-ScalarRootReduction exit=1
```

## Cycle_1

```text
2026-12-15T13:50:45Z
91cd212678406fc4d57d41f20cd1dd31b4a88f09e6a03395532af5cb75d45593  PC277Rebuild/Cycle.lean
lean -j2 -o PC277Rebuild/Cycle.olean PC277Rebuild/Cycle.lean
[2026-12-15T13:51:44Z] PC277-Cycle acquired common build lock
'PC277.cycleCarrier_fourth' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T13:51:47Z] PC277-Cycle exit=0
status=0
2026-12-15T13:51:47Z
```

## scalar_root_reduction_03

```text
[2026-12-15T13:51:21Z] PC277Root-ScalarRootReduction acquired common build lock
'PC277.scalar_margin_from_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T13:51:25Z] PC277Root-ScalarRootReduction exit=0
```

## PhysicalCompanion_0

```text
2026-12-15T13:51:26Z
7ac8cfca89fae88ae304ef3d5c1d3ab0eb7d354b586d668a61a5b60efd81bf5a  PC277Rebuild/PhysicalCompanion.lean
lean -j2 -o PC277Rebuild/PhysicalCompanion.olean PC277Rebuild/PhysicalCompanion.lean
[2026-12-15T13:53:06Z] PC277-PhysicalCompanion acquired common build lock
PC277Rebuild/PhysicalCompanion.lean:85:8: error: Tactic `rewrite` failed: motive is not type correct:
PC277Rebuild/PhysicalCompanion.lean:110:6: error(lean.unknownIdentifier): Unknown identifier `div_one_div`
PC277Rebuild/PhysicalCompanion.lean:104:75: error: unsolved goals
'PC277.finitePhysicalV_exact_support' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
[2026-12-15T13:53:08Z] PC277-PhysicalCompanion exit=1
status=1
2026-12-15T13:53:08Z
```

## scalar_root_reduction_04

```text
[2026-12-15T13:52:02Z] PC277Root-ScalarRootReduction acquired common build lock
'PC277.scalar_margin_from_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T13:52:05Z] PC277Root-ScalarRootReduction exit=0
```

## OfficialResidueBridge_0

```text
2026-12-15T13:52:07Z
f380b8cd3a896d1d085944e14a2369bbebc8d950a8142e10f18f7b5837f1b6af  PC277Rebuild/OfficialResidueBridge.lean
lean -j2 -o PC277Rebuild/OfficialResidueBridge.olean PC277Rebuild/OfficialResidueBridge.lean
[2026-12-15T13:53:34Z] PC277-OfficialResidueBridge acquired common build lock
PC277Rebuild/OfficialResidueBridge.lean:59:22: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
PC277Rebuild/OfficialResidueBridge.lean:74:6: error: unsolved goals
PC277Rebuild/OfficialResidueBridge.lean:89:4: error: unsolved goals
'PC277.orientedBellResidueScore_eq_original' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
[2026-12-15T13:53:36Z] PC277-OfficialResidueBridge exit=1
status=1
2026-12-15T13:53:36Z
```

## scalar_finite_rat_01

```text
[2026-12-15T13:52:24Z] PC277Root-ScalarFiniteRat acquired common build lock
'PC277.finite_band_21_28' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T13:53:06Z] PC277Root-ScalarFiniteRat exit=0
```

## scalar_poly_01

```text
[2026-12-15T13:53:08Z] PC277Root-ScalarPolyData acquired common build lock
[2026-12-15T13:53:16Z] PC277Root-ScalarPolyData exit=0
```

## PhysicalCompanion_1

```text
2026-12-15T13:53:23Z
81fc4fb1c02044960facacf50ae97cab9f07af626b66d2961ae81e123f3646e5  PC277Rebuild/PhysicalCompanion.lean
lean -j2 -o PC277Rebuild/PhysicalCompanion.olean PC277Rebuild/PhysicalCompanion.lean
[2026-12-15T13:54:45Z] PC277-PhysicalCompanion acquired common build lock
'PC277.finitePhysicalV_exact_support' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T13:54:48Z] PC277-PhysicalCompanion exit=0
status=0
2026-12-15T13:54:48Z
```

## OfficialResidueBridge_1

```text
2026-12-15T13:53:56Z
49e373f86e43bda4f908b74499f663c71f8c5e58ef2acb13cebfeb29887dfa31  PC277Rebuild/OfficialResidueBridge.lean
lean -j2 -o PC277Rebuild/OfficialResidueBridge.olean PC277Rebuild/OfficialResidueBridge.lean
[2026-12-15T13:55:11Z] PC277-OfficialResidueBridge acquired common build lock
'PC277.orientedBellResidueScore_eq_original' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T13:55:15Z] PC277-OfficialResidueBridge exit=0
status=0
2026-12-15T13:55:15Z
```

## scalar_finite_bridge_01

```text
[2026-12-15T13:54:12Z] PC277Root-ScalarFiniteBridge acquired common build lock
ScalarFiniteBridge.lean:17:46: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
ScalarFiniteBridge.lean:26:58: error: unsolved goals
[2026-12-15T13:54:16Z] PC277Root-ScalarFiniteBridge exit=1
```

## scalar_poly_expand_01

```text
[2026-12-15T13:54:18Z] PC277Root-ScalarPolyExpand acquired common build lock
[2026-12-15T13:54:38Z] PC277Root-ScalarPolyExpand exit=0
```

## CycleCrossScore_0

```text
2026-12-15T13:54:48Z
82400f3022d83ddaf49dacf3bf7e9df18bb076fa9cfb28df3ad94a8bc018d4ee  PC277Rebuild/CycleCrossScore.lean
lean -j2 -o PC277Rebuild/CycleCrossScore.olean PC277Rebuild/CycleCrossScore.lean
[2026-12-15T13:56:19Z] PC277-CycleCrossScore acquired common build lock
PC277Rebuild/CycleCrossScore.lean:18:32: error: Function expected at
PC277Rebuild/CycleCrossScore.lean:20:2: error: Tactic `apply` failed: could not unify the conclusion of `Finset.sum_congr rfl`
PC277Rebuild/CycleCrossScore.lean:43:37: error: unsolved goals
'PC277.trace_physicalV' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
[2026-12-15T13:56:21Z] PC277-CycleCrossScore exit=1
status=1
2026-12-15T13:56:21Z
```

## scalar_finite_29

```text
[2026-12-15T13:54:57Z] PC277Root-ScalarFinite29 acquired common build lock
'PC277.finite_band_29_32' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T13:55:11Z] PC277Root-ScalarFinite29 exit=0
```

## scalar_bern_rows_1

```text
[2026-12-15T13:55:15Z] PC277Root-ScalarBernRows1 acquired common build lock
'PC277.bernRow4' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T13:55:38Z] PC277Root-ScalarBernRows1 exit=0
```

## ResidueDFT_0

```text
2026-12-15T13:55:22Z
f58d568c701e9949ce12bfc42ca645e6643c1dd0f8aa2c1c43f7c75ccdcb520d  PC277Rebuild/ResidueDFT.lean
lean -j2 -o PC277Rebuild/ResidueDFT.olean PC277Rebuild/ResidueDFT.lean
[2026-12-15T13:57:03Z] PC277-ResidueDFT acquired common build lock
PC277Rebuild/ResidueDFT.lean:22:8: error(lean.synthInstanceFailed): failed to synthesize instance of type class
PC277Rebuild/ResidueDFT.lean:24:2: error: unsolved goals
PC277Rebuild/ResidueDFT.lean:43:22: error(lean.synthInstanceFailed): failed to synthesize instance of type class
'PC277.weightedWave_sum' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
[2026-12-15T13:57:11Z] PC277-ResidueDFT exit=1
status=1
2026-12-15T13:57:11Z
```

## ReferenceScore_0

```text
2026-12-15T13:55:25Z
8baddfc528613567e91327a1244fc5b78f336903109521b146440274fce52231  PC277Rebuild/ReferenceScore.lean
lean -j2 -o PC277Rebuild/ReferenceScore.olean PC277Rebuild/ReferenceScore.lean
[2026-12-15T13:57:11Z] PC277-ReferenceScore acquired common build lock
PC277Rebuild/ReferenceScore.lean:23:101: error: unsolved goals
PC277Rebuild/ReferenceScore.lean:169:8: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
PC277Rebuild/ReferenceScore.lean:171:8: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
'PC277.reference_bell_value' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
[2026-12-15T13:57:18Z] PC277-ReferenceScore exit=1
status=1
2026-12-15T13:57:18Z
```

## scalar_finite_bridge_02

```text
[2026-12-15T13:55:42Z] PC277Root-ScalarFiniteBridge acquired common build lock
ScalarFiniteBridge.lean:16:14: error: unsolved goals
[2026-12-15T13:55:45Z] PC277Root-ScalarFiniteBridge exit=1
```

## scalar_poly_bound_01

```text
[2026-12-15T13:56:28Z] PC277Root-ScalarPolyBound acquired common build lock
ScalarPolyBound.lean:10:37: error: unexpected identifier after decimal point; consider parenthesizing the number
ScalarPolyBound.lean:16:34: error: unexpected identifier after decimal point; consider parenthesizing the number
ScalarPolyBound.lean:43:32: error: unexpected identifier after decimal point; consider parenthesizing the number
[2026-12-15T13:56:30Z] PC277Root-ScalarPolyBound exit=1
```

## scalar_finite_33

```text
[2026-12-15T13:56:30Z] PC277Root-ScalarFinite33 acquired common build lock
'PC277.finite_band_33_40' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T13:57:03Z] PC277Root-ScalarFinite33 exit=0
```

## scalar_bern_rows_5

```text
[2026-12-15T13:57:21Z] PC277Root-ScalarBernRows5 acquired common build lock
'PC277.bernRow8' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T13:57:44Z] PC277Root-ScalarBernRows5 exit=0
```

## scalar_finite_bridge_03

```text
[2026-12-15T13:57:49Z] PC277Root-ScalarFiniteBridge acquired common build lock
[2026-12-15T13:57:53Z] PC277Root-ScalarFiniteBridge exit=0
```

## CycleCrossScore_1

```text
2026-12-15T13:58:21Z
ce2d5320e8c69778dd6dd411919d15b8e47587b34aa9f56dd2ea83885f72fdb1  PC277Rebuild/CycleCrossScore.lean
lean -j2 -o [temporary-build]/PC277Rebuild/CycleCrossScore.olean PC277Rebuild/CycleCrossScore.lean
PC277Rebuild/CycleCrossScore.lean:11:63: error: unsolved goals
'PC277.trace_physicalV' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
status=1
2026-12-15T13:58:24Z
```

## ScorePair_0

```text
2026-12-15T13:58:24Z
75964ed1d305740818f9f05f7f7b07375a90647cce5699070ce6f4e45f5ea89e  PC277Rebuild/ScorePair.lean
lean -j2 -o [temporary-build]/PC277Rebuild/ScorePair.olean PC277Rebuild/ScorePair.lean
PC277Rebuild/ScorePair.lean:1:0: error: object file '[temporary-build]/PC277Rebuild/CycleCrossScore.olean' of module PC277Rebuild.CycleCrossScore does not exist
status=1
2026-12-15T13:58:25Z
```

## scalar_poly_bound_02

```text
[2026-12-15T13:58:25Z] PC277Root-ScalarPolyBound acquired common build lock
ScalarPolyBound.lean:42:6: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
[2026-12-15T13:58:28Z] PC277Root-ScalarPolyBound exit=1
```

## scalar_finite_41

```text
[2026-12-15T13:58:28Z] PC277Root-ScalarFinite41 acquired common build lock
'PC277.finite_band_41_48' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T13:59:16Z] PC277Root-ScalarFinite41 exit=0
```

## PSIArcBasis_0

```text
2026-12-15T13:59:01Z
a203bcaa24164af7548742d92a1aebeda851c008a46856def1c81996c554b0b3  PSIArcBasis.lean
lean -j2 -o PSIArcBasis.olean PSIArcBasis.lean
[2026-12-15T14:01:10Z] PC277-PSIArcBasis acquired common build lock
PSIArcBasis.lean:726:4: error(lean.unknownIdentifier): Unknown identifier `ProbabilityTheory.iIndepFun`
PSIArcBasis.lean:729:5: error(lean.unknownIdentifier): Unknown identifier `ProbabilityTheory.iIndepFun_pi`
PSIArcBasis.lean:871:2: error: Type mismatch
[2026-12-15T14:01:38Z] PC277-PSIArcBasis exit=1
status=1
2026-12-15T14:01:38Z
```

## scalar_bern_rows_9

```text
[2026-12-15T13:59:31Z] PC277Root-ScalarBernRows9 acquired common build lock
'PC277.bernRow12' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T13:59:57Z] PC277Root-ScalarBernRows9 exit=0
```

## ResidueDFT_1

```text
2026-12-15T13:59:57Z
f905ae4b5734e6712cded906642e8e4188e96cf2336ee5b5891fdfb92b479f54  PC277Rebuild/ResidueDFT.lean
lean -j2 -o [temporary-build]/PC277Rebuild/ResidueDFT.olean PC277Rebuild/ResidueDFT.lean
'PC277.weightedWave_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T13:59:59Z
```

## ReferenceScore_1

```text
2026-12-15T13:59:59Z
b49c88fda98623b9b1ebb3e31d2c59431107acebd52924b3f479264c2fd03fe0  PC277Rebuild/ReferenceScore.lean
lean -j2 -o [temporary-build]/PC277Rebuild/ReferenceScore.olean PC277Rebuild/ReferenceScore.lean
'PC277.reference_bell_value' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:00:02Z
```

## ScorePair_1

```text
2026-12-15T14:00:02Z
75964ed1d305740818f9f05f7f7b07375a90647cce5699070ce6f4e45f5ea89e  PC277Rebuild/ScorePair.lean
lean -j2 -o [temporary-build]/PC277Rebuild/ScorePair.olean PC277Rebuild/ScorePair.lean
PC277Rebuild/ScorePair.lean:1:0: error: object file '[temporary-build]/PC277Rebuild/CycleCrossScore.olean' of module PC277Rebuild.CycleCrossScore does not exist
status=1
2026-12-15T14:00:03Z
```

## scalar_poly_bound_03

```text
[2026-12-15T14:00:50Z] PC277Root-ScalarPolyBound acquired common build lock
[2026-12-15T14:00:54Z] PC277Root-ScalarPolyBound exit=0
```

## CycleCrossScore_2

```text
2026-12-15T14:00:58Z
22fa3ab9ab2bd6574bc398dc2498c8c9cec0825ed2341ced30d5f96405589278  PC277Rebuild/CycleCrossScore.lean
lean -j2 -o [temporary-build]/PC277Rebuild/CycleCrossScore.olean PC277Rebuild/CycleCrossScore.lean
'PC277.trace_physicalV' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:01:01Z
```

## ScorePair_2

```text
2026-12-15T14:01:01Z
75964ed1d305740818f9f05f7f7b07375a90647cce5699070ce6f4e45f5ea89e  PC277Rebuild/ScorePair.lean
lean -j2 -o [temporary-build]/PC277Rebuild/ScorePair.olean PC277Rebuild/ScorePair.lean
PC277Rebuild/ScorePair.lean:40:28: error: Type mismatch
PC277Rebuild/ScorePair.lean:40:60: error: Type mismatch
PC277Rebuild/ScorePair.lean:55:36: error: Type mismatch
'PC277.physical_array_value' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
status=1
2026-12-15T14:01:04Z
```

## scalar_finite_49

```text
[2026-12-15T14:01:38Z] PC277Root-ScalarFinite49 acquired common build lock
'PC277.finite_band_49_56' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T14:02:35Z] PC277Root-ScalarFinite49 exit=0
```

## PSIArcBasis_1

```text
2026-12-15T14:01:55Z
4559b5eb6909a0ea1cf9f79a3794e9d94186c07c3ffd30652dfbfc0d4c760b60  PSIArcBasis.lean
lean -j2 -o PSIArcBasis.olean PSIArcBasis.lean
[2026-12-15T14:05:04Z] PC277-PSIArcBasis acquired common build lock
[2026-12-15T14:05:11Z] PC277-PSIArcBasis exit=0
status=0
2026-12-15T14:05:11Z
```

## scalar_bern_rows_13

```text
[2026-12-15T14:02:51Z] PC277Root-ScalarBernRows13 acquired common build lock
'PC277.bernRow16' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T14:03:16Z] PC277Root-ScalarBernRows13 exit=0
```

## ScorePair_3

```text
2026-12-15T14:04:52Z
daf72ccc4e5226165398aeaf390e7624391f58ec28dea85779e715f43019ec24  PC277Rebuild/ScorePair.lean
lean -j2 -o [temporary-build]/PC277Rebuild/ScorePair.olean PC277Rebuild/ScorePair.lean
'PC277.physical_array_value' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:04:56Z
```

## scalar_finite_connection_01

```text
[2026-12-15T14:04:56Z] PC277Root-ScalarFiniteConnection acquired common build lock
ScalarFiniteConnection.lean:58:15: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
'PC277.scalar_margin_finite_of_test' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
[2026-12-15T14:04:59Z] PC277Root-ScalarFiniteConnection exit=1
```

## PSIArcPair_0

```text
2026-12-15T14:05:11Z
e90466d2fce3c3eb8af39df512f629f3773eda918217596d71f725a2dad751eb  PSIArcPair.lean
lean -j2 -o PSIArcPair.olean PSIArcPair.lean
[2026-12-15T14:08:59Z] PC277-PSIArcPair acquired common build lock
PSIArcPair.lean:645:45: error: `fun_prop` was unable to prove `Measurable fun a => Int.fract (a.1 i - 0)`
PSIArcPair.lean:1649:56: error(lean.invalidField): Invalid field `re`: The environment does not contain `Function.re`, so it is not possible to project the field `re` from an expression
PSIArcPair.lean:1650:35: error(lean.invalidField): Invalid field `im`: The environment does not contain `Function.im`, so it is not possible to project the field `im` from an expression
[2026-12-15T14:09:11Z] PC277-PSIArcPair exit=1
status=1
2026-12-15T14:09:11Z
```

## scalar_finite_57

```text
[2026-12-15T14:05:18Z] PC277Root-ScalarFinite57 acquired common build lock
'PC277.finite_band_57_64' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T14:06:40Z] PC277Root-ScalarFinite57 exit=0
```

## scalar_bern_rows_17

```text
[2026-12-15T14:06:52Z] PC277Root-ScalarBernRows17 acquired common build lock
'PC277.bernRow19' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T14:07:11Z] PC277Root-ScalarBernRows17 exit=0
```

## ScoreGap_0

```text
2026-12-15T14:08:56Z
670860c40d10972ee885d06b28b213c0c98609e41aea933fc1b637b94d9273a2  PC277Rebuild/ScoreGap.lean
lean -j2 -o [temporary-build]/PC277Rebuild/ScoreGap.olean PC277Rebuild/ScoreGap.lean
PC277Rebuild/ScoreGap.lean:84:85: error: unsolved goals
'PC277.oriented_score_eq_physical_gap' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
status=1
2026-12-15T14:08:59Z
```

## PSIArcPair_1

```text
2026-12-15T14:09:34Z
553c09456545c72b803e7799fc3ee8db290728ed59e7dd3cd6cff59148be3de6  PSIArcPair.lean
lean -j2 -o PSIArcPair.olean PSIArcPair.lean
[2026-12-15T14:13:57Z] PC277-PSIArcPair acquired common build lock
[2026-12-15T14:14:07Z] PC277-PSIArcPair exit=0
status=0
2026-12-15T14:14:07Z
```

## PartialSpectral_0

```text
2026-12-15T14:09:45Z
179bd34678dd20077f8fba4f50240bb5278522cbb69ec2e2019b68d59eadc912  PC277Rebuild/PartialSpectral.lean
lean -j2 -o [temporary-build]/PC277Rebuild/PartialSpectral.olean PC277Rebuild/PartialSpectral.lean
PC277Rebuild/PartialSpectral.lean:68:4: error: Type mismatch: After simplification, term
PC277Rebuild/PartialSpectral.lean:73:4: error: Type mismatch: After simplification, term
'PC277.quarterF_projector' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
status=1
2026-12-15T14:09:55Z
```

## scalar_finite_connection_02

```text
[2026-12-15T14:10:05Z] PC277Root-ScalarFiniteConnection acquired common build lock
'PC277.scalar_margin_finite_of_test' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T14:10:09Z] PC277Root-ScalarFiniteConnection exit=0
```

## scalar_finite_conclusion

```text
[2026-12-15T14:10:17Z] PC277Root-ScalarFiniteConclusion acquired common build lock
'PC277.scalar_margin_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
[2026-12-15T14:10:20Z] PC277Root-ScalarFiniteConclusion exit=0
```

## PSIRigidity1_0

```text
2026-12-15T14:10:18Z
948430f34bb78ff09b71b593efeb361d23bc80eddd3219b042dbd42267a9ff08  PSIRigidity1.lean
lean -j2 -o PSIRigidity1.olean PSIRigidity1.lean
[2026-12-15T14:14:39Z] PC277-PSIRigidity1 acquired common build lock
[2026-12-15T14:14:47Z] PC277-PSIRigidity1 exit=0
status=0
2026-12-15T14:14:47Z
```

## scalar_bern_all

```text
[2026-12-15T14:11:09Z] PC277Root-ScalarBernAll acquired common build lock
[2026-12-15T14:11:14Z] PC277Root-ScalarBernAll exit=0
```

## ScoreGap_short_0

```text
2026-12-15T14:12:22Z
52db7dd7bc4b3b8775a4a980e956b23f0dc126cfdc8a86dc2193c9dbb4a82e21  PC277Rebuild/ScoreGap.lean
PC277Rebuild/ScoreGap.lean:1:0: error: object file '[temporary-build]/PC277Rebuild/ScorePair.olean' of module PC277Rebuild.ScorePair does not exist
status=1
2026-12-15T14:12:22Z
```

## ScalarLargeConclusion.short

```text
2026-12-15T14:12:28Z
faec0a7d239763226aa4da58b082e104b8b00cf1f5dec84be56294756a481eb4  ScalarLargeConclusion.lean
'PC277.scalar_margin_large' depends on axioms: [propext, Classical.choice, Quot.sound]
exit=0
```

## ScalarFinalMargin.short

```text
2026-12-15T14:12:34Z
8d0adcec5f62d24f42664bc01a64ed73a1723802bbb4a31d5d84586348004d6a  ScalarFinalMargin.lean
'PC277.scalar_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
exit=0
```

## ScoreGap_short_1

```text
2026-12-15T14:12:54Z
52db7dd7bc4b3b8775a4a980e956b23f0dc126cfdc8a86dc2193c9dbb4a82e21  PC277Rebuild/ScoreGap.lean
'PC277.oriented_score_eq_physical_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:12:58Z
```

## PartialSpectral_short_0

```text
2026-12-15T14:12:58Z
f8d2718617b9797353058ed510ce81ee0cb37d6536dcbdeb163e4399e2d7d328  PC277Rebuild/PartialSpectral.lean
'PC277.quarterF_projector' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:13:02Z
```

## PartialOverlap_short_0

```text
2026-12-15T14:13:02Z
cda00c123bc5f7a38ef564dca843013a086e62c37d54accdbc9b0421733345dc  PC277Rebuild/PartialOverlap.lean
PC277Rebuild/PartialOverlap.lean:49:4: error: No applicable extensionality theorem found for type
PC277Rebuild/PartialOverlap.lean:55:6: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
'PC277.supported_forbidden_nonnegative' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
status=1
2026-12-15T14:13:06Z
```

## PartialOverlap_short_1

```text
2026-12-15T14:13:17Z
2fb1973929640c4a3b2b066f9415260aace7f086823ba42ddbdf7fdf5be4856d  PC277Rebuild/PartialOverlap.lean
'PC277.supported_forbidden_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:13:21Z
```

## TripleTraceBound_short_0

```text
2026-12-15T14:13:21Z
b5a7b4515868922a4018fb6cc952e6a6ee8c65771cd28e24379b7de4c51f3661  PC277Rebuild/TripleTraceBound.lean
PC277Rebuild/TripleTraceBound.lean:92:79: error: unsolved goals
'PC277.tri_right' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
status=1
2026-12-15T14:13:24Z
```

## TripleTraceBound_short_1

```text
2026-12-15T14:13:32Z
bb79af368f136a91b2a2eb900a4edd38867430809fd123f4d6c24a066f5dfe7e  PC277Rebuild/TripleTraceBound.lean
'PC277.tri_right' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:13:36Z
```

## OneZero_short_0

```text
2026-12-15T14:13:36Z
c047310c23885f98f0ad630b56b61f3267d4a794d2d5ef1da55f7caae7831947  PC277Rebuild/OneZero.lean
PC277Rebuild/OneZero.lean:59:56: error: unsolved goals
PC277Rebuild/OneZero.lean:70:79: error: unexpected token 'at'; expected command
'PC277.one_zero_estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC277.complete_missing' depends on axioms: [propext, Classical.choice, Quot.sound]
status=1
2026-12-15T14:13:39Z
```

## ScoreGap_1

```text
2026-12-15T14:13:41Z
52db7dd7bc4b3b8775a4a980e956b23f0dc126cfdc8a86dc2193c9dbb4a82e21  PC277Rebuild/ScoreGap.lean
lean -j2 -o [temporary-build]/PC277Rebuild/ScoreGap.olean PC277Rebuild/ScoreGap.lean
'PC277.oriented_score_eq_physical_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:13:44Z
```

## PartialSpectral_1

```text
2026-12-15T14:13:44Z
f8d2718617b9797353058ed510ce81ee0cb37d6536dcbdeb163e4399e2d7d328  PC277Rebuild/PartialSpectral.lean
lean -j2 -o [temporary-build]/PC277Rebuild/PartialSpectral.olean PC277Rebuild/PartialSpectral.lean
'PC277.quarterF_projector' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:13:47Z
```

## OneZero_short_1

```text
2026-12-15T14:13:45Z
d6b3b521e66a741a26c96836c21375dd0c5cf9f6ec3897aadaed64d25cd8dffd  PC277Rebuild/OneZero.lean
'PC277.one_zero_estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC277.complete_missing' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:13:48Z
```

## PartialOverlap_0

```text
2026-12-15T14:13:47Z
2fb1973929640c4a3b2b066f9415260aace7f086823ba42ddbdf7fdf5be4856d  PC277Rebuild/PartialOverlap.lean
lean -j2 -o [temporary-build]/PC277Rebuild/PartialOverlap.olean PC277Rebuild/PartialOverlap.lean
'PC277.supported_forbidden_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:13:50Z
```

## DirectTriangleTable_short_0

```text
2026-12-15T14:13:48Z
c9ac82c5faa70acfd3986011c37f712c712b430e3ea8f5040c4fd8415c257995  PC277Rebuild/DirectTriangleTable.lean
'PC277.raw_circulation_decompose' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:13:52Z
```

## TripleTraceBound_0

```text
2026-12-15T14:13:50Z
bb79af368f136a91b2a2eb900a4edd38867430809fd123f4d6c24a066f5dfe7e  PC277Rebuild/TripleTraceBound.lean
lean -j2 -o [temporary-build]/PC277Rebuild/TripleTraceBound.olean PC277Rebuild/TripleTraceBound.lean
'PC277.tri_right' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:13:54Z
```

## DirectPartialCirculation_short_0

```text
2026-12-15T14:13:52Z
eac7e0dd5f255d0d61ff15fc94cd72692f777f812831849254dc0a0c7ceaa925  PC277Rebuild/DirectPartialCirculation.lean
'PC277.partial_root_circulation_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:13:56Z
```

## OneZero_0

```text
2026-12-15T14:13:54Z
d6b3b521e66a741a26c96836c21375dd0c5cf9f6ec3897aadaed64d25cd8dffd  PC277Rebuild/OneZero.lean
lean -j2 -o [temporary-build]/PC277Rebuild/OneZero.olean PC277Rebuild/OneZero.lean
'PC277.one_zero_estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC277.complete_missing' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:13:57Z
```

## PSIArcMeasure_0

```text
2026-12-15T14:14:07Z
0b1e89c583681926ae33fd6bd16f067bd2e8341ffbadeb5238309c8116fd86f3  PSIArcMeasure.lean
lean -j2 -o PSIArcMeasure.olean PSIArcMeasure.lean
[2026-12-15T14:17:58Z] PC277-PSIArcMeasure acquired common build lock
[2026-12-15T14:18:12Z] PC277-PSIArcMeasure exit=0
status=0
2026-12-15T14:18:12Z
```

## PhysicalArc_short_0

```text
2026-12-15T14:14:13Z
9fd64b69d3284c38848c79a0a7acaae8d82245f060f59f69ca53487c3e96cf5d  PC277Rebuild/PhysicalArc.lean
PC277Rebuild/PhysicalArc.lean:23:10: error(lean.synthInstanceFailed): failed to synthesize instance of type class
PC277Rebuild/PhysicalArc.lean:47:8: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
PC277Rebuild/PhysicalArc.lean:79:94: error: unsolved goals
'PC277.normalized_Hardy' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
status=1
2026-12-15T14:14:16Z
```

## PhysicalArc_short_1

```text
2026-12-15T14:14:33Z
988a6a5b02fea9bc4c95391475c9792e5574786a9cb7bd9d08098c31123edb19  PC277Rebuild/PhysicalArc.lean
PC277Rebuild/PhysicalArc.lean:25:10: error(lean.synthInstanceFailed): failed to synthesize instance of type class
'PC277.normalized_Hardy' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
status=1
2026-12-15T14:14:36Z
```

## PhysicalArc_short_2

```text
2026-12-15T14:14:44Z
4599b047a3cb48c17631c01a588a1da984248259d79ab004f02efa59dd70231d  PC277Rebuild/PhysicalArc.lean
'PC277.normalized_Hardy' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:14:47Z
```

## PSIRigidity2_0

```text
2026-12-15T14:14:47Z
018fe6d12736948a97b6a49a76abd0bfe17c37a232c565c19cb2696dde7191a3  PSIRigidity2.lean
lean -j2 -o PSIRigidity2.olean PSIRigidity2.lean
[2026-12-15T14:18:15Z] PC277-PSIRigidity2 acquired common build lock
[2026-12-15T14:18:34Z] PC277-PSIRigidity2 exit=0
status=0
2026-12-15T14:18:34Z
```

## PhysicalScalarAssembly_short_0

```text
2026-12-15T14:17:02Z
9457e6afae65be18a3a61f5dc9fadd597cc59860945c3d49ddccd9eda65bb907  PC277Rebuild/PhysicalScalarAssembly.lean
PC277Rebuild/PhysicalScalarAssembly.lean:38:6: error(lean.synthInstanceFailed): failed to synthesize instance of type class
PC277Rebuild/PhysicalScalarAssembly.lean:28:33: error: unsolved goals
'PC277.physical_error_lower_of_scalar_coefficients' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
status=1
2026-12-15T14:17:06Z
```

## PhysicalScalarAssembly_short_1

```text
2026-12-15T14:17:12Z
94d372af711c9a172b306abc6ea3717ef725646916b1ff79608c4c0939304f10  PC277Rebuild/PhysicalScalarAssembly.lean
'PC277.physical_error_lower_of_scalar_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:17:15Z
```

## RigiditySupport_short_0

```text
2026-12-15T14:17:58Z
006cc625806e248ec98bdd03a317872c01750e795dc4cc601d0300c05b65406d  PC277Rebuild/RigiditySupport.lean
PC277Rebuild/RigiditySupport.lean:37:6: error: Type mismatch
'PC277.physical_zero_forbidden_implies_cycle_projectors' depends on axioms: [propext,
status=1
2026-12-15T14:18:02Z
```

## PSIArcCoefficients_0

```text
2026-12-15T14:18:12Z
5f129e752d899c4cd0bbcf84efd2ccf8d985088f29a3ba849918439f2598db27  PSIArcCoefficients.lean
lean -j2 -o PSIArcCoefficients.olean PSIArcCoefficients.lean
[2026-12-15T14:21:30Z] PC277-PSIArcCoefficients acquired common build lock
[2026-12-15T14:21:46Z] PC277-PSIArcCoefficients exit=0
status=0
2026-12-15T14:21:46Z
```

## RigiditySupport_short_1

```text
2026-12-15T14:18:14Z
ac08d768b299755a0f32b0c7d01d9eb810b007a43360835442a812f5d788d272  PC277Rebuild/RigiditySupport.lean
'PC277.physical_zero_forbidden_implies_cycle_projectors' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:18:17Z
```

## PSIRigidity3_0

```text
2026-12-15T14:18:34Z
023c40339b1a3d6ae77210c11d0e9763de921bb3d8c5ae73a29ee4517265a608  PSIRigidity3.lean
lean -j2 -o PSIRigidity3.olean PSIRigidity3.lean
[2026-12-15T14:21:53Z] PC277-PSIRigidity3 acquired common build lock
[2026-12-15T14:22:09Z] PC277-PSIRigidity3 exit=0
status=0
2026-12-15T14:22:09Z
```

## PhysicalArc_0

```text
2026-12-15T14:19:34Z
4599b047a3cb48c17631c01a588a1da984248259d79ab004f02efa59dd70231d  PC277Rebuild/PhysicalArc.lean
lean -j2 -o [temporary-build]/PC277Rebuild/PhysicalArc.olean PC277Rebuild/PhysicalArc.lean
'PC277.normalized_Hardy' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:19:38Z
```

## DirectTriangleTable_0

```text
2026-12-15T14:19:38Z
c9ac82c5faa70acfd3986011c37f712c712b430e3ea8f5040c4fd8415c257995  PC277Rebuild/DirectTriangleTable.lean
lean -j2 -o [temporary-build]/PC277Rebuild/DirectTriangleTable.olean PC277Rebuild/DirectTriangleTable.lean
'PC277.raw_circulation_decompose' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:19:42Z
```

## DirectPartialCirculation_0

```text
2026-12-15T14:19:42Z
eac7e0dd5f255d0d61ff15fc94cd72692f777f812831849254dc0a0c7ceaa925  PC277Rebuild/DirectPartialCirculation.lean
lean -j2 -o [temporary-build]/PC277Rebuild/DirectPartialCirculation.olean PC277Rebuild/DirectPartialCirculation.lean
'PC277.partial_root_circulation_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:19:45Z
```

## PSIArcAverage_0

```text
2026-12-15T14:21:46Z
07424300d7336893bcc887e007fd4727a6fd3eab5e220bdacd2ea5c91e2dfc1f  PSIArcAverage.lean
lean -j2 -o PSIArcAverage.olean PSIArcAverage.lean
[2026-12-15T14:26:41Z] PC277-PSIArcAverage acquired common build lock
[2026-12-15T14:26:51Z] PC277-PSIArcAverage exit=0
status=0
2026-12-15T14:26:51Z
```

## PhysicalScalarAssembly_0

```text
2026-12-15T14:21:46Z
94d372af711c9a172b306abc6ea3717ef725646916b1ff79608c4c0939304f10  PC277Rebuild/PhysicalScalarAssembly.lean
lean -j2 -o [temporary-build]/PC277Rebuild/PhysicalScalarAssembly.olean PC277Rebuild/PhysicalScalarAssembly.lean
'PC277.physical_error_lower_of_scalar_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:21:49Z
```

## RigiditySupport_0

```text
2026-12-15T14:21:49Z
ac08d768b299755a0f32b0c7d01d9eb810b007a43360835442a812f5d788d272  PC277Rebuild/RigiditySupport.lean
lean -j2 -o [temporary-build]/PC277Rebuild/RigiditySupport.olean PC277Rebuild/RigiditySupport.lean
'PC277.physical_zero_forbidden_implies_cycle_projectors' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:21:53Z
```

## PSIRigidity4_0

```text
2026-12-15T14:22:09Z
c4da67f146e47834b371ded486b375138f3029d7bbbb2da41694858c1db8c797  PSIRigidity4.lean
lean -j2 -o PSIRigidity4.olean PSIRigidity4.lean
[2026-12-15T14:26:51Z] PC277-PSIRigidity4 acquired common build lock
[2026-12-15T14:26:54Z] PC277-PSIRigidity4 exit=0
status=0
2026-12-15T14:26:54Z
```

## SourceGap_short_0

```text
2026-12-15T14:26:57Z
d1f9e788c1c574cdc1bbc39e5f3db73d9e7c2bae1362539d6268dfa805c951f3  PC277Rebuild/SourceGap.lean
'PC277.physical_source_hardy_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC277.physical_gap_source_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:27:01Z
```

## PhysicalValue_short_0

```text
2026-12-15T14:27:01Z
2da9d4c12c23ef0873aa3ac3c76b65e9e55aac333d65c2be67c21da21e1d9830  PC277Rebuild/PhysicalValue.lean
'PC277.exact_physical_value_of_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:27:04Z
```

## RigidityZero_short_0

```text
2026-12-15T14:27:04Z
c8b4b4ee12edb456834a69c606901a5f75fbfb3a4e6d589ee51df07927303a8f  PC277Rebuild/RigidityZero.lean
'PC277.physical_saturation_forces_zero_forbidden' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC277.physical_zero_forbidden_implies_cycle_projectors' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:27:08Z
```

## RigidityUnitaryZero_short_0

```text
2026-12-15T14:27:08Z
f942098b0f081175ab450cd618b5f4b840289b23b1536c7fdb531befb6168290  PC277Rebuild/RigidityUnitaryZero.lean
'PC277.unitary_saturation_forces_zero_forbidden' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:27:12Z
```

## RigidityProjectiveCompanion_short_0

```text
2026-12-15T14:27:12Z
aebb50cc2bd8a4252b194544b8108d6c5ff1a782ff3b3941cadcf47a71196380  PC277Rebuild/RigidityProjectiveCompanion.lean
'PC277.physical_saturation_tracial_fourier_amplification' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC277.physical_saturation_conjugate_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:27:20Z
```

## SourceGap_0

```text
2026-12-15T14:31:49Z
d1f9e788c1c574cdc1bbc39e5f3db73d9e7c2bae1362539d6268dfa805c951f3  PC277Rebuild/SourceGap.lean
lean -j2 -o [temporary-build]/PC277Rebuild/SourceGap.olean PC277Rebuild/SourceGap.lean
'PC277.physical_source_hardy_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC277.physical_gap_source_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:31:53Z
```

## PhysicalValue_0

```text
2026-12-15T14:31:53Z
2da9d4c12c23ef0873aa3ac3c76b65e9e55aac333d65c2be67c21da21e1d9830  PC277Rebuild/PhysicalValue.lean
lean -j2 -o [temporary-build]/PC277Rebuild/PhysicalValue.olean PC277Rebuild/PhysicalValue.lean
'PC277.exact_physical_value_of_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:31:56Z
```

## RigidityZero_0

```text
2026-12-15T14:31:56Z
c8b4b4ee12edb456834a69c606901a5f75fbfb3a4e6d589ee51df07927303a8f  PC277Rebuild/RigidityZero.lean
lean -j2 -o [temporary-build]/PC277Rebuild/RigidityZero.olean PC277Rebuild/RigidityZero.lean
'PC277.physical_saturation_forces_zero_forbidden' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC277.physical_zero_forbidden_implies_cycle_projectors' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:31:58Z
```

## RigidityUnitaryZero_0

```text
2026-12-15T14:31:58Z
f942098b0f081175ab450cd618b5f4b840289b23b1536c7fdb531befb6168290  PC277Rebuild/RigidityUnitaryZero.lean
lean -j2 -o [temporary-build]/PC277Rebuild/RigidityUnitaryZero.olean PC277Rebuild/RigidityUnitaryZero.lean
'PC277.unitary_saturation_forces_zero_forbidden' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:32:02Z
```

## RigidityProjectiveCompanion_0

```text
2026-12-15T14:32:02Z
aebb50cc2bd8a4252b194544b8108d6c5ff1a782ff3b3941cadcf47a71196380  PC277Rebuild/RigidityProjectiveCompanion.lean
lean -j2 -o [temporary-build]/PC277Rebuild/RigidityProjectiveCompanion.olean PC277Rebuild/RigidityProjectiveCompanion.lean
'PC277.physical_saturation_tracial_fourier_amplification' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC277.physical_saturation_conjugate_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:32:05Z
```

## ExactTargets_0

```text
2026-12-15T14:32:05Z
62304745de040ec00e4d2fec7a326b6510629e3ad34904dedef4aba0dddf334b  [local-module]/ExactTargets.lean
lean -j2 -o [temporary-build]/[local-module]/ExactTargets.olean [local-module]/ExactTargets.lean
'PC000277.cglmp_fourier_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC000277.cglmp_fourier_rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
status=0
2026-12-15T14:32:14Z
```

## Standalone_228ab975a477d054ef0218be4b877b48ec419b355ab31cb860cc66170b9b36b3_0

```text
2026-12-15T14:32:19Z
228ab975a477d054ef0218be4b877b48ec419b355ab31cb860cc66170b9b36b3  submission/Solution.lean
clean isolated command: lean -j1 Solution.lean
[2026-12-15T14:35:00Z] PC277-Standalone acquired common build lock
228ab975a477d054ef0218be4b877b48ec419b355ab31cb860cc66170b9b36b3  Solution.lean
[Record interrupted: no exit code retained.]
```

## ProbeD64_d2a5ca92d8a028ee_20261215T144924

```text
2026-12-15T14:49:24Z
d2a5ca92d8a028eec6c7d7ed1853919a13e8e10e1c1402601dc1e0466d4c4ec5  evidence/split/ProbeD64.lean
command: lean -j1 evidence/split/ProbeD64.lean
[2026-12-15T14:50:35Z] PC277-ProbeD64 acquired common build lock
'PC277.finite_band_3_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC277.finite_band_64_64' depends on axioms: [propext, Classical.choice, Quot.sound]
elapsed_sec=21.72 ru_maxrss_kB=7740292 min_MemAvailable_kB=7682720
[2026-12-15T14:50:57Z] PC277-ProbeD64 exit=0
status=0
2026-12-15T14:50:57Z
```

## Standalone_27be0494f0505261b6396ec78e94e314d633109589674784d3a34d51f7b171bc_0

```text
2026-12-15T14:58:45Z
27be0494f0505261b6396ec78e94e314d633109589674784d3a34d51f7b171bc  submission/Solution.lean
clean isolated command: lean -j1 Solution.lean
[2026-12-15T14:58:49Z] PC277-Standalone acquired common build lock
27be0494f0505261b6396ec78e94e314d633109589674784d3a34d51f7b171bc  Solution.lean
'PC000277.cglmp_fourier_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'PC000277.cglmp_fourier_rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
elapsed_sec=916.59 ru_maxrss_kB=7253736 min_MemAvailable_kB=5725920
elapsed=917
[2026-12-15T15:14:06Z] PC277-Standalone exit=0
status=0
2026-12-15T15:14:06Z
```

