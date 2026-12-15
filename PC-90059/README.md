# PC-90059: An exponentially attracting seven-cluster motion

Seven identical driven pendula on a freely moving common beam can sustain a regular periodic motion with seven distinct clock histories. The orbit satisfies the exact four-state escapement model and attracts all sufficiently close compatible states exponentially, uniformly over the reference phase. The seven clocks do not divide into complete antiphase pairs.

The construction uses a two-flight return that closes after a signed cyclic permutation. Rigorous finite bounds establish the shooting root, verify the first-hit order, and bound a power of the transverse return operator. Local continuation gives a motion in the trigonometric model at positive physical parameters. The final Lean theorem is `Candidate.solution : Metronome.NewClusterMotion`.

- `submission/`: the two files expected by the [proposer's pinned checker](https://github.com/yuema137/physics-commons-tasks/tree/5ac7f1292ee9a44a344933f6eb9040a84d861a73/tasks/metronome-clusters).
- `review/PROOF.md`: readable proof; `review/NOTATION.md`: notation.
- `review/verify_certificate.py`: a second check of the finite arithmetic, run with `python3 review/verify_certificate.py submission/Solution.lean` from this directory. The complete formal theorem is checked by Lean, not by this Python program.
- `trace/AI_TRAJECTORY.md`: timestamped, de-identified development and verification record.

This work addresses the exact model in [the problem proposal](https://github.com/OpenRSI-Foundation/physics-commons/issues/891).
