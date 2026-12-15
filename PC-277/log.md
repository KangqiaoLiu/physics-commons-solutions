# Verification record

The centered standalone source has 1,654,813 bytes and SHA-256
`14044ad67c0ec8f44fa46a3bbfc9e26fba07ef1e40442b358d53b0077b470e12`. Its original definitions and both benchmark
declarations match the authenticated task.

The earlier source `27be0494f0505261b6396ec78e94e314d633109589674784d3a34d51f7b171bc` passed direct Lean 4.35.0
compilation on both targets, with only the standard axioms. Its separate
original-verifier replay reached the 1800-second default time limit.
This result is retained in [the earlier checker output](trace/previous_v2_check_output.txt).

The centered scalar proof retains the earlier 495 edge comparisons in
dimensions 3–32 and covers all remaining dimensions with a uniform
Bernstein comparison. The complete Bell and rigidity proofs remain
unchanged. An independent source audit matched the original interfaces
and checked the changed scalar certificate.

## Original verifier

The unchanged original verifier ran locally in a fresh offline environment from 2026-12-15T17:31:31Z to 2026-12-15T17:58:26Z, using its default limits. It returned exit code 0 and verified both registered targets, score 2/2 at L4. The exact verdict is in [check_output.txt](check_output.txt); this is the local invocation of the official checker, while the submission service makes its own decision.
