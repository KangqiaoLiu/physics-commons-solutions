# Evidence and provenance

**Candidate freeze (UTC):** 2026-12-15T15:33:47Z. The reviewed final standalone source has 1,651,017 bytes and SHA-256 `438d6f8d9f1e6c6da262ffc5b340c278caea5ad5ca04c40074aa4cd6eb65bd02`. The first freeze is retained in the development record.

The component evidence below is distinct from a comparison against the original verifier:
1. 35 source-hashed sphere and arithmetic modules, checked in dependency order; the sphere-only single file passed at 2026-12-15T14:28:43Z. Its endpoint is an implication from the planar minorant theorem.
2. 111 source-hashed modules proving the required planar statement, including the integer certificates and their analytic interpretation.
3. A direct test of the connection between the planar signature, its definitions and the sphere theorem. Both endpoint dependencies were inspected for the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The comparison has to use the assembled source identified by the digest above.

## Original checker

The unmodified verifier used Lean 4.35.0 and its original pins and accepted the exact registered theorem at L4, score 1/1, using the verifier's supported 3,600 s first-check bound (not its default 1,800 s setting). The run started 2026-12-15T21:28:03Z and finished 2026-12-15T22:20:41Z; its reported comparator time was 3157 s. See [JSON stdout](check_output_extended.txt), [raw checker output](trace/OFFICIAL_REPLAY.log), [phase observations](trace/OFFICIAL_PHASES.log), [receipt](trace/OFFICIAL_RUN_RECEIPT.json), [independent review](trace/ROTATED_REVIEW.md), and [source references](SOURCES.md).

Reproduce this by pointing the supplied, unmodified registered verifier at the archive's `submission` directory in the pinned environment. This package does not include the restricted verifier distribution.

The uninterrupted comparator took 3,157 seconds, longer than the standard combined 1,800-second deadline. The reported `level: "A"` belongs to the verifier JSON; neither a community grade nor an official submission outcome is reported.

## Development record

The researcher specified scope, fidelity, backup and independent review. AI contributors developed the sphere and arithmetic proofs and a compact implementation of the published planar theorem in separate branches. A separate reviewer checked the correspondence of the sphere implication to the target. The entries below identify substantive methods, failed approaches, repairs, evidence, and the limits of recoverable history.

- [Sphere and arithmetic](trace/SPHERE_TRAJECTORY.md)
- [Planar analytic and numerical proof](trace/WITNESS_TRAJECTORY.md)
- [Sphere proof: compiler excerpts](trace/EVIDENCE.md)
- [Planar proof: compiler excerpts](trace/PLANAR_EVIDENCE.md)
- [Machine-readable compiler events, including failures](trace/REDACTED_COMPILE_EVENTS.jsonl)
- [Component source and receipt hashes](trace/COMPONENTS.json)

The JSONL and component index identify records in the private development archive. Development modules and raw console logs are not runtime dependencies. Composite timing fields refer to the individual invocations and can include waits. The original task distribution, credentials, unrelated messages, local host paths, and private transcripts are omitted.

## Independent arithmetic check

The [integer interval script](trace/audit_matrix.py) reads the tables straight from the single Lean source. It recomputes the residual column bounds and the enclosures of the right-hand sides, solution arrays and physical coefficients. The [recorded output](trace/matrix_replay.txt) contains the SHA-256 of the whole input file on the line labeled `witness sha256`. This calculation checks the numerical data independently of Lean; the Lean argument also proves that they enclose the underlying analytic quantities.

~~~sh
python3 -B trace/audit_matrix.py submission/Solution.lean
~~~
