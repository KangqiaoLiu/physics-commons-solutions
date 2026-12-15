# Registered checker input

The official checker reads exactly one file, `submission/Solution.lean`. This public-materials draft does not redistribute that generated file because it embeds the necessary frozen definitions verbatim. An authorized reviewer can regenerate it in a private work directory using the authored sources shipped here:

```sh
CHECK_INPUT="$(mktemp -d)"
python3 reproduction/assemble_solution.py \
  --challenge /authorized/PC-002675/tests/verifier/lean/Challenge.lean \
  --output "$CHECK_INPUT/Solution.lean"
sha256sum "$CHECK_INPUT/Solution.lean"
python3 -I /authorized/PC-002675/tests/verifier/check.py "$CHECK_INPUT"
```

Run the checker in the matching environment described by the original task's Dockerfile (Lean 4.35.0, Mathlib/Physlib project). The assembler accepts only the authenticated original Challenge hash and independently asserts the locked generated hash. The exact input has **323,691 bytes** and SHA-256 `b14e4070242c3edab92f9986bcdb3a8ada29590a44ab87978826c59db158bc8d`. The original Challenge SHA-256 is `8e58831957343b342c1d80a559b42a03c4a3365f4138c051265f6f869ec9b3f7`. The original verifier SHA-256 is `b1e83eebc67ef707cc03d6ecec9285bf83b6794e8e0f8e6138e60380f856a893`.

A fresh regeneration from these public authored bytes and that authorized input was verified against the accepted complete program's SHA-256 and byte count; it was not an additional official replay. Do not commit generated Lean with the frozen prefix, the original problem package, the checker, credentials, or build artifacts to a public repository. If the intake requires direct access to the standalone input, use the organizer's authorized channel or obtain approval for their preferred reconstruction format before posting. The original checker itself is neither distributed here nor changed by this instructions file.

The mathematical submission is [proof.md](proof.md). The recorded verdict and full zero-length stderr are in the top level and `verification/`. The proof uses exactly the allowed axioms `propext`, `Classical.choice`, and `Quot.sound`.
