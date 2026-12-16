# PC-852 · A 36-input obstruction for the lossy singlet

**Result:** the unrestricted one-perfect-detector threshold is strictly below
**0.623723878097**. This is a partial result. The equal-efficiency threshold is
not improved here.

Run from this directory:

```sh
python3 -B verify.py
```

Python 3.9+ suffices. No packages, network, search software or stored search
tree are needed. When `c++` is available, the verifier compiles its embedded
C++17 integer recursion in a temporary directory. It cross-checks the last
seven suffixes with Python. Use `python3 -B verify.py --pure` to force the
standard-library implementation, which is substantially slower. The last
output line is the verdict; an exception or nonzero exit is not a pass.

- `report.md`: statement, derivation, search method and proof of the recursion.
- `certificate.json`: complete integer functional, rational unit vectors,
  deterministic witness and proposed signed permutations.
- `verify.py`: independent verification starting from that data only.
- `replay_output.txt`: unedited verifier stdout from the accelerated path.
- `issue_draft.md`: local draft, not a publication record.
- `SHA256SUMS`: checksums of every other file in this directory.

This problem has no registered checker according to the proposal and issue
discussion. Here `independent` refers to recomputation separate from numerical
discovery, not to approval by a third party.
