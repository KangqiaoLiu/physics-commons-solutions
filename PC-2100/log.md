# Research and verification record, 7 December 2026

The official founding-catalogue entry for PC-2100 was retrieved through the OpenRSI public repository. Its general regular-connectivity question explicitly permits conditional probabilities over gate schedules. The scoped Lean milestone concerns the deterministic square-torus matching cycle. The original paper was opened and Definition 5, Theorem 1 and Conjecture 1 were checked directly. A targeted literature search did not locate an equivalent refutation; the later state-design theorem of Heinrich et al. was also opened.

The analytic construction uses independent fair choices between the two perfect matchings of an even nearest-neighbor ring. The event with no matching changes gives an exact lower bound. The number of alternating layers remaining after combining consecutive identical matchings has a binomial distribution. The first and second alternating-layer collision probabilities were obtained from the two-copy Haar average; the ratio of the second to the first decays exponentially with system size. Nonnegative swap-string coefficients establish monotonicity, and the published alternating-ring bound controls schedules with sufficiently many changes. These facts give the sharp bounded-offset crossover. The lower bound was checked for partial layers as well.

Executed `python verify.py` in this directory. The run produced 234 assertion groups and saved exact collision fractions for the specified finite rings and depths. It also independently enumerated matching histories for small rings to check the binomial reduction. The output is in `verification_output.txt`.

The written proof establishes the asymptotic statement; the finite-size checks are supplementary. The official Lean checker has not been run. This file is a summary of actual research actions, not a raw AI session export. No public materials have been posted.

## Final preparation, 7 December 2026

A separate AI review supplied by the contributor checked the written proof against the original references and reported successful independent execution of all 234 assertion groups. The final preparation retained the original verifier and extended the architecture definition to odd system sizes and the two-site case. The proof now explicitly identifies the independent complete layer within the next $n$ gates and relates the two conventions for the collision probability in the state-design theorem.

The official solution form, contribution instructions and PC-2100 index entry were consulted. The published bibliographic details for both cited papers and the state-design theorem in arXiv:2510.23719v2 were checked. The original PRX Quantum full-text PDF could not be retrieved again in this preparation session; its theorem statements were checked in the preceding research and separate review. The submission is classified as a negative result. The official checker package was not available for this run, and no official verdict is reported.

Commands executed from this directory:

```sh
python3 verify.py > verification_output.txt
python3 verify_connectivity.py > connectivity_output.txt
```

The original verifier reproduced 234 exact assertion groups. The supplementary verifier completed 17,652 cut/prefix checks across system sizes 2 through 10 and 567 exact assertions concerning finite and incomplete layers. The supplied redacted chat excerpt is included as `ai_trajectory.md`; it contains selected summarized progress updates rather than a complete raw tool-call export.
