# PC-282 catalogue challenge

See the [problem](https://openrsi.foundation/openrsi-physics/#commons/p/PC-000282), the [scientific report](ANALYSIS.md), [source notes](source/REFERENCES.md), and the [redacted research record](trace/).

## Reproduction


```sh
python3 -B evidence/verify.py
python3 -B second_lane_check/independent_verify.py independent_replay/REPLAY.log
python3 -B second_lane_check/two_bits.py
```


The first two commands verify distinct exact positive decompositions of all 64 cells using only the Python standard library. The optional support-search replay is documented in [independent_replay](independent_replay/README.md).
