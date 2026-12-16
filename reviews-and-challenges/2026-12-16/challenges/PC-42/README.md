# PC-42 catalogue challenge

See the [problem](https://openrsi.foundation/openrsi-physics/#commons/p/PC-000042), the [scientific report](ANALYSIS.md), [source notes](SOURCES.md), and the [redacted research record](trace/).

## Reproduction


```sh
python3 -m pip install sympy==1.14.0
python3 -B evidence/geometry.py
python3 -B evidence/source_check.py
```


The second script checks the identities symbolically. The last script downloads two public Lean sources and verifies their hashes; it does not compile or run Lean.
