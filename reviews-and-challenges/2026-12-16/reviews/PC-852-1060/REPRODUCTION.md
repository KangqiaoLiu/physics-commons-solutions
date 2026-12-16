# Reproduction

Python 3.11+ with its standard library and a C++17 compiler named c++ on PATH. Tested on Linux using Python 3.12.16 and GCC 14.2.0. Keep assertions enabled. No network or prior build needed.

~~~sh
(cd src && sha256sum -c SHA256SUMS)
(cd src && python3 -I -B verify.py)
python3 -I -B local.py
python3 -I -B labels.py
python3 -I -B quantum.py
python3 -I -B gram_audit.py src/certificate.json
~~~

The first replay compiles the contributor's embedded C++ and also checks a small suffix subset in Python. The separate local.py compiles local.cpp in a temporary directory. Both searches may take minutes and compile for the machine running the test. Compare their outputs to rerun_explicit.txt and local.txt; labels.txt, quantum.txt and gram_audit.txt are the remaining outputs. The threshold and local score must be read from the numeric lines: the upstream script hard-codes a looser final pass cutoff.


The files listed in src/SHA256SUMS are selected byte-identical files from the pinned repository, not a copy of its full directory. The upstream draft issue mentioned in its README is not required for replay.
