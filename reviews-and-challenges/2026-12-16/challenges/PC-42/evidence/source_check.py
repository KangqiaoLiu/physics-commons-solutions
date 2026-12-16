"""Check byte identity of the two public Lean sources. Never import or execute them."""
from hashlib import sha256
from pathlib import Path
from sys import argv
from urllib.request import urlopen

sources = [
 ("156", "youn34756-ship-it/PC-42/160ca14faa09bd5b934fdab8b155b1d8561168d7",
  "e7fc722179e22c7c8e09c6cf79661a90d0847c5ccf7738e9faa83089f6b90e17"),
 ("717", "JHollenb/physics-commons-results/ab33d6b0a65c10db17970bd16b1ce5935db49158/PC-42",
  "13eb2ad3b76992999495fbacf62f0efd0cffdfbb273c4a7988684b994e69a43d")]
if len(argv)>2:
    raise SystemExit("usage: source_check.py [existing_source_directory]")
for n, loc, expected in sources:
    if len(argv)==2:
        data = (Path(argv[1])/(n+".lean")).read_bytes()
    else:
        url = "https://raw.githubusercontent.com/"+loc+"/submission/Solution.lean"
        with urlopen(url,timeout=40) as response:
            data = response.read()
    digest = sha256(data).hexdigest()
    if digest != expected:
        raise SystemExit("Source digest differs for #"+n)
    print("#"+n,digest,"PASS")
    lines=data.decode().splitlines()
    for k in ("structure LorentzMetric","def DiffeomorphEquivalent","def HasAsymptoticallyFlatEnd","def Rich"):
        print(next(i for i,l in enumerate(lines,1) if l.startswith(k)),k)
