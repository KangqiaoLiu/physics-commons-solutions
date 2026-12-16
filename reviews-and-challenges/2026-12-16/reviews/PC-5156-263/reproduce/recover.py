"""Recover the exact public proof materials. Never runs downloaded code."""
from pathlib import Path
import hashlib, io, json, urllib.request, zipfile
from sys import argv
commit = "6f8d0c160cb65bc40c02903edf6c07f179f66dcd"
url = "https://codeload.github.com/wildfew/pc5156-floquet/zip/" + commit
expected = json.loads(Path(__file__).with_name('solution_sums.json').read_text())
dest = Path(argv[1])
dest.mkdir(parents=True, exist_ok=False)
with urllib.request.urlopen(url, timeout=60) as r:
    stream = r.read(16777216)
with zipfile.ZipFile(io.BytesIO(stream)) as z:
    for name, digest in expected.items():
        if name.startswith('/') or '..' in name or '\\' in name:
            raise ValueError(name)
        data=z.read('pc5156-floquet-'+commit+'/'+name)
        if hashlib.sha256(data).hexdigest()!=digest:
            raise ValueError('digest mismatch: '+name)
        f = dest / name
        f.parent.mkdir(parents=True,exist_ok=True)
        f.write_bytes(data)
print('SHA-256 verified public source files recovered:', len(expected))
