#!/usr/bin/env python3
"""Optional: fetch the public record; verify the exact snapshot before extraction."""
import hashlib, json, urllib.request, sys
url = ("https://raw.githubusercontent.com/OpenRSI-Foundation/openrsi-physics/"
       "0b07f11fc0d78fce32d67dea256a6d49658694c4/data/commons_founding.json")
digest="ce5c0fc28f060c0ae01a6046f3949e444d0a174fa2c595e1e68a49c8590482b7"
if len(sys.argv)==2:
    raw=open(sys.argv[1],'rb').read()
else:
    with urllib.request.urlopen(url,timeout=90) as r:
        raw=r.read()
if hashlib.sha256(raw).hexdigest()!=digest:
    raise ValueError("unexpected catalogue bytes")
entry,=[p for p in json.loads(raw)["problems"] if p["id"]=="PC-000282"]
print(json.dumps(entry,ensure_ascii=False,indent=2))
