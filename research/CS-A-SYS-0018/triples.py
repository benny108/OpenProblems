"""Bin Huang, Codex assisted. Additional r=3 grid, exact verification only."""
from verify import verify, levels
from pathlib import Path
import json,gzip
data=json.loads(gzip.decompress(Path(__file__).with_name("triples.json.gz").read_bytes()))
cases=nodes=cuts=0
for n in range(15,36):
    for q,i in levels(n,3):
        if q==1:
            continue
        cert=data.pop(f"{n}-3-{i}")
        nodes+=verify(n,3,q,i,cert)
        cases+=1
        cuts+=len(cert)
    print(n,cases,nodes,cuts,flush=True)
assert not data
