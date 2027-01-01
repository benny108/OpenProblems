from verify import levels
import gzip,json
from pathlib import Path
keys=[f'{n}-{r}-{i}' for n in range(1,14) for r in range(1,n+1) for q,i in levels(n,r) if q!=1 and 2*r!=n]
data={key:json.loads(Path(key+'.json').read_text()) for key in keys}
Path('cuts.json.gz').write_bytes(gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0))
