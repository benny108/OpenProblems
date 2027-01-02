from verify import verify
from math import comb
from fractions import Fraction
from pathlib import Path
import gzip,json,sys
spec=[(10,3,2),(13,3,3),(17,3,4),(20,3,5),(24,3,6),(27,3,7),(31,3,8),(13,4,2),(17,4,3)]
file=Path(__file__).with_name('bases.json.gz')
generate=sys.argv[1:]==['--generate']
if generate:
 import find
 data={}
else:
 data=json.loads(gzip.decompress(file.read_bytes()))
seen=set()
for n,R,k in spec:
 assert k<=n and R*(k+1)<=n+1
 for r in range(1,R+1):
  q=Fraction(1,k+1)
  t=comb(n,r)-comb(n-k,r)+1
  key=f'{n}-{r}-{k}'
  if key in seen:continue
  seen.add(key)
  if generate:
   find.check(n,r,q,t)
   data[key]={hex(int(w)):z for w,z in json.loads(Path(f'{n}-{r}-{t}.json').read_text()).items()}
  print(key,verify(n,r,q,t,data[key]),len(data[key]),flush=True)
assert seen==set(data)
if generate:file.write_bytes(gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0))
