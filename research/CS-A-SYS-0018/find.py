from fractions import Fraction as F
from math import comb
from itertools import combinations
import sys,json,math
from scipy.optimize import linprog
import numpy as np
def cases(n,r):
 best=0
 for a in sorted({F(j,k) for k in range(1,n+1) for j in range(1,min(k,r)+1) if n*j>=r*k},reverse=True):
  v=max(sum(comb(k,i)*comb(n-k,r-i) for i in range(r+1) if i>=k*a) for k in range(1,n+1))
  if v>best:
   yield a,best+1
   best=v
def bits(x):
 while x:
  a=x&-x
  yield a.bit_length()-1
  x-=a
def check(n,r,q,target):
 rows=[tuple(q.denominator*sum(i<j for i in a)-q.numerator*j for j in range(1,n+1)) for a in combinations(range(n),r)]
 rows=[a for a in rows if max(a)>0]
 N=len(rows)
 ge=[];le=[];ban=[]
 for a in rows:
  ge.append(sum(1<<j for j,b in enumerate(rows) if all(x<=y for x,y in zip(a,b))))
  le.append(sum(1<<j for j,b in enumerate(rows) if all(x>=y for x,y in zip(a,b))))
  ban.append(sum(1<<j for j,b in enumerate(rows) if all(x+y<=0 for x,y in zip(a,b))))
 count=[0,0]
 cert={}
 def cut(win):
  if win in cert:return True
  ids=[i for i in bits(win) if le[i]&win==1<<i]
  if len(ids)<2:return False
  mat=np.array([rows[i] for i in ids]).T
  res=linprog(np.zeros(len(ids)),A_ub=mat,b_ub=np.zeros(n),A_eq=np.ones((1,len(ids))),b_eq=[1],method="highs")
  if not res.success:return False
  coeff=[F(float(x)).limit_denominator(1000000) for x in res.x]
  den=1
  for x in coeff:den=math.lcm(den,x.denominator)
  z=[(i,int(x*den)) for i,x in zip(ids,coeff) if x>0]
  assert z and all(sum(a*rows[i][j] for i,a in z)<=0 for j in range(n))
  cert[win]=z
  return True
 def go(win,avail):
  count[0]+=1
  need=target-bin(win).count('1')
  if bin(avail).count('1')<need:return
  if win and cut(win):return
  if need<=0:
   print("UNRESOLVED",n,r,q,win,flush=True)
   raise ValueError
  i=max(bits(avail),key=lambda j:bin(ge[j]&avail).count('1')*bin(le[j]&avail).count('1'))
  go(win|ge[i],avail&~(ge[i]|ban[i]))
  go(win,avail&~le[i])
 go(0,(1<<N)-1)
 print(n,r,q,target,count,len(cert),flush=True)
 json.dump(cert,open(f"{n}-{r}-{target}.json","w"))
if __name__=='__main__':
 n=int(sys.argv[1])
 for r in range(1,n):
  for q,target in cases(n,r):
   if q!=1 and 2*r!=n:check(n,r,q,target)
