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
 tables=[]
 for col in zip(*rows):
  tables.append({v:(sum(1<<i for i,c in enumerate(col) if c>=v),
                    sum(1<<i for i,c in enumerate(col) if c<=v),
                    sum(1<<i for i,c in enumerate(col) if c<=-v)) for v in set(col)})
 for row in rows:
  a=b=c=(1<<N)-1
  for v,table in zip(row,tables):
   l,h,z=table[v]
   a&=l;b&=h;c&=z
  ge.append(a);le.append(b);ban.append(c)
 pop=getattr(int,'bit_count',lambda x:bin(x).count('1'))
 order=sorted(((pop(ge[i])*pop(le[i]),-i,1<<i) for i in range(N)),reverse=True)
 def pivot(avail):
  top=-1;ans=N
  for bound,neg,bit in order:
   if bound<top:break
   if avail&bit:
    j=-neg
    score=pop(ge[j]&avail)*pop(le[j]&avail)
    if score>top or (score==top and j<ans):
     top,ans=score,j
  return ans
 count=[0,0]
 cert={}
 failed=set()
 def cut(win):
  if win in failed:return False
  if win in cert:return True
  ids=[i for i in bits(win) if le[i]&win==1<<i]
  if len(ids)<2:return False
  mat=np.array([rows[i] for i in ids]).T
  res=linprog(np.zeros(len(ids)),A_ub=mat,b_ub=np.zeros(n),A_eq=np.ones((1,len(ids))),b_eq=[1],method="highs")
  if not res.success:
   failed.add(win);return False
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
   count[1]+=1
   return
  i=pivot(avail)
  go(win|ge[i],avail&~(ge[i]|ban[i]))
  go(win,avail&~le[i])
 go(0,(1<<N)-1)
 print(n,r,q,target,count,len(cert),flush=True)
 json.dump(cert,open(f"{n}-{r}-{target}.json","w"))
if __name__=='__main__':
 n=int(sys.argv[1])
 for r in sorted(range(1,n),key=lambda a:a!=5):
  for q,target in cases(n,r):
   if q!=1 and 2*r!=n:check(n,r,q,target)
