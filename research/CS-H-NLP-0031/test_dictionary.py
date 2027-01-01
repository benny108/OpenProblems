from itertools import product
from dictionary import exact
from pairs import optimum,gain

def check(s,k):
    plan,n=exact(s,k)
    assert len(plan)<=k and gain(s,plan)==optimum(s,k), (s,k,plan)
    for a,b,c,t in plan:
        assert c not in s and len(t)<len(s)
        assert tuple(x for y in t for x in ((a,b) if y==c else (y,)))==s
        s=t
    return n

tests=0
for alphabet,limit in [(2,9),(3,6)]:
    for length in range(limit+1):
        for s in product(range(alphabet),repeat=length):
            for k in range(5):
                check(s,k)
                tests+=1
s=tuple(map(int,'0001100111'))
check(s,3)
print(tests,exact(s,3))
from dictionary import certified
count=closed=0
for s in product(range(2),repeat=9):
    for limit in (1,4,16):
        plan,n,upper=certified(s,3,limit)
        assert n<=limit and gain(s,plan)<=optimum(s,3)<=upper
        count+=1
        closed+=gain(s,plan)==upper
print('bounded cases, certified optimal:',count,closed)
