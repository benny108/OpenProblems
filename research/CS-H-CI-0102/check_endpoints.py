"""Algebra for Appendix T. Run with Python 3 and SymPy 1.14.0."""
from itertools import product
from sympy import Poly, Rational as R, S, cancel, expand, prod, symbols

if not __debug__:
    raise RuntimeError("Enable assertions.")

def eq(a, b):
    assert cancel(a-b) == 0, (a, b)

def probability(z, means):
    return prod((1+v*w)*R(1, 2) for v, w in zip(z, means))

def cell(z):
    left, right = z[0] != z[1], z[2] != z[3]
    if left or right:
        return {(False, True): 1, (True, False): 2, (True, True): 3}[left, right]
    return 0 if z[0] == z[2] else 4

def dot(v, w):
    return expand(sum(a*b for a, b in zip(v, w)))

def null(t):
    return [t/4, (1-t)/2, t/2, (1-t)/2, t/4]

half = R(1, 2)
d, u, t = symbols("d u t")
m = symbols("m0:4")
p = (1+u**2)/2
x, y, h = m[0]*m[1], m[2]*m[3], (m[0]+m[1])*(m[2]+m[3])
size = [S.Zero, p/4, R(1, 4), half, half+p/4, R(3, 4), S.One]
rules = [(0,0,0,0,0), (1,0,0,0,0), (1,half,0,0,0), (1,1,half,0,0),
         (1,1,1,0,0), (1,1,1,half,0), (1,1,1,1,1)]
masses = [S.Zero]*5
patterns = list(product([-1, 1], repeat=4))
for z in patterns:
    masses[cell(z)] += probability(z, m)
counts = [sum(cell(z)==i for z in patterns) for i in range(5)]
alt = [(1+6*d**2+d**4)/8, (1-d**4)/4, (1-d**4)/4,
       (1-d**2)**2/4, (1-d**2)**2/8]
for z in patterns:
    i = cell(z)
    eq((probability(z, [d]*4)+probability(z, [-d]*4))*counts[i]/2, alt[i])
    eq((probability(z, [0,0,u,u])+probability(z, [0,0,-u,-u]))*counts[i]/2, null(p)[i])
for a,b in zip(masses, null((1+y)/2)):
    eq(a.subs({m[0]:0,m[1]:0}), b)

# Each derivative is multi-affine on the cube. Its minimum is at a vertex.
expect = [dot(r, masses) for r in rules]
for i, target in [(2,(1+x)/4+h/8), (3,half+h/8+x*(1-y)/4), (5,R(3,4)+h/8-x*y/4)]:
    eq(expect[i], target)
for i,r in enumerate(rules):
    eq(dot(r,null(p)), size[i])
    assert dot(r,null(t)).diff(t) >= 0
    assert all(a<=b for a,b in zip(r,rules[min(i+1,6)]))
    assert all(k<=1 for k in Poly(expect[i],*m).degree_list())
    for v in m:
        for corner in product([0,1], repeat=4):
            assert expect[i].diff(v).subs(dict(zip(m,corner))) >= 0

# Set d = X/(1+X), 2t-1 = d^2 Y/(1+Y). Positive coefficients
# certify the ratio order for X,Y >= 0, also on the boundary by continuity.
X,Y = symbols("X Y")
def nonnegative(expr):
    num,den=cancel(expr).as_numer_denom()
    assert all(k>=0 for k in Poly(num,X,Y).coeffs())
    assert all(k>0 for k in Poly(den,X,Y).coeffs())

def ordered(expr):
    nonnegative(expr.subs(t,(1+d**2*Y/(1+Y))/2).subs(d,X/(1+X)))

lr = [q/r for q,r in zip(alt,null(t))]
for i in range(4):
    ordered(lr[i]-lr[i+1])
for i in [0,2,3,4]:
    ordered((lr[i]-1)*(1 if i==0 else -1))
eq(alt[1]-null(p)[1],(u**2-d**4)/4)
# For every segment both ends must be NP tests for the same simple null.
power=[dot(r,alt) for r in rules]
for i, (law,pivot) in enumerate([(p,0),(p,1),(half,1),(p,2),(p,3),(half,3)]):
    for j in (i,i+1):
        eq(dot(rules[j],null(law)),size[j])
        for k,v in enumerate(rules[j]):
            if (k<pivot and v<1) or (k>pivot and v>0):
                eq(lr[k].subs(t,law),lr[pivot].subs(t,law))
    eq(power[i+1]-power[i],lr[pivot].subs(t,law)*(size[i+1]-size[i]))
eq(power[1]-size[1],(6*d**2+d**4-u**2)/8)
eq(power[2]-size[2],3*d**2/4)
eq(lr[1].subs(t,p)-(1-d**4),u**2*(1-d**4)/(1-u**2))
print("Four signs: cell probabilities, monotonicity, six NP segments and gain identities verified.")

def triple(means):
    v=[S.Zero]*3
    for a,b,c in product([-1,1],repeat=3):
        i=1 if b!=c else (0 if a==b else 2)
        v[i]+=probability((a,b,c),means)
    return v
for par,target in [((0,half,half),(5,6,5)),((half,half,half),(7,6,3)),
                   ((0,half,-half),(3,10,3)),((0,0,0),(4,8,4))]:
    assert [16*v for v in triple(par)]==list(target)
level=R(1,20)/half**4
eq(1-(1-level)*R(3,5), R(88,100))
eq(R(7,16)+(level-R(1,4))*R(3,4),R(85,100))
value=S.Zero
for z in product([-1,1],repeat=3):
    test=level+R(1,10)*z[0]*(z[1]+z[2])
    assert 0<=test<=1
    value+=probability(z,m[:3])*test
eq(value,level+R(1,10)*m[0]*(m[1]+m[2]))
eq(value.subs({v:half for v in m[:3]}),R(85,100))
print("Three signs and the 5% example: exact probabilities verified.")
