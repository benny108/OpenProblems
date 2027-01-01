"""Planar MaxSim, Bin Huang (@benny108), assisted by OpenAI Codex."""
from fractions import Fraction as F


def depth(m, epsilon):
    eps = F(epsilon)
    if eps <= 0 or not isinstance(m, int) or m <= 0:
        raise ValueError("Positive length and tolerance required")
    d = 0
    while eps < m:
        eps *= 2
        d += 1
    return d


def tokens(rows):
    points = [(F(x), F(y)) for x,y in rows]
    if not points or any(x*x+y*y > 1 for x,y in points):
        raise ValueError("Expected nonempty list in the planar unit ball")
    return points


def query(rows, epsilon):
    points = tokens(rows)
    levels = depth(len(points), epsilon)
    out = {}
    def add(key, value):
        if value:
            out[key] = out.get(key, 0) + value
    for x,y in points:
        axis = int(abs(y) > abs(x))
        a,b = (y,x) if axis else (x,y)
        r = abs(a)
        if not r:
            continue
        side = (axis, 1 if a > 0 else -1)
        t = (b/r+1)/2
        add((side, -1, 0), r*(1-t))
        add((side, -1, 1), r*t)
        for level in range(levels):
            i = int(t)
            u = t-i
            if not u:
                break
            add((side, level, i), 2*r*min(u,1-u))
            t *= 2
    return out


def document(rows, levels):
    points = tokens(rows)
    if not isinstance(levels,int) or levels < 0:
        raise ValueError("Expected a nonnegative depth")
    out = {}
    for axis in (0,1):
        for sign in (-1,1):
            side = (axis, sign)
            def support(t):
                return max(sign*p[axis]+t*p[1-axis] for p in points)
            left, right = support(-1), support(1)
            if left:
                out[side,-1,0] = left
            if right:
                out[side,-1,1] = right
            stack = [(0,0,F(-1),F(1),left,right)]
            while stack:
                level,i,b,c,l,r = stack.pop()
                if level >= levels:
                    continue
                mid = (b+c)/2
                m = support(mid)
                delta = m-(l+r)/2
                if not delta:  # equality for a convex function implies affine on [b,c]
                    continue
                out[side,level,i] = delta
                stack.extend([(level+1,2*i,b,mid,l,m),(level+1,2*i+1,mid,c,m,r)])
    return out


def dot(q,d):
    return sum((v*d.get(k,0) for k,v in q.items()), F(0))
