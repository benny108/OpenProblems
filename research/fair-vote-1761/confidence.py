"""Batch-level simultaneous error moments for a fixed canonical vote matrix."""
from itertools import combinations
from math import log, sqrt
import numpy as np
from verify import lower, fair


def calibrate(votes, truth, labels, delta=.05):
    """votes[n,T], past truth[N,T], labels = count including OTHER.
    Identical vote patterns across batches after fixed relabeling.
    Returns H, lo, hi, estimates, radius, model/pair to row index.
    """
    v, y = np.asarray(votes), np.asarray(truth)
    if v.ndim != 2 or y.ndim != 2 or not v.size or not y.size or y.shape[1] != v.shape[1]:
        raise ValueError("need nonempty aligned matrices")
    if not 0 < delta < 1 or not isinstance(labels, int) or labels < 2:
        raise ValueError("invalid delta or label count")
    for a in (v, y):
        if a.dtype.kind not in 'iu' or a.min() < 0 or a.max() >= labels:
            raise ValueError("labels must be integer indices")
    n, T = v.shape
    err = v[:, :, None] != np.arange(labels)
    rows, seen, index = [], {}, {}
    for size in (1, 2):
        for key in combinations(range(n), size):
            row = np.all(err[list(key)], axis=0)
            code = row.tobytes()
            if code not in seen:
                seen[code] = len(rows)
                rows.append(row)
            index[key] = seen[code]
    H = np.asarray(rows, float).reshape(len(rows), -1) / T
    frequencies = np.array([np.bincount(col, minlength=labels) for col in y.T]) / len(y)
    means = H @ frequencies.ravel()
    r = sqrt(log(2*len(rows)/delta)/(2*len(y)))
    return H, np.maximum(0, means-r), np.minimum(1, means+r), means, r, index


def correlation(cal, i, j):
    """Pearson estimate and conservative interval. None if undefined/possibly undefined."""
    _, lo, hi, m, _, idx = cal
    a, b, c = idx[i,], idx[j,], idx[tuple(sorted((i, j)))]
    var = lambda x: x*(1-x)
    d = sqrt(max(0, var(m[a])*var(m[b])))
    point = (m[c]-m[a]*m[b])/d if d else None
    low = sqrt(np.prod([min(var(lo[k]), var(hi[k])) for k in (a,b)]))
    if low <= 0:
        return point, None
    high = sqrt(np.prod([var(np.clip(.5, lo[k], hi[k])) for k in (a,b)]))
    ratios = [num/den for num in (lo[c]-hi[a]*hi[b], hi[c]-lo[a]*lo[b])
              for den in (low, high)]
    return point, (max(-1., min(ratios)), min(1., max(ratios)))


def certify(votes, truth, labels, lottery, delta=.05):
    v = np.asarray(votes)
    H, lo, hi, *_ = calibrate(v, truth, labels, delta)
    T = v.shape[1]
    x = np.zeros((T, labels))
    total = 0.
    for f, w in lottery:
        f = np.asarray(f)
        if (f.shape != (T,) or f.dtype.kind not in 'iu' or f.min()<0 or f.max()>=labels
                or not np.isfinite(w) or w<0 or not fair(f, v)):
            raise ValueError("invalid or unfair lottery entry")
        x[np.arange(T), f] += w
        total += w
    if not np.isclose(total, 1, rtol=0, atol=1e-10):
        raise ValueError("weights must sum to one")
    x /= total
    b = np.array([np.bincount(col).argmax() for col in v.T])
    B = np.eye(labels)[b]
    return lower(x/T,H,lo,hi), lower((x-B)/T,H,lo,hi)


if __name__ == "__main__":
    v = np.array([[0]*5]*3 + [[1]*5]*2)
    # Synthetic frequency table. Within each batch the five truths coincide.
    y = np.repeat([0,1,2], [320,640,40])[:,None].repeat(5, axis=1)
    cal = calibrate(v,y,3)
    H, lo, hi, m, r, idx = cal
    assert len(H)==3 and np.allclose(m,[.68,.36,.04])
    assert abs(r-sqrt(log(120)/2000)) < 1e-12
    for i,j in combinations(range(5),2):
        point, interval = correlation(cal,i,j)
        assert interval[0]-1e-10 <= point <= interval[1]+1e-10
    assert correlation(calibrate(v,y[:1],3),0,3)[1] is None
    lottery = [([int(t in pair) for t in range(5)], .1)
               for pair in combinations(range(5),2)]
    A,G = certify(v,y,3,lottery)
    # Worst accuracy uses a=.32-r, b=.64; worst gain uses a=.32+r, b=.64-r.
    assert np.isclose(A,.448-.6*r) and np.isclose(G,.128-.8*r)
    print("radius",r,"accuracy",A,"gain",G,"correlation",correlation(cal,0,3))
    try:
        certify(v,y,3,[([0]*5,1)])
    except ValueError:
        pass
    else:
        raise AssertionError("unfair lottery accepted")
