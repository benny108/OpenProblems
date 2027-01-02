"""Replay every retained witness on each hidden world."""
from schedule import F, product, policies, trim, mix, delays


def replay(arrivals,rows,B,D,tree):
    now = 0
    ready = list(arrivals)
    done = [0]*len(rows)
    lengths = [0]*len(rows)
    live, spills = set(),set()
    wins = 0
    while True:
        obs = tuple(-1 if done[i]==len(row) else 0 if now<ready[i]
                    else row[done[i]][0] for i,row in enumerate(rows))
        step = tree[obs]
        if step is None:
            assert now>=max(arrivals)+D or max(obs)==-1
            return len(spills),wins
        i,evict,tree = step
        if i is None:
            now += 1
            continue
        assert obs[i]>0 and set(evict)<=live-{i}
        spills.update(evict)
        live.difference_update(evict)
        if i not in live:
            now += lengths[i]
            live.add(i)
        d,z = rows[i][done[i]]
        now += d
        lengths[i] += d
        assert sum(lengths[j] for j in live)<=B
        ready[i] = now+z
        done[i] += 1
        if done[i]==len(rows[i]):
            wins += now<=arrivals[i]+D
            live.remove(i)


count = 0
for D, B, a in product(range(3,8),(2,3),(0,1)):
    worlds = [(p,(((1,z),(1,0)),((2,0),))) for z,p in delays(1,D+a)]
    args = ((0,a),worlds,B,2,D)
    f = policies(*args,c0=0)
    assert f.keys()==trim(policies(*args,c0=0,prune=False)).keys()
    for key,tree in f.items():
        pairs = [(p,replay((0,a),rows,B,D,tree)) for p,rows in worlds]
        assert tuple(sum(p*pair[i]/2 for p,pair in pairs) for i in (0,1))==key
        count += len(worlds)
    if (D,B,a)==(5,2,0):
        assert mix(f,F(1,8))[0]==F(41,48)
print(count,'world replays matched')
worlds = [(F(1,3),(((1,1),(1,0)),((2,0),),((1,0),))),
          (F(2,3),(((1,0),(1,0)),((1,3),(1,0)),((1,0),)))]
args = ((0,1,2),worlds,3,2,4)
f = policies(*args,c0=0)
assert f.keys()==trim(policies(*args,c0=0,prune=False)).keys()
for key,tree in f.items():
    pairs = [(p,replay(args[0],rows,3,4,tree)) for p,rows in worlds]
    assert tuple(sum(p*pair[i]/3 for p,pair in pairs) for i in (0,1))==key
print('three-session check passed',list(f))
