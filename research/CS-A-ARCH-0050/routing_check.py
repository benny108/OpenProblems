"""Independent checks for the six-command obstruction. Bin Huang, assisted by Codex."""
from six import deps
from unpack import reference
from itertools import product

# All essential pairs, obtained by flipping a single bit in the all-ones input.
pairs={(i,j) for i in range(16) for j in range(32)
       if (reference(65535)^reference(65535^(1<<i)))>>j&1}
assert pairs==set(deps)
assert {j//8 for i,j in pairs if (j-i)%8==0}==set(range(4))
assert len({(j-i)%8 for i,j in pairs})==8
assert len({j-i for i,j in pairs})==17

# Enumerate operation skeletons. Register states carry supersets of possible
# subset masks. A binary join can read both registers, even if semantically
# fewer operands are used. S means shift and J means either kind of join.
def skeleton(v=(frozenset([0]),frozenset()),steps="",shifts=0):
    if len(steps)==6:
        if shifts==3 and max(map(len,v))==8:
            yield steps
        return
    for d in range(2):
        def put(x):return (v[0],x) if d else (x,v[1])
        if shifts<3:
            for src in v:
                yield from skeleton(put(frozenset(s|(1<<shifts) for s in src)),
                                    steps+"S",shifts+1)
        if len(steps)-shifts<3:
            yield from skeleton(put(v[0]|v[1]),steps+"J",shifts)
assert set(skeleton())=={"SJSJSJ"}

tested=0
for shifts in product(range(8),repeat=3):
    masks={sum(d for k,d in enumerate(shifts) if s>>k&1)%8:s for s in range(8)}
    if len(masks)!=8:continue
    assert masks[0]==0
    for k in range(3):
        # For the last shuffle, no later shift occurs on either chosen path.
        # Residue zero must select the unshifted source in every byte.
        buckets=[set() for _ in range(4)]
        for i,j in pairs:
            mask=masks[(j-i)%8]
            if mask>>(k+1)==0:
                buckets[j//8].add((mask>>k)&1)
        assert all(0 in b for b in buckets)
        assert any(1 in b for b in buckets)
        tested+=1
assert tested==144
print("40 dependencies, unique saturated skeleton, 144 last-shuffle contradictions")
