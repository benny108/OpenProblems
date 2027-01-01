"""Necessary routing test for six-command two-register unpack. Bin Huang, assisted by Codex."""
from itertools import product

# Pairs of essential input and output bits, independently of program.
deps=[(2*l+i,4*l+j) for l in range(8) for i,j in ((0,0),(1,0),(1,1),(0,2),(1,3))]

def routable(shifts,perm):
    # A shift followed by a binary join at each of the three stages.
    masks={sum(d for k,d in enumerate(shifts) if s>>k&1)%8:s for s in range(8)}
    if len(masks)!=8: return False
    rows=[(i,j,masks[(j-i)%8]) for i,j in deps]
    def visit(k,rows):
        if k<0:
            return all(i==j for i,j,_ in rows)
        delta=shifts[k]
        if not perm>>k&1:
            prev=[(i,j-delta*(s>>k&1),s) for i,j,s in rows]
            return all(0<=j<32 for _,j,_ in prev) and visit(k-1,prev)
        groups=[[] for _ in range(4)]
        for i,j,s in rows:
            groups[j//8].append((i,j%8,s))
        choices=[]
        for g in groups:
            if not g: continue
            if len({s>>k&1 for _,_,s in g})!=1: return False
            opts=[]
            for byte in range(4):
                prev=[(i,byte*8+t-delta*(s>>k&1),s) for i,t,s in g]
                if any(j<0 or j>=32 for _,j,_ in prev): continue
                if perm%(1<<k)==0 and any(
                    j-i!=sum(shifts[z] for z in range(k) if s>>z&1)
                    for i,j,s in prev): continue
                opts.append(prev)
            if not opts: return False
            choices.append(opts)
        return any(visit(k-1,[row for g in selection for row in g])
                   for selection in product(*choices))
    return visit(2,rows)

if __name__=='__main__':
    # Three distinct subset weights modulo 8 must generate eight residues.
    residues=[r for r in product(range(8),repeat=3) if len({
        sum(d for k,d in enumerate(r) if s>>k&1)%8 for s in range(8)})==8]
    print(len(residues),'residue triples')
    for p in range(1,7):
        n=0
        for r in residues:
            for ds in product(*[[d for d in range(-31,32) if d%8==u] for u in r]):
                if routable(ds,p):
                    if not n: print('example',p,ds)
                    n+=1
        print(p,n,flush=True)
