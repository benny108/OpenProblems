"""Independent permutation oracle. Bin Huang, OpenAI Codex assisted."""
from itertools import permutations,product
from random import Random
from crash import solve,verify


def oracle(n,loss):
    def cost(order):
        # Rebuild each suffix directly, without solver transitions.
        return max(loss(sum(2**i for i in order[j:])) for j in range(n+1))
    return min(map(cost,permutations(range(n))))


def trial(n,values):
    loss = values.__getitem__
    result = solve(n,loss)
    assert result[0]==oracle(n,loss) and verify(n,loss,result)
    assert not verify(n,loss,(result[0]-1,*result[1:]))


rng = Random(649)
for n in range(4):
    for vals in product(range(2),repeat=2**n):
        trial(n,vals)
for n in range(4,8):
    for _ in range(12):
        trial(n,[rng.randrange(-10,11) for _ in range(2**n)])
# Greedy's cheapest first move leaves mask 3, whose two children are expensive.
loss = [0,9,9,0,1,1,2,0].__getitem__
assert solve(3,loss)[0]==1
assert not verify(3,loss,(1,(1,0,2),frozenset()))
print('278 binary and 48 signed cases matched. Greedy trap passed.')
