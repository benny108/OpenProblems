"""Check the executable Lean search against physical-copy assignment.
Bin Huang (@benny108), assisted by OpenAI Codex.
"""
from escape import oracle,solve
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import check_output

paths = list(product(range(3),repeat=2))
tests = []
for a,b in product(paths,repeat=2):
    for c in ((0,1),(1,2),(2,0)):
        for groups in (((a,b),(c,)),((a,),(b,),(c,))):
            for cap in product(range(3),repeat=3):
                if sum(cap)>4:
                    continue
                native = dict(enumerate(cap))
                answer = oracle(groups,0,native)
                assert (solve(groups,native)[0]==0)==answer
                tests.append((groups,cap,answer))


src = Path(__file__).with_name('Search.lean').read_text().split('#print')[0]
src += '''
open Escape
def pairs : List (List Nat) := [0,1,2].flatMap fun x => [0,1,2].map fun y => [x,y]
def caps : List (List Nat) := [0,1,2].flatMap fun x => [0,1,2].flatMap fun y =>
  [0,1,2].filterMap fun z => if x+y+z ≤ 4 then
    some (List.replicate x 0 ++ List.replicate y 1 ++ List.replicate z 2) else none
#eval (pairs.flatMap fun a => pairs.flatMap fun b => [[0,1],[1,2],[2,0]].flatMap fun c =>
  [[[a,b],[c]],[[a],[b],[c]]].flatMap fun g => caps.map fun cap =>
    if search cap.length g cap then "1" else "0").foldl (· ++ ·) ""
'''
with TemporaryDirectory() as tmp:
    p = Path(tmp)/'Run.lean'
    p.write_text(src)
    actual = check_output(['lean',str(p)],text=True).strip().strip('"')
    assert actual==''.join(str(int(h)) for _,_,h in tests)
    print(len(tests),'exact budget decisions matched')
