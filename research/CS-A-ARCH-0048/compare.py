"""Check Lean DP against the Python exchange-based implementation."""
from itertools import product
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory
from fullcube import optimize

cases = list(product(range(1,6),range(1,6),range(1,4)))
code = Path(__file__).with_name('Frontier.lean').read_text()+'\nopen Frontier\n'
for b,n,p in cases:
    rows = optimize(b,n,p)
    def rat(x):
        return f'({x.numerator}/{x.denominator} : ℚ)'
    expected = ','.join(f'({rat(-r)},{rat(e)},{rat(d)})' for r,e,d in rows)
    code += f'''#eval let rows := ((dp (menus {b} {n} {p})).filter (fun x => x.labels == {2**b})).map (fun x => (x.span,x.peak,x.risk))
      let target : List (ℚ × ℚ × ℚ) := [{expected}]
      rows.all (fun x => target.contains x) && target.all (fun x => rows.contains x)
'''
with TemporaryDirectory() as tmp:
    path = Path(tmp)/'Compare.lean'
    path.write_text(code)
    out = check_output(['lean',str(path)],text=True).splitlines()
    assert out[1:]==['true']*len(cases),out[:8]
    print(out[0],len(cases),'frontiers matched')
