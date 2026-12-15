"""Follow the family in theorem_6_1.py whose W2 ratio grows, and fit exponents for Proposition 6.2."""
from insurance_solver import *
print("family q=delta^(1/6)/2 at critical loading, and same q at lambda=0")
for k in range(3,10):
    D=10.**-k; q=D**(1/6)/2
    a=solve(1.,1.,4/7,1-q,D,starts=3); b=solve(1.,1.,0.,1-q,D,starts=3)
    f=lambda r:'fail' if r is None else f"W2/pred={r['r2']:.3f} M/L={r['rM']:.3f} L^1.5/pred={r['L']**1.5/(r['L']**1.5+r['q']**.5*r['J']):.2f}"
    print(f"1e-{k} q={q:.4f}  crit: {f(a)}   lam0: {f(b)}",flush=True)
print("layers (lower slope 0), fixed interior switch: local exponent of sup W2 (claim 1/2), of slope mass (claim 1/3)")
prev=None
for k in (2,3,4,5,6):
    D=10.**-k; r=solve(0.,2.,1/8,m0+.2,D,starts=3)
    if r is None: print('fail'); continue
    if prev: print(f"1e-{k}: W2 exp {np.log10(prev['W2']/r['W2']):.3f}  M exp {np.log10(prev['M']/r['M']):.3f}",flush=True)
    prev=r
