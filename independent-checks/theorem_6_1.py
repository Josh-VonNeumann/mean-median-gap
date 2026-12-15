"""Run insurance_solver.py over loadings, ceilings and tolerances for Theorem 6.1."""
import numpy as np
from insurance_solver import *
A,H=1.,1.; rows=[]
for e in (2,3,4,5):
    D=10.**-e; D=min(D,1/64)
    cs=set(); thr=lambda t:1/(2*Gam(t,A,H))
    R=D**(1/3)
    for w in (D,D**(2/3),D**.5,R,.125,.3):
        if w>=.5: continue
        tb=m0+w
        for lam in (0,thr(tb)*(1-R),thr(tb),thr(m0+w/2),2.,2*(1+D**.5),2*(1+D**.25),4.,1/R): cs.add((lam,tb))
    for q in (0.,D**.5,R,2*R,D**(1/6)/2):
        if q>=.5: continue
        tb=1-q
        for lam in (0,4/7,thr(tb)*(1-R),thr(tb)*(1-D**.5),thr(tb),thr(max(m0,tb-R)),thr(max(m0,tb-D**.5))): cs.add((lam,tb))
    out=[]
    for lam,tb in sorted(cs):
        r=solve(A,H,lam,tb,D,starts=2)
        if r is None: print('fail',e,lam,tb); continue
        out.append((r['rM'],r['r2'],lam,tb))
    o=np.array(out); i,j=o[:,1].argmin(),o[:,1].argmax()
    print(f"delta=1e-{e} cases={len(o)}  M/L: {o[:,0].min():.3f}..{o[:,0].max():.3f}   W2/pred: {o[:,1].min():.3f} (lam={o[i,2]:.3f},taubar={o[i,3]:.4f}) .. {o[:,1].max():.3f} (lam={o[j,2]:.3f},taubar={o[j,3]:.4f})",flush=True)
