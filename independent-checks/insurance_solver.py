"""Independent adversarial test of Theorem 6.1 and Proposition 6.2 (not from the paper's code).
Reflected ranks, split m0=1/2. Slopes piecewise constant on a mesh refined at 0, tau, 1.
F = ghat - G_tau. W2^2 = F'KF exactly. Feasible set is convex, so:
  - slope mass M=int|F| is LINEAR (sign pattern known) -> global maximum on the mesh
  - W2 is a convex maximisation -> sequential linearisation from several starts (lower bound on the sup)
"""
import sys, numpy as np, cvxpy as cp, warnings
warnings.filterwarnings("ignore")
m0=.5
def mesh(tau,scale,extra=()):
    r=np.geomspace(min(scale,.1)*1e-2,.5,26)
    p=np.concatenate([[0,m0,tau,1],r,1-r,tau+r,tau-r,m0+r[::3],m0-r[::3],np.linspace(0,1,21),np.array(extra)])
    p=np.unique(np.clip(p,0,1)); keep=[0.]
    fixed={0.,m0,tau,1.}
    for x in p[1:]:
        if x in fixed:
            while len(keep)>1 and keep[-1] not in fixed and x-keep[-1]<1e-9: keep.pop()
            if x>keep[-1]: keep.append(x)
        elif x-keep[-1]>1e-9: keep.append(x)
    return np.array(keep)
def ops(p):
    a,b=p[:-1],p[1:]; d=b-a
    t1=d*(a+b)/2; u1=d-t1
    K=np.triu(np.outer(t1,u1),1); K=K+K.T
    K[np.diag_indices(len(d))]=a*d**2+d**3/3-t1**2
    c=np.where(b<=m0+1e-15,-t1,u1)
    return d,K,c
def Gam(tau,A,H):   # Gamma(tau) for ahat=A, bhat=A+H constants
    return A*tau/2+H*(tau**2-m0**2)/2
def solve(A,H,lam,taubar,delta,starts=4,rng=np.random.default_rng(0)):
    lo,hi=m0,1.
    if lam==0 or 2*lam*Gam(1,A,H)<=1: tl=1.
    elif 2*lam*Gam(m0,A,H)>=1: tl=m0
    else:
        for _ in range(200):
            mid=(lo+hi)/2
            if 2*lam*Gam(mid,A,H)<1: lo=mid
            else: hi=mid
        tl=(lo+hi)/2
    tau=min(taubar,tl); 
    q=1-tau; w=taubar-m0; rho=delta/(1+lam); eps=abs(1-2*lam*Gam(tau,A,H))/(1+lam)
    if eps<1e-12: eps=0.
    terms=[rho**(1/3),np.sqrt(w)]
    if q>0: terms.append(np.sqrt(rho/q))
    if eps>0: terms.append(q+np.sqrt(rho/eps))
    L=min(terms); J=0.
    if q>0:
        J=min(L,w)
        if eps>0: J=min(J,rho/(eps*q))
    pred2=L**1.5+np.sqrt(q)*J
    p=mesh(tau,L,(taubar,)); d,K,c=ops(p); mid=(p[:-1]+p[1:])/2
    on=(mid>m0)&(mid<tau); G=A+H*on; Gb=A+H*((mid>m0)&(mid<taubar))
    slack=max(0.,Gb@K@Gb-G@K@G) if taubar>tau else 0.
    ev,U=np.linalg.eigh(K/np.sqrt(np.outer(d,d))); ev=np.clip(ev,0,None)
    R=(np.sqrt(ev)[:,None]*U.T)*np.sqrt(d)[None,:]
    s=np.where(on,-1.,1.)            # F = H*s*x, x in [0,1]
    x=cp.Variable(len(d)); F=cp.multiply(H*s,x); obj=cp.Parameter(len(d))
    T=K@G; quad=cp.sum_squares((R/np.sqrt(rho))@F)
    cons=[x>=0,x<=1, ((2*lam*T-c)/(rho*(1+lam)))@F+lam/(1+lam)*quad<=H]
    if taubar<1: cons.append((2*T/rho)@F+quad<=slack/rho)
    prob=cp.Problem(cp.Maximize(obj@x),cons)
    def run(o):
        n=np.abs(o).max(); obj.value=o/n if n>0 else o
        prob.solve(solver=cp.CLARABEL); 
        return None if x.value is None else np.clip(x.value,0,1)
    xm=run(H*d)
    if xm is None: return None
    M=H*d@xm; best=0.
    cand=[xm]
    g1=d*s*(mid>m0); cand.append(run(g1)); cand.append(run(-g1))
    for _ in range(starts): cand.append(run(d*rng.normal(size=len(d))*np.exp(-np.abs(mid-tau)/max(L,1e-3)*rng.random())))
    for x0 in cand:
        if x0 is None: continue
        val=0.
        for _ in range(25):
            f=H*s*x0; v=f@K@f
            if v<=val*(1+1e-4): break
            val=v; x1=run(H*s*(K@f)); 
            if x1 is None: break
            x0=x1
        best=max(best,val)
    return dict(tau=tau,q=q,w=w,eps=eps,L=L,J=J,M=M/H,W2=np.sqrt(best)/H,rM=M/H/L,r2=np.sqrt(best)/H/pred2)
