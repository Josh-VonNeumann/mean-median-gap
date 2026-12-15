"""Independent check of Theorem 3.1's general lower constructions (Sections 3.2-3.3), not covered by Lean.
Random nonconstant bands a<=b, random split m0, oriented coordinates. Verify: feasibility, exact variance or exact gap,
budget, and interval length >= const * L. Exact cellwise integrals with piecewise constant slopes."""
import numpy as np
rng=np.random.default_rng(20261215)
def KV(p,u):  # returns int K(t,s)u(s)ds evaluated so that int phi*(Ku) exact -> matrix form
    a,b=p[:-1],p[1:]; d=b-a; t1=d*(a+b)/2; u1=d-t1
    K=np.triu(np.outer(t1,u1),1); K=K+K.T; K[np.diag_indices(len(d))]=a*d**2+d**3/3-t1**2
    return K
def cvec(p,m0):
    a,b=p[:-1],p[1:]; d=b-a; t1=d*(a+b)/2
    return np.where(b<=m0+1e-14,-t1,d-t1)
stats={}; bad=[]
for it in range(6000):
    eta=rng.uniform(.05,.5); m0=rng.uniform(eta,1-eta); n=rng.integers(1,12)
    cut=np.sort(np.concatenate([[0,1],rng.random(n)])); A=10**rng.uniform(-1.5,0.5); 
    aval=A*(1+rng.random(len(cut)-1)*rng.choice([0,3])); h0=10**rng.uniform(-1,.5); wid=h0*(1+rng.random(len(cut)-1)*rng.choice([0,4]))
    B=(aval+wid).max(); A=aval.min(); h0=wid.min(); h=wid.max(); r=A/B
    q=rng.choice([0,10**rng.uniform(-5,0)*(1-m0)]); tau=1-q
    if tau<m0: continue
    z=tau-m0; D=10**rng.uniform(-9,0)*eta**2/4; e=rng.choice([0,10**rng.uniform(-9,0)*eta**2/4])
    af=lambda t:aval[np.clip(np.searchsorted(cut,t,side='right')-1,0,len(aval)-1)]
    bf=lambda t:(aval+wid)[np.clip(np.searchsorted(cut,t,side='right')-1,0,len(aval)-1)]
    def ev(iv):   # iv list of (lo,hi,sign)
        pts=np.unique(np.concatenate([cut,[0,m0,tau,1]]+[[l,u] for l,u,_ in iv])); pts=pts[np.concatenate([[True],np.diff(pts)>0])]
        mid=(pts[:-1]+pts[1:])/2; om=np.zeros(len(mid))
        for l,u,s in iv: om[(mid>l)&(mid<u)]+=s
        g2=np.where((mid>m0)&(mid<tau),bf(mid),af(mid))      # lower-branch optimum; g=g2+h0*om
        g=g2+h0*om; K=KV(pts,None); c=cvec(pts,m0)
        feas=((g>=af(mid)-1e-9)&(g<=bf(mid)+1e-9)).all()
        return 2*(g2@K@(h0*om))+h0**2*(om@K@om), -(c@om)*h0, feas   # V(g)-V(g2), D*-D, feasible
    L0=min(np.sqrt(D/q) if q>0 else np.inf,q+np.sqrt(D),np.sqrt(z)); L=min(np.sqrt((D+e)/q) if q>0 else np.inf,q+np.sqrt(D),np.sqrt(z+e))
    best=0.
    d0=min(D,z)
    if d0>0:
        if q>=eta/2 or D>=q*q:
            kc=min(r/16,eta/4); l=kc*d0/(q+np.sqrt(d0)); f=lambda s:[(0,s*np.sqrt(d0),1),(tau-l,tau,-1)]; hi=1.; length=lambda s:max(s*np.sqrt(d0),l); tag='endpoint'
            sgn=1
        else:
            N=4/r; c0=min(1/(4*N),np.sqrt(r/(4*N*(1+N))))*.999; l=c0*min(q,np.sqrt(D/q)); f=lambda s:[(tau,tau+l,1),(tau-s*l,tau,-1)]; hi=N; length=lambda s:l; tag='switch'; sgn=-1
        v0,_,_=ev(f(0.)); v1,_,_=ev(f(hi))
        if not (sgn*v0<0<sgn*v1): bad.append((tag,'no sign change',it,v0,v1))
        lo_,hi_=0.,hi
        for _ in range(60):
            mm=(lo_+hi_)/2; v,_,_=ev(f(mm))
            if sgn*v<0: lo_=mm
            else: hi_=mm
        v,gap,feas=ev(f(hi_)); 
        if not feas: bad.append((tag,'band',it))
        if gap>h*D*(1+1e-6): bad.append((tag,'gap budget',it,gap/(h*D)))
        best=length(hi_); stats.setdefault(tag,[]).append(gap/(h*D))
    if e>0 and q>0:
        c1=np.sqrt(r)/4
        if q>=eta/2: l=c1*np.sqrt(e); d1=l*l/(q+np.sqrt(q*q-l*l)); iv=[(0,l,1),(tau,tau+d1,1)]
        else: l=c1*min(q,np.sqrt(e/q)); y=2*q*l-l*l; d1=y/(np.sqrt(q*q+y)+q); iv=[(tau,tau+l,1),(tau-d1,tau,-1)]
        v,gap,feas=ev(iv)
        if not feas: bad.append(('window','band',it))
        if abs(v)>A*h*e*(1+1e-6)+1e-15: bad.append(('window','var budget',it,v/(A*h*e)))
        if abs(gap)>1e-12*h+1e-6*h0*q*l: bad.append(('window','gap',it,gap/(h0*q*l)))
        best=max(best,l); stats.setdefault('window',[]).append(abs(v)/(A*h*e))
    if L>0 and best>0: stats.setdefault('len/(L*r*eta)',[]).append(best/(L*r*eta))
for k,v in stats.items(): print(f"{k:16s} n={len(v)} min={min(v):.3g} max={max(v):.3g}")
print('violations',len(bad)); [print(b) for b in bad[:12]]
