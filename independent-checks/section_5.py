# Independent check of Section 5 (written from the statements, not from the authors' code).
# Maximise linear functionals of F over the exact constraint set via convex relaxation is not available
# (variance equality is non-convex), so use the papers' identity (5.1) plus random/greedy competitors.
import numpy as np
rng=np.random.default_rng(20261216)
def setup(N):
    t=(np.arange(N)+.5)/N; return t,1/N
def prim(F,dt):            # centred quantile difference at cell midpoints
    c=np.cumsum(F)*dt-F*dt/2; return c-c.mean()
def V(g,dt):
    return None
def stats(g,t,dt,m):
    Q=np.cumsum(g)*dt-g*dt/2; Qc=Q-Q.mean(); var=(Qc**2).mean()+ (g**2).mean()*dt*dt/12
    c=np.where(t<m,-t,1-t); return var,(c*g).sum()*dt
def bands(kind,t,m):
    if kind=="unit":   return np.zeros_like(t),np.ones_like(t)
    if kind=="deduct": return np.where(t<.8,0.,.5),np.where(t<.8,1.,1.5)
    if kind=="power1": return (1-t)*1.0,(1-t)+1
    if kind=="left":   return np.where(t<m,.5,0.),np.where(t<m,1.5,1.)
    raise ValueError
N=4000; t,dt=setup(N); m=.5
viol=0; tot=0; worst={}
for kind in ("unit","deduct","power1","left"):
    a,b=bands(kind,t,m); h=(b-a).max(); B=b.max()
    for tau in (.55,.7,.85,.95,.99,1.0):
        gs=np.where((t>m)&(t<tau),b,a); v0,D0=stats(gs,t,dt,m)
        K=np.cumsum(gs*t)*dt; T=(1-t)*(K)+t*((gs*(1-t)).sum()*dt-np.cumsum(gs*(1-t))*dt)
        c=np.where(t<m,-t,1-t); q=1-tau
        gam=(np.interp(tau,t,T)/q) if q>0 else (t*gs).sum()*dt
        for _ in range(1500):
            # random competitor: modify on random blocks, then rescale towards variance match
            g=gs.copy(); sc=10**rng.uniform(-3,-.3)
            for _k in range(rng.integers(1,5)):
                p=rng.choice([0,m,tau,1,rng.random()]); w=sc*rng.random(); lo,hi=(p-w,p+w) if rng.random()<.4 else ((p-w,p) if rng.random()<.5 else (p,p+w))
                s=(t>=lo)&(t<=hi); lam=rng.random() if rng.random()<.5 else 1.
                g[s]=(1-lam)*g[s]+lam*(a if rng.random()<.5 else b)[s]
            F=g-gs; Y=prim(F,dt); v,D=stats(g,t,dt,m)
            Yn=(Y**2).mean()+(F**2).mean()*dt*dt/12
            om=T-gam*c; lhs=2*gam*(D0-D); rhs=v0-v+Yn+2*(om*F).sum()*dt
            tot+=1; err=abs(lhs-rhs); worst["identity"]=max(worst.get("identity",0),err)
            if (om*F).sum()*dt < -1e-6: viol+=1
            Y8=np.abs(Y).max()
            if Y8**3>8*h*Yn*(1+2e-2)+1e-9: viol+=1; worst["linf"]=(kind,tau,Y8**3/(8*h*Yn))
            if np.abs(F).sum()*dt>6*Y8*(1+1e-2)+3*h*dt: viol+=1; worst["l1"]=(kind,tau)
            if v<=v0 and D0>=D and Yn>B*(D0-D)*(1+1e-3)+1e-7: viol+=1; worst["w2"]=(kind,tau,Yn/(B*(D0-D)))
print("competitors",tot,"violations",viol,worst)
# fixed-switch exponents from the three sharp constructions of Prop 5.1 using exact piecewise integration on a fine graded grid
def rate(kind,tau,row,xs):
    out=[]
    for x in xs:
        q=1-tau
        def build(d):
            br=sorted(set([0,m,tau-d,tau,tau+x if row==1 else tau,1-x if row==2 else 1,.8,1]))
            e=np.unique(np.concatenate([np.linspace(p,r,400) for p,r in zip(br,br[1:]) if r-p>1e-15])); mid=(e[1:]+e[:-1])/2; w=np.diff(e)
            a,b=bands(kind,mid,m); gs=np.where((mid>m)&(mid<tau),b,a)
            psi={1:(mid>tau)&(mid<tau+x),2:mid>1-x,3:x*(mid>tau)}[row].astype(float)
            F=psi-((mid>tau-d)&(mid<tau)); h0=1.; F=h0*F; return mid,w,gs,F
        def var(g,w):
            Q=np.concatenate([[0],np.cumsum(g*w)]); l,r=Q[:-1],Q[1:]; mean=((l+r)/2*w).sum(); l,r=l-mean,r-mean
            return ((l*l+l*r+r*r)/3*w).sum()
        f=lambda d:(lambda z:var(z[2]+z[3],z[1])-var(z[2],z[1]))(build(d))
        lo,hi=0.,{1:2*x,2:x*x/q,3:q*x}[row]
        if not(f(lo)>0>f(hi)): out.append((x,None)); continue
        for _ in range(70):
            md=(lo+hi)/2
            if f(md)>0: lo=md
            else: hi=md
        mid,w,gs,F=build(hi); c=np.where(mid<m,-mid,1-mid); D=-(c*F*w).sum()
        out.append((x,D,np.abs(F*w).sum(),np.sqrt(var(F,w))))
    return out
for kind,tau,row,want in (("deduct",.7,1,(.5,.75)),("unit",.7,2,(1/3,.5)),("unit",.7,3,(None,.5)),("left",.7,2,(1/3,.5)),("left",.7,3,(None,.5))):
    r=rate(kind,tau,row,(.04,.02,.01,.005))
    if any(x[1] is None for x in r): print(kind,row,"no bracket",r); continue
    r=np.array(r,float); s=lambda k: np.diff(np.log(r[:,k]))/np.diff(np.log(r[:,1]))
    print(kind,tau,"row",row,"slope exponents",s(2).round(3),"W2 exponents",s(3).round(3),"paper",want)
