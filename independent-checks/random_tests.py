"""Random tests of Theorem 8.1, Theorems S1.1 and S1.2, Proposition S2.1 and Proposition S4.1.
The S1 and S2 competitors have exact variance up to bisection. The printed maxima of error/stated scale
should stay bounded as the deficit shrinks. They test the upper bounds."""
import numpy as np
rng=np.random.default_rng(20261216)
# ---------- Theorem 8.1, random step quantiles on unequal cells
def cen(inc,w):  # inc at inner breakpoints
    q=np.concatenate([[0],np.cumsum(inc)]); return q-(q*w).sum()
def Tf(q,w): return np.concatenate([np.cumsum((q*w)[::-1])[::-1][1:],[0]])   # at right ends of the cells
def delta(f,g,w):
    t=np.cumsum(w); return max(0,((Tf(f,w)-Tf(g,w))/t).max())
bad8=0; best={}; N=60000
for _ in range(N):
    n=rng.integers(2,7); w=rng.dirichlet(np.full(n,rng.choice([.15,.5,2]))); w=np.maximum(w,1e-9); w/=w.sum()
    H=rng.exponential(size=n-1)**rng.choice([1,3]); a=rng.random(n-1)**rng.choice([.1,1,5]); b=rng.random(n-1)**rng.choice([.1,1,5])
    if rng.random()<.4: s=rng.random(n-1)<.5; a=s*1.; b=1.-s
    f=cen(H*a,w); g=cen(H*b,w); vf=(f*f*w).sum(); vg=(g*g*w).sum()
    if min(vf,vg)<1e-14: continue
    if vf>vg: f=f*np.sqrt(vg/vf)
    else: g=g*np.sqrt(vf/vg)
    h=cen(H,w); d=delta(f,g,w); r=((f-g)**2*w).sum()
    for p in (2,2.2,3,5,20,np.inf):
        B=np.abs(h).max() if p==np.inf else (np.abs(h)**p*w).sum()**(1/p)
        ub=B*B if p==2 else 2*B*d if p==np.inf else 2*B**(p/(p-1))*d**((p-2)/(p-1))
        bad8+= r>ub*(1+1e-9)+1e-12*(vf+vg)
        if ub>0: best[p]=max(best.get(p,0),r/ub)
print("Theorem 8.1 violations",bad8,"of",N,"| largest ratio to the bound for each p",{k:round(float(v),3) for k,v in best.items()})
# ---------- S1.1, S1.2, S2.1: exact-variance competitors at many scales, m=1/2
gx,gw=np.polynomial.legendre.leggauss(5)
def setup(q,tail,left):   # band: a on (0,tau)=left level, b=a+1; tail=list of (len fraction, a)
    tau=1-q; br=[0,.5,tau]; av=[left,left]
    for fr,val in tail: br.append(br[-1]+fr*q); av.append(val)
    br[-1]=1.; gs=np.array(av); gs[1]+=1; return np.array(br),np.array(av),gs,tau
def pots(br,gs,t):
    lo=br[:-1];hi=br[1:]; A=np.zeros_like(t);C=np.zeros_like(t)
    for l,h,g in zip(lo,hi,gs):
        m=np.clip(t,l,h); A+=g*(m*m-l*l)/2; C+=g*((1-m)**2-(1-h)**2)/2
    return (1-t)*A+t*C
def ev(P,br,gs):   # P list of (lo,hi,height)
    pts=np.unique(np.concatenate([br]+[[l,h] for l,h,_ in P])); l=pts[:-1];h=pts[1:]; k=h>l; l=l[k];h=h[k]; mid=(l+h)/2
    F=sum(c*((mid>a)&(mid<b)) for a,b,c in P)
    t=mid[:,None]+(h-l)[:,None]/2*gx; W=(h-l)[:,None]/2*gw
    T=pots(br,gs,t); I=np.concatenate([[0],np.cumsum(F*(h-l))]); Y=I[:-1,None]+F[:,None]*(t-l[:,None])
    mu=(Y*W).sum(); return F,h-l,t,W,T,Y-mu,I-mu
def solve(add,br,gs,tau,dmax):
    f=lambda d:(lambda r:2*(r[4]*r[0][:,None]*r[3]).sum()+(r[5]**2*r[3]).sum())(ev(add+[(tau-d,tau,-1.)],br,gs))
    if f(dmax)>0: return None
    lo,hi=0.,dmax
    for _ in range(70):
        c=(lo+hi)/2
        if f(c)>0: lo=c
        else: hi=c
    return (lo+hi)/2
def run(kind,n):
    out=[]
    for _ in range(n):
        if kind=='S2':
            z=10**rng.uniform(-4,-.7); q=.5-z; br,av,gs,tau=setup(q,[(1,0.)],rng.choice([0.,0.,.3])); dm=z
        else:
            q=10**rng.uniform(-3,-.61); 
            if kind=='S1': tail=[(f,v) for f,v in zip(rng.dirichlet([.4]*3),10**rng.uniform(-6,0,3)*(rng.random(3)<.6))]
            else:
                n_=24; tail=[(1/n_,q*(1-(i+.5)/n_)) for i in range(n_)]   # a(t)=1-t, sampled
            br,av,gs,tau=setup(q,tail,rng.choice([0.,.3])); dm=tau-.5
        add=[]
        for e in rng.permutation(3)[:rng.integers(1,4)]:
            L=10**rng.uniform(-5,0); c=1. if rng.random()<.6 else 10**rng.uniform(-3,0)
            add.append((0,.5*L,c) if e==0 else (tau,tau+q*L,c) if e==1 else (1-q*L,1,c))
        # heights at most one: merge overlapping tail pieces by halving
        if len(add)>1: add=[(a,b,c*(.5 if a>=tau else 1)) for a,b,c in add]
        d=solve(add,br,gs,tau,dm)
        if d is None or d<=0: continue
        F,ln,t,W,T,Y,I=ev(add+[(tau-d,tau,-1.)],br,gs)
        g_=pots(br,gs,np.array([tau]))[0]/q; cm=np.where(t<.5,-t,1-t); om=T-g_*cm
        De=((Y**2*W).sum()+2*(np.maximum(om*F[:,None],0)*W).sum())/(2*g_); M=(np.abs(F)*ln).sum(); Wi=np.abs(I).max()
        if De<=1e-17: continue
        nd=lambda j:(np.abs(Y)**j*W).sum()**(1/j)
        if kind=='S2': S=min(np.sqrt(z),(g_*min(De,z))**(1/3)); out.append((De,M/S,Wi/S))
        else:
            lo=br[2:-1];hi=br[3:];a=av[2:]; k=(a*((1-lo)**2-(1-hi)**2)/2).sum()/q; k2=(a*((hi-tau)**2-(lo-tau)**2)/2).sum()/q
            ks=min(k,k2); S=min(De**(1/3),np.sqrt(De/ks) if ks>0 else 9,q+np.sqrt(De))
            if kind=='S1': out.append((De,M/S,Wi/S))
            else:
                r=[]
                for j in (1,1.5,2,4): r.append(nd(j)/(np.sqrt(De)*min(q,De/k**2)**(1/j-.5) if (j<2 and k**3<=De<=q**3) else S**(1+1/j)))
                out.append((De,M/S,Wi/S,*r))
    o=np.array(out); print({"S1":"Theorem S1.1: |F|_1, W_inf","S2":"Proposition S2.1: |F|_1, W_inf","pow":"Theorem S1.2, a=1-t: |F|_1, W_inf, W_1, W_1.5, W_2, W_4"}[kind],"| competitors",len(o),"deficit %.0e..%.0e"%(o[:,0].min(),o[:,0].max()))
    for lo,hi in ((-17,-13),(-13,-10),(-10,-7),(-7,-4),(-4,1)):
        s=o[(np.log10(o[:,0])>=lo)&(np.log10(o[:,0])<hi)]
        if len(s): print("   1e%d..1e%d n=%d max ratios"%(lo,hi,len(s)),np.round(s[:,1:].max(0),2))
for k in ('S1','S2','pow'): run(k,9000 if k!='pow' else 3000)
# ---------- S4.1: largest variance at fixed cost
bad=0; gap=9
for _ in range(20000):
    lam=rng.choice([.05,.3,1,3]); n=rng.integers(1,7); e=np.sort(rng.random(n*2)*.5); hgt=1. if rng.random()<.5 else rng.random(n); hgt=np.broadcast_to(hgt,(n,))
    lo,hi=e[::2],e[1::2]; d=(hgt*(hi-lo)*((lo+hi)/2+lam)).sum()
    lin=(hgt*(5/8*(hi**2-lo**2)-(hi**3-lo**3)/3)).sum(); c=0
    for i in range(n):
        for j in range(n):
            if i==j: L=hi[i]-lo[i]; y=(hi[i]+lo[i])/2; c+=hgt[i]**2*(L*L*y-L**3/6-L*L*y*y)
            else:
                a,b=min(i,j),max(i,j); A=(hi[a]**2-lo[a]**2)/2; c+=hgt[i]*hgt[j]*A*((hi[b]-lo[b])-(hi[b]**2-lo[b]**2)/2)
    Vv=lin+c; lmax=-lam+np.sqrt(lam**2+2*d); s=lam+.5; lmin=s-np.sqrt(max(s*s-2*d,0)); L=np.linspace(lmin,min(lmax,.5),4001); y=d/L-lam
    mx=(5*L*y/4-L*y*y+L*L*(y-y*y)-L**3/4).max(); bad+=Vv>mx+1e-9; gap=min(gap,mx-Vv)
print("Proposition S4.1 violations",bad,"of 20000 |","smallest margin %.1e"%gap)
