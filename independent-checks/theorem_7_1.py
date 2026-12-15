"""Theorem 7.1, upper bound in (7.1), on random step quantiles in exact rational arithmetic."""
import random
from fractions import Fraction as Fr
random.seed(7)
def cen(inc,w):
    q=[Fr(0)]
    for i in inc: q.append(q[-1]+i)
    m=sum(a*b for a,b in zip(q,w)); return [a-m for a in q]
def exact(f,g,w):
    n=len(w); d=Fr(0); t=Fr(0); S=Fr(0)
    for i in range(n): t+=w[i]; S-=(f[i]-g[i])*w[i]; d=max(d,S/t)     # T(t)=-int_0^t
    vf=sum(a*a*b for a,b in zip(f,w)); vg=sum(a*a*b for a,b in zip(g,w)); L=Fr(0)
    if d>0:
        W=Fr(0);A=Fr(0)
        for i in range(n-1,-1,-1):
            W+=w[i];A+=f[i]*w[i]; b=(A-d)/W
            if i==0 or b>=f[i-1]: break
        L=sum(a*max(a-b,0)*c for a,c in zip(f,w))
        assert sum(max(a-b,0)*c for a,c in zip(f,w))==d
    return sum((a-b)**2*c for a,b,c in zip(f,g,w)),vg-vf+2*L,d
bad=eq=0;N=40000;top=0
for _ in range(N):
    n=random.randint(2,7); w=[Fr(max(1,int(10**random.uniform(0,random.choice([1,4,9]))))) for _ in range(n)]; s=sum(w); w=[x/s for x in w]
    H=[Fr(int(10**random.uniform(0,6))) for _ in range(n-1)]
    r=lambda: Fr(random.choice([0,1,random.randint(0,100)*1]),1) if random.random()<.5 else Fr(random.randint(0,100),100)
    f=cen([h*min(r(),1) for h in H],w); g=cen([h*min(r(),1) for h in H],w); l,u,d=exact(f,g,w); bad+=l>u; eq+=(l==u and l>0)
    if u>0: top=max(top,float(l/u))
print("Thm 7.1, exact rationals: violations",bad,"of",N,"| nonzero equalities",eq,"| max ratio",top)
