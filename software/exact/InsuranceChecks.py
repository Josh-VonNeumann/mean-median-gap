"""Finite exact checks for Section 6. Run with python3 -I InsuranceChecks.py.

Use a nonuniform loss distribution and three bands in reflected ranks.
Probe the multiplier bound with competitors on an irregular five-cell mesh.
The separate root brackets use an explicit new mesh for each trial.
"""
from fractions import Fraction as R
from itertools import product
from functools import lru_cache

KNOTS=tuple(map(R, ("0","1/7","1/3","3/5","9/10","1")))
UPPER=tuple(map(R, ("3","5/2","4","7/2","3")))
FLOORS=tuple(tuple(map(R, a)) for a in [
    ("1","3/2","1/2","2","1"),
    ("1","0","1","0","0"),
    ("0","0","0","0","0")])
CELLS=list(zip(KNOTS,KNOTS[1:]))


def primitive_moments(slopes, knots, reverse=False):
    """Mean and variance by integrating the affine primitive on each cell."""
    data=list(zip(knots,knots[1:],slopes))
    if reverse:
        data.reverse()
    mean=second=y=R(0)
    for l,r,f in data:
        z=y+(r-l)*f
        mean+=(r-l)*(y+z)/2
        second+=(r-l)*(y*y+y*z+z*z)/3
        y=z
    return mean,second-mean**2


@lru_cache(None)
def metrics(slopes):
    m,v=primitive_moments(slopes,KNOTS)
    raw,w=primitive_moments(slopes,KNOTS,reverse=True)
    assert w==v
    return m,v,raw


def score(u,i):
    """Payment cost less the common loss quantile, before variance loading."""
    reflected_mean,v,raw_mean=metrics(u)
    jumps=[f*(r-l) for f,(l,r) in zip(u,CELLS)]
    raw_cost=raw_mean-sum(jumps[i:])
    assert raw_cost == sum(jumps[:i])-reflected_mean
    return raw_cost,v


def gamma(u,k):
    t=KNOTS[k]
    left=sum(f*(r*r-l*l)/2 for f,(l,r) in zip(u[:k],CELLS[:k]))
    if t==1:
        return left
    return left+t/(1-t)*sum(f*((1-l)**2-(1-r)**2)/2
                         for f,(l,r) in zip(u[k:],CELLS[k:]))


def certificates():
    total=active=improved=0
    for a in FLOORS:
        for i in (2,3):
            arcs={k:tuple(b if i<=j<k else c for j,(c,b) in enumerate(zip(a,UPPER)))
                  for k in range(i,6)}
            trials=[tuple(c+t*(b-c)/2 for c,b,t in zip(a,UPPER,levels))
                    for levels in product(range(3), repeat=5)]
            costs={u:score(u,i) for u in trials}
            for k,h in arcs.items():
                c,v=costs[h]
                if k==i and not any(a):
                    assert v==0 and all(w>v for u,(_,w) in costs.items() if u!=h)
                    continue
                rate=1/(2*gamma(h,k))
                support={rate}
                if k==i:
                    support.add(2*rate)
                if k==5:
                    support.update([R(0),rate/2])
                for u,(d,w) in costs.items():
                    y=tuple(p-q for p,q in zip(u,h))
                    dist=metrics(y)[1]
                    assert dist>=0 and (dist==0)==(u==h)
                    for beta in support:
                        for loading in sorted({beta,beta/2,R(0)}):
                            if loading<beta and w>v:
                                continue
                            cost=d-c+loading*(w-v)
                            assert cost>=beta*dist
                            assert (cost==0)==(u==h)
                            total+=1
                            active+=int(loading<beta)
                            improved+=int(loading==0 and beta>0 and dist>0)
    print(f"Multiplier inequality and equality condition passed for {total} cases.")
    print(f"{active} had positive multipliers. {improved} had zero loading and positive bound.")


def brackets():
    a=FLOORS[0]
    A,B=min(a),max(UPPER)
    h0=min(b-c for b,c in zip(UPPER,a))
    count=0
    for i in (2,3):
        m=KNOTS[i]
        eta=min(m,1-m)
        for q in map(R,("1/512","1/81","1/17","1/8","1/4","1/3")):
            tau=1-q
            for n in (1,2,5,17):
                x=A*eta*q/(2*B*n)
                d0=B*x*x/(A*eta*q)
                assert d0<=x/2 and d0<=tau-m
                for d in (R(0),d0):
                    knots=sorted(set(KNOTS+(tau,tau-d,1-x)))
                    ref=[]
                    pert=[]
                    for l,r in zip(knots,knots[1:]):
                        pos=next(j for j,v in enumerate(KNOTS[1:]) if r<=v)
                        u=UPPER[pos] if m<r<=tau else a[pos]
                        y=u+h0*(int(r>1-x)-int(tau-d<r<=tau))
                        assert a[pos]<=y<=UPPER[pos]
                        ref.append(u)
                        pert.append(y)
                    dv=primitive_moments(pert,knots)[1]-primitive_moments(ref,knots)[1]
                    assert dv<=h0*(B*x**2/2-A*eta*q*d)
                    assert dv>0 if not d else dv<0
                count+=1
    print(f"Compensating deletion passed {count} exact sign brackets.")
    print("The checks are finite and do not establish asymptotic rates.")


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    certificates()
    brackets()
