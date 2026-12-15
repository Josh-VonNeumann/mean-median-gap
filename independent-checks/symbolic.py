"""Section 4 and Proposition S4.1 symbolically. Supplement S2.3 in high precision.
Every printed zero is a difference between the stated formula and a direct integration."""
import sympy as sp, mpmath as mp
u,q,t,x,l,d,lam,y=sp.symbols('u q t x l d lambda y',positive=True)
def stats(slopes):  # list of (a,b,slope); returns V, D at rank 1/2, and centred primitive pieces
    Q=0; P=[]
    for a,b,s in slopes: P.append((a,b,Q+s*(u-a))); Q=Q+s*(b-a)
    return P
def I(P,f=lambda z:z): return sum(sp.integrate(sp.expand(f(e)),(u,a,b)) for a,b,e in P)
def at(P,r): 
    for a,b,e in P:
        if sp.simplify(b-r)==0: return e.subs(u,b)
h=sp.Rational(1,2)
def V(P): m=I(P); return sp.expand(I(P,lambda z:z**2)-m**2)
def D(P): return sp.expand(I(P)-at(P,h))
Pq=stats([(0,h,1),(h,1-2*q,2),(1-2*q,1-q,2),(1-q,1,1)])
Pt=stats([(0,h,1),(h,1-2*q,2),(1-2*q,1-q,2-t),(1-q,1,2)])
at_=(3*t-1)/2; bt=(4*t**2-3*t+1)/3; ct=(4*t**2+14*t-3)/3
df=[(a,b,e-f) for (a,b,e),(_,_,f) in zip(Pt,Pq)]
print("Section 4, moving variance:",[sp.simplify(z) for z in (V(Pq)-(sp.Rational(37,192)-q**2*(sp.Rational(7,8)-q+q**2/4)),
  V(Pt)-V(Pq)-q**2*(q*ct-at_*(sp.Rational(7,4)+q**2*(1+at_))), D(Pq)-D(Pt)-q**2*at_, V(df)-q**3*(bt-q*at_**2))])
br=q*ct-at_*(sp.Rational(7,4)+q**2*(1+at_))
print("  bracket t=1/3, 1/2:",sp.expand(br.subs(t,sp.Rational(1,3))),sp.expand(br.subs(t,h)))
P0=stats([(0,x,1),(x,h,1),(h,1-x,2),(1-x,1,2)]); P1=stats([(0,x,2),(x,h,1),(h,1-x,2),(1-x,1,2-t)])
df=[(a,b,e-f) for (a,b,e),(_,_,f) in zip(P1,P0)]
print("Section 4, at the peak:",[sp.simplify(z) for z in ((V(P1)-V(P0))/x**2-(sp.Rational(5,8)-7*t/8+x*(2*t+t**2)/3-x**2*(1+t)**2/4),
  D(P0)-D(P1)-x**2*(1+t)/2, V(df)-x**3*((1+t**2)/3-x*(1+t)**2/4))])
Vd=5*l*y/4-l*y**2+l**2*(y-y**2)-l**3/4
Pl=stats([(0,y-l/2,1),(y-l/2,y+l/2,2),(y+l/2,h,1),(h,1,2)])
print("Proposition S4.1, variance increase:",sp.simplify(V(Pl)-sp.Rational(37,192)-Vd)); W=Vd.subs(y,d/l-lam)
print("  V'':",sp.simplify(sp.diff(W,l,2)+2*d**2/l**3+2*lam*(1+lam)+3*l/2),
 " ends:",sp.simplify(sp.diff(W,l).subs(d,l*(l/2+lam))-lam*(l**2-sp.Rational(5,4))),
 sp.simplify(sp.diff(W,l).subs(d,l*((1-l)/2+lam))-(1+2*l)*(1-2*l-lam*(1+2*l))/4))
# S2.3: exact root vs expansion
mp.mp.dps=60
for z in (mp.mpf('1e-2'),mp.mpf('1e-3'),mp.mpf('1e-4')):
    m=mp.mpf('0.4'); X=mp.mpf('0.7')*z; Q=1-m-z; g=m*z+z*z/2
    f=lambda dd:(lambda De:(X**3/3-dd*X**2+Q*dd**2+dd**3/3-De**2)+dd**3/3-2*g*De)(Q*dd+dd**2/2-X**2/2)
    r=mp.findroot(f,X**2/(2*Q)+X**3/(6*g*Q)); e=X**2/(2*Q)+X**3/(6*g*Q)
    print("S2.3 z=%s (root-expansion)/z^3 = %s  second/first term = %s"%(mp.nstr(z,3),mp.nstr((r-e)/z**3,5),mp.nstr(X/(3*g),5)))
