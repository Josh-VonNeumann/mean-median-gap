"""Proposition B.1. Solve the two constraints for the extremal pair and divide by the stated asymptotic.
Terms of order delta in (B.6) are dropped. The ratios should tend to one."""
import mpmath as mp
mp.mp.dps=40
def mk(p):
    p=mp.mpf(p); A=1-1/p; B=1-2/p
    i1=lambda L: mp.e**(2*p*A)*mp.e1(A*L)
    i2=(lambda L: 1/L) if p==2 else (lambda L: mp.e**(2*p*B)*B*mp.gammainc(-1,B*L))
    T=lambda L: mp.e**(2*p-L); psi=lambda L: mp.e**((L-2*p)/p)/L
    lM=lambda L: mp.log(i1(L)-T(L)*psi(L)); J=lambda L: i2(L)-psi(L)*i1(L); G2=lambda L: i2(L)-2*psi(L)*i1(L)+T(L)*psi(L)**2
    def iota(lz):
        lo,hi=2*p+mp.log(2),mp.mpf(10)
        while lM(hi)>lz: hi*=2
        for _ in range(110):
            c=(lo+hi)/2
            if lM(c)>lz: lo=c
            else: hi=c
        return lo
    return J,G2,iota
for p,kap in ((2,1),(2,0.5),(2,3),(3,1),(3,2),(3,0.4),(5,0.5)):
    J,G2,iota=mk(p); row=[]; kap=mp.mpf(kap)
    for k in (20,100,1000,8000):
        ld=-k*mp.log(10)
        # unknown: log-odds w of the split m_R : m_L
        def F(w):
            lr=ld-mp.log(1+mp.e**(-w)); ll=ld-mp.log(1+mp.e**w)-mp.log(kap); LR=iota(lr); return G2(LR)+kap**2*G2(iota(ll))-2*J(LR),J(LR)
        lo,hi=mp.mpf(-20),mp.mpf(20)
        while F(lo)[0]<0: lo*=2
        while F(hi)[0]>0: hi*=2
        for _ in range(60):
            c=(lo+hi)/2
            if F(c)[0]>0: lo=c
            else: hi=c
        S=2*F(lo)[1]; lg=-ld
        if p==2: A=min(1,kap**2)/lg
        else:
            th=mp.mpf(p-2)/(p-1); pi=mp.findroot(lambda w: w**th-kap**(2-th)*(1-w)**th/(p-1),(mp.mpf('0.001'),mp.mpf('0.999')),solver='anderson')
            A=2*mp.mpf(p-1)/(p-2)*mp.mpf(p)**(-mp.mpf(1)/(p-1))*pi**th*mp.e**(th*ld)*lg**(-mp.mpf(p)/(p-1))
        row.append(mp.nstr(S/A,6))
    print("B.1 p=%s kappa=%s ratio at delta=1e-20,-100,-1000,-8000:"%(p,mp.nstr(kap,3)),row,flush=True)
