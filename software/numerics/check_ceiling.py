"""Independent finite checks for the variance-ceiling and anchored estimates.

Only the Python standard library is needed. All tests use exact rational
arithmetic. Bisection selects the feasible end of a bracket, so none of
the checks requires a floating-point tolerance. No check proves a rate.
"""
from fractions import Fraction as F
from math import isqrt
from collections import Counter

eta = F(1, 4)
# Each triple gives the right endpoint and the lower and upper slopes.
bands = [
    [(F(1, 3), 1, 2), (F(3, 5), 2, F(7, 2)), (1, F(3, 2), 3)],
    [(F(1, 5), 2, 3), (F(1, 2), F(3, 4), F(7, 4)),
     (F(4, 5), 1, F(5, 2)), (1, 2, F(11, 4))],
]


def root(x):
    y = F(isqrt(x.numerator), isqrt(x.denominator))
    assert y*y == x
    return y


def moments(nodes, vals, *, norms=False):
    """Integrate one continuous piecewise affine function."""
    first = second = absolute = F(0)
    for i in range(len(nodes)-1):
        d, a, b = nodes[i+1]-nodes[i], vals[i], vals[i+1]
        first += d*(a+b)/2
        second += d*(a*a+a*b+b*b)/3
        if norms:
            absolute += (d*abs(a+b)/2 if a*b >= 0 else
                         d*(a*a+b*b)/(2*abs(a-b)))
    if norms:
        return absolute, second, max(map(abs, vals))
    return first, second-first**2


def study(band, m, tau, delta, counts):
    A, B = F(min(a for _, a, b in band)), F(max(b for _, a, b in band))
    widths = [F(b-a) for _, a, b in band]
    h0, h, r = min(widths), max(widths), A/B
    q, z = 1-tau, tau-m
    small = min(delta, z)
    scale2 = min(z, (q+root(delta))**2, delta/q if q else delta)

    def curve(cut, plus=(0, 0), minus=(0, 0), full=False):
        nodes = sorted({F(0), m, cut, *plus, *minus, *(F(t) for t, _, _ in band)})
        assert nodes[0] == 0 and nodes[-1] == 1
        Q, R, M = [F(0)], [F(0)], F(0)
        for i, t in enumerate(nodes[1:]):
            a, b = next((a, b) for end, a, b in band if end >= t)
            f = (h0/h)*((plus[0] < t <= plus[1])-(minus[0] < t <= minus[1]))
            base = b if full or m < t <= cut else a
            g = base + h*f
            assert a <= g <= b
            width = t-nodes[i]
            Q.append(Q[-1]+g*width)
            R.append(R[-1]+f*width)
            M += abs(f)*width
        mean, variance = moments(nodes, Q)
        return variance, mean-Q[nodes.index(m)], M, nodes, R

    v, gap = curve(tau)[:2]
    peak = curve(F(1))[0]
    assert v <= peak and (v == peak) == (q == 0)

    def check(kind, row, cap=v):
        V, D, M, nodes, R = row
        u = (gap-D)/h
        assert v == min(cap, peak) and V <= cap and 0 <= u <= delta
        assert abs(V-v) <= B*h*min(u, z/4)
        e = min(delta, z/4)/r
        L2 = min((q+root(delta))**2, z+e)
        J = min(delta+q*q, z/r+2*e)
        X, Y = J, 2*J
        if q:
            L2 = min(L2, (delta+e)/q)
            E = 2*(delta+e/m)/(r*q)
            X, Y = min(J, E), min(2*J, (2+2/r)*E+2*e)
        assert L2 <= (1+1/r)*scale2
        assert max(X, Y) <= 20*L2/(r*r*eta)
        mean = moments(nodes, R)[0]
        prem = R[nodes.index(m)]
        assert mean == prem-u and 0 <= prem <= M and prem*prem <= 2*u
        assert mean**2 <= min(16*X, (root(delta)*F(3, 2)+delta)**2)
        W1, W22, Winf = moments(nodes, [x-mean for x in R], norms=True)
        assert M*M <= 16*X and W1 <= Y and W22**2 <= 16*X*Y**2 and Winf <= M
        U1, U22, Uinf = moments(nodes, R, norms=True)
        assert U1 <= W1+abs(mean) and U22 == W22+mean**2 and Uinf <= Winf+abs(mean)
        assert W1 <= 2*U1 and W22 <= 4*U22 and Winf <= 2*Uinf
        counts[kind] += 1
        return prem, U1

    if not small:
        check('minimum', curve(tau))
        return

    # An endpoint perturbation. The variance increases with the left width.
    gamma = min(r/16, eta/4)
    width = gamma*small/(q+root(small))
    lo, hi = F(0), root(small)

    def endpoint(s):
        return curve(tau, (0, s), (tau-width, tau))

    assert endpoint(lo)[0] < v < endpoint(hi)[0]
    for _ in range(40):
        mid = (lo+hi)/2
        if endpoint(mid)[0] <= v:
            lo = mid
        else:
            hi = mid
    prem, raw = check('endpoint', endpoint(lo))
    assert prem == (h0/h)*lo and raw >= (m-lo)*prem
    assert lo*lo >= gamma**2*r*eta*small/4

    # Near the critical rank, exchange adjacent intervals. The variance
    # decreases with the length of the removed interval.
    if q**3 == delta:
        length = (r*r/16)*q

        def exchange(s):
            return curve(tau, (tau, tau+length), (tau-s, tau))

        lo, hi = F(0), 4*length/r
        assert exchange(lo)[0] > v > exchange(hi)[0]
        for _ in range(40):
            mid = (lo+hi)/2
            if exchange(mid)[0] > v:
                lo = mid
            else:
                hi = mid
        check('moving switch', exchange(hi))

    # Strictly slack target at the peak, with competitors on both sides.
    if not q:
        max_v = curve(tau, full=True)[0]
        above = curve(tau, (0, root(delta)/10))
        cap = (peak+max_v)/2
        assert peak < above[0] < cap and endpoint(0)[0] < peak
        check('slack above peak', above, cap)
        check('slack below peak', endpoint(0), cap)


def main():
    counts = Counter()
    for band in bands:
        for m in (F(1, 4), F(2, 5), F(2, 3)):
            switches = [m, m+F(1, 10**20), m+F(1, 10**8), m+F(1, 16),
                        F(3, 4), F(9, 10), F(99, 100), F(9999, 10000),
                        1-F(1, 10**20), F(1)]
            for tau in switches:
                for delta in (F(1, 10**12), F(1, 10**6), eta**2/4):
                    study(band, m, tau, delta, counts)
    print("Two nonconstant bands, ranks 1/4, 2/5 and 2/3, 40 bisection steps.")
    print("Exact rational checks of the deficit, variance, slope, centered")
    print("and anchored errors for orders 1, 2 and infinity, and rank payment.")
    for name, n in sorted(counts.items()):
        print(f"{name:20s} {n:4d}")
    print("Total cases", sum(counts.values()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks.")
    main()
