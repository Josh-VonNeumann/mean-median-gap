"""Finite rational diagnostics for joint loading and ceiling scales.

Reflected slopes are in [1,2], with split m=1/2. A test curve has slope
G_u plus a terminal addition on (1-x,1). Direct affine integration checks
the polynomial used to locate a feasible u. All roots and scales are
bracketed with fractions. This grid never optimizes over arbitrary curves.
"""
from fractions import Fraction as Q
from math import isqrt

zero, m, one = Q(0), Q(1, 2), Q(1)


def threshold(t):
    return 1/(t*t + t - Q(1, 4))


def variance(u, x=zero):
    """Variance for G_u plus a terminal addition of width x <= 1-u."""
    q = 1-u
    base = Q(37, 192) - q*q*(Q(7, 8)-q+q*q/4)
    return base + (u*u/2+Q(3, 8))*x*x-x**4/4


def sqrt_box(y):
    unit = 2**128
    r = isqrt(y.numerator*unit**2//y.denominator)
    lo, hi = Q(r, unit), Q(r+1, unit)
    assert lo**2 <= y < hi**2
    return lo, hi


def scales(D, cube, eps, q, w):
    assert cube**3 == D
    terms = [(cube, cube), sqrt_box(w)]
    if q:
        terms.append(sqrt_box(D/q))
    if eps:
        terms.append(tuple(q+t for t in sqrt_box(D/eps)))
    low, high = (min(xs) for xs in zip(*terms))
    cap = min(w, D/(eps*q)) if eps*q else w
    assert 0 < low <= high <= 2*low
    return low, min(low, cap), high, min(high, cap)


def targets(L, J, q):
    # M, anchored L1, W1, squared W2, fourth power of W4, Winf
    return L, L, L**2+J*q, L**3+J**2*q, L**5+J**4*q, L+J


def curve(u, x, nodes):
    path = [zero]
    first = second = zero
    for a, b in zip(nodes, nodes[1:]):
        g = 1 + (m < b <= u) + (1-x < b)
        assert 1 <= g <= 2
        p = path[-1]
        r = p+(b-a)*g
        first += (b-a)*(p+r)/2
        second += (b-a)*(p*p+p*r+r*r)/3
        path.append(r)
    v = second-first**2
    assert v == variance(u, x)
    return first-path[nodes.index(m)], v, path, first


def moment(values, nodes, j):
    total = zero
    for a, b, p, r in zip(nodes, nodes[1:], values, values[1:]):
        avg = (abs(p)**j if p == r else
               (r*abs(r)**j-p*abs(p)**j)/((j+1)*(r-p)))
        total += (b-a)*avg
    return total


def compare(tau, u, x, lam, cap, delta):
    nodes = sorted({zero, m, tau, u, 1-x, one})
    d0, v, base, avg0 = curve(tau, zero, nodes)
    d1, V, trial, avg1 = curve(u, x, nodes)
    if V > cap:
        return None
    cost = d0-d1+lam*(V-v)
    assert cost >= 0 and (cost == 0) == (tau == u and x == 0)
    if cost > delta:
        return None
    diff = [r-p for p, r in zip(base, trial)]
    anchored = [diff[-1]-d for d in diff]
    centered = [d-avg1+avg0 for d in diff]
    mass = sum(abs(r-p) for p, r in zip(diff, diff[1:]))
    return (mass, moment(anchored, nodes, 1), moment(centered, nodes, 1),
            moment(centered, nodes, 2), moment(centered, nodes, 4),
            max(map(abs, centered)))


def grid(H, R):
    """Return (bar_tau, lambda, tau) triples with known rational switches."""
    cases = set()
    for w in (H**4, H**2, H, 2*H, Q(1, 8)):
        bar = m+w
        for lam in (zero, (1-H)*threshold(bar), threshold(bar)):
            cases.add((bar, lam, bar))
        interior = m+w/2
        cases.add((bar, threshold(interior), interior))
        for lam in (Q(2), 2*(1+H), Q(3), 1/H):
            cases.add((bar, lam, m))
    for q in (zero, R**2, R, 2*R, Q(1, 4)):
        bar = 1-q
        for lam in (zero, Q(4, 7), (1-R)*threshold(bar), threshold(bar)):
            cases.add((bar, lam, bar))
        for tau in (bar-R, bar-R**2, (bar+m)/2):
            cases.add((bar, threshold(tau), tau))
    return sorted(cases)


def study(bar, lam, tau, D, cube):
    q, w, z = 1-tau, bar-m, tau-m
    assert m <= tau <= bar <= one
    if tau == bar:
        assert lam <= threshold(bar)
    elif tau == m:
        assert lam >= threshold(m)
    else:
        assert lam == threshold(tau)
    cap = variance(bar)
    delta = D*(1+lam)
    eps = abs(1-lam/threshold(tau))/(1+lam)
    L, J, Lhi, Jhi = scales(D, cube, eps, q, w)
    required = set()
    s = L/8
    if q < L/2:
        # Near the peak a deletion alone is feasible.
        required.add((tau-s, zero))
    else:
        # Compensate for a terminal addition only if the cap requires it.
        u = tau
        if variance(tau, s) > cap:
            lo, hi = m, tau
            assert variance(lo, s) <= cap
            for _ in range(96):
                mid = (lo+hi)/2
                if variance(mid, s) <= cap:
                    lo = mid
                else:
                    hi = mid
            assert variance(lo, s) <= cap < variance(hi, s)
            u = lo
        required.add((u, s))
        # Either the deletion or the addition fits at the split.
        t = tau-J/8 if z >= J/8 else tau+J/8
        assert t <= bar
        required.add((t, zero))

    # Probe the upper estimates with other widths, including off-scale choices.
    probes = set()
    for a in (J/2, J, 2*J, L/2, L, 2*L):
        if a <= z:
            probes.add((tau-a, zero))
        if tau+a <= one:
            probes.add((tau+a, zero))
            probes.add((tau, a))
    small, large = targets(L, J, q), targets(Lhi, Jhi, q)
    examples = []
    passed = 0
    for u, x in sorted(required | probes):
        assert m <= u <= 1-x
        row = compare(tau, u, x, lam, cap, delta)
        if (u, x) in required:
            assert row is not None
            examples.append(row)
        if row is not None:
            passed += 1
            for value, lower, p in zip(row, small, (1, 1, 1, 2, 4, 1)):
                assert value <= 32**p*lower
    # Bounds are only diagnostics on this grid. Use the less favorable end
    # of each rational box for both the upper and lower comparisons.
    for vals, upper, p in zip(zip(*examples), large, (1, 1, 1, 2, 4, 1)):
        assert max(vals)*256**p >= upper
    return passed, len(required)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable the checks.')
    types = [0, 0, 0, 0]
    total = required = 0
    for n in range(2, 7):
        H, R = Q(1, 2**(3*n)), Q(1, 2**(2*n))
        for bar, lam, tau in grid(H, R):
            kind = (0 if lam < threshold(bar) else
                    1 if tau == bar else 2 if tau > m else 3)
            types[kind] += 1
            a, b = study(bar, lam, tau, H**2, R)
            total += a
            required += b
    print(f'{sum(types)} rational budgets in the reflected band [1,2]')
    print(f'Active, boundary, interior free, minimal switches: {types}')
    print(f'{required} required perturbations, {total} feasible within-budget comparisons')
    print('Slope, anchored L1, W1, squared W2, fourth power of W4 and Winf passed.')
