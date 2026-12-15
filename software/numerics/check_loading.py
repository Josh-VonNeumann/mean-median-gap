"""Exact finite checks of the variance-premium problem for X uniform on [0,2].

All arithmetic uses fractions. The search ranges over a finite set of
slope functions and loadings. It tests identities, dominance and a family
of perturbations, without certifying general optimality or asymptotics.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

zero, one, m = F(0), F(1), F(1, 2)


def target(tau):
    """Pairs (right endpoint, slope) in reflected ranks."""
    assert m <= tau <= one
    pieces = [(m, one)]
    if tau > m:
        pieces.append((tau, 2*one))
    if tau < one:
        pieces.append((one, one))
    return tuple(pieces)


def reverse(g):
    left = [zero] + [x for x, _ in g[:-1]]
    return tuple(reversed([(1-x, y) for x, (_, y) in zip(left, g)]))


def moments(g):
    """Exact moments of the continuous primitive, including signed changes."""
    x = y = mean = second = zero
    for t, slope in g:
        assert x < t
        h = t-x
        z = y+slope*h
        mean += h*(y+z)/2
        second += h*(y*y+y*z+z*z)/3
        if t == m:
            median = z
        x, y = t, z
    assert x == one
    return mean, second-mean**2, median


@lru_cache(None)
def price(g):
    """Return base cost and variance from payments in original loss ranks."""
    assert all(1 <= slope <= 2 for _, slope in g)
    mean, variance, median = moments(reverse(g))
    retained = 2*m-median
    direct = retained+mean
    a, v, b = moments(g)
    assert direct == 1-(a-b) and variance == v
    return direct, variance


def gamma(tau):
    return (tau**2+tau-m**2)/2


def rate(tau):
    return 1/(2*gamma(tau))


@lru_cache(None)
def potential(tau, t):
    """Integrate (min(t,s)-ts) G_tau(s) in s on each affine piece."""
    acc = prev = zero
    for end, slope in target(tau):
        x = min(end, max(t, prev))
        acc += slope*((1-t)*(x*x-prev*prev)/2
                      + t*((1-x)**2-(1-end)**2)/2)
        prev = end
    return acc


@lru_cache(None)
def compare(tau, g):
    """Compute the dual residual independently of the cost and variance."""
    star = target(tau)
    nodes = sorted({x for x, _ in star+g})
    diff = []
    prev = residual = zero
    for end in nodes:
        f = (next(y for x, y in g if x >= end)
             - next(y for x, y in star if x >= end))
        diff.append((end, f))
        mid = (prev+end)/2
        # The potential is quadratic on this interval, c is affine.
        integral = (potential(tau, prev)+4*potential(tau, mid)
                    + potential(tau, end))/6
        term = f*(end-prev)*(integral-gamma(tau)*(int(mid > m)-mid))
        assert term >= 0
        residual += term
        prev = end
    w2sq = moments(diff)[1]
    base, v = price(star)
    other, V = price(g)
    delta = other-base
    assert 2*gamma(tau)*delta == v-V+w2sq+2*residual
    return delta, V-v, w2sq, residual


def clipped_grid():
    ranks = (m, F(9, 16), F(5, 8), F(3, 4), F(7, 8), F(63, 64), one)
    levels = [(t, price(target(t))[1]) for t in ranks]
    assert all(v < w for (_, v), (_, w) in zip(levels, levels[1:]))
    # A slack ceiling can admit variances strictly above the peak.
    levels.append((one, F(1, 3)))
    assert rate(one) == F(4, 7) and rate(m) == 2
    for t in ranks[:-1]:
        assert potential(t, t)/(1-t) == gamma(t)
    trials = [(rate(t), t) for t in ranks]
    trials += [(zero, one), (F(1, 3), one), (F(3), m), (F(100), m)]
    # Five independent cells. Also include each exact candidate and all ties
    # in the clipping rule, even when its cut is outside the search mesh.
    knots = (F(1, 8), m, F(5, 8), F(7, 8), one)
    grid = [tuple(zip(knots, ys))
            for ys in product((one, F(3, 2), 2*one), repeat=len(knots))]
    grid.extend(target(t) for t in ranks if t not in knots)
    checks = above_peak = 0
    for rank_cap, ceiling in levels:
        for lam, free_rank in trials:
            tau = min(rank_cap, free_rank)
            base, v = price(target(tau))
            assert v <= ceiling
            eps = 1-2*lam*gamma(tau)
            assert (eps == 0 or (eps > 0 and tau == rank_cap)
                    or (eps < 0 and tau == m))
            for g in grid:
                other, V = price(g)
                if V > ceiling:
                    continue
                delta, dv, w2sq, residual = compare(tau, g)
                loss = other + lam*V - (base + lam*v)
                energy = w2sq+2*residual
                assert loss == eps*delta + lam*energy
                if eps >= 0:
                    assert eps*delta >= 0 and loss >= lam*energy
                else:
                    assert dv >= 0
                    assert loss == rate(m)*energy + (lam-rate(m))*dv
                assert loss >= 0 and (loss == 0) == (w2sq == 0)
                checks += 1
                above_peak += int(V > F(37, 192))
    assert above_peak > 0
    print(f'{len(levels)} ceilings, {len(trials)} loadings, {len(grid)} distinct slope functions')
    print(f'{checks} feasible comparisons, including {above_peak} above peak variance')


def deletion(tau, lam, s):
    """Remove one slope unit just left of the optimizing switch."""
    q = 1-tau
    other = target(tau-s)
    delta, dv, w2sq, residual = compare(tau, other)
    loss = delta + lam*dv
    assert dv < 0 and delta == q*s+s*s/2
    assert w2sq == q*s*s+s**3/3-delta**2
    assert residual == q*s*s/4+s**3/3
    eps = 1-2*lam*gamma(tau)
    assert loss == eps*delta + lam*(3*q*s*s/2+s**3-delta**2)
    assert eps >= 0 and eps*q == 0
    cost_scale = (eps+q+s)*s*s
    assert cost_scale/8 <= loss <= 2*cost_scale
    assert (q+s)*s*s/8 <= w2sq <= (q+s)*s*s
    # Before centering, the absolute payment change has a plateau.
    mean = moments(reverse(target(tau)))[0] - moments(reverse(other))[0]
    assert mean == s*(tau-s/2) and mean >= s/2


def transition():
    offsets = [F(1, 2**k) for k in (3, 6, 12, 24, 48)]
    regimes = [(one, rate(one))]
    for a in offsets:
        regimes.extend([(one, rate(one)*(1-a)), (1-a, rate(1-a))])
        assert a/2 <= rate(1-a)-rate(one) <= 2*a
    sizes = [F(1, 2**k) for k in (4, 6, 8, 12, 20, 24, 32, 48, 64)]
    for tau, lam in regimes:
        for s in sizes:
            deletion(tau, lam, s)
    print(f'{len(regimes)*len(sizes)} deletions below, at and above the critical loading')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable the checks.')
    clipped_grid()
    transition()
    print('All rational checks passed.')
