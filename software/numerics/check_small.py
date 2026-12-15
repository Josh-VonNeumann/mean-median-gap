"""Finite rational tests of a terminal transfer near minimum variance.

The slope band is [0,1] and m = 1/2. A sign bracket and continuity give
an exact-variance deletion. Distances are measured at the feasible endpoint
of the bracket. Finite bounds below test this construction on the stated
grid only. They neither optimize over slopes nor prove an asymptotic rate.
"""
from fractions import Fraction as Q

M = Q(1, 2)
STEPS = 96


def moments(knots, values):
    """Integrate an affine interpolant and its square."""
    first = second = Q(0)
    for a, b, u, v in zip(knots, knots[1:], values, values[1:]):
        first += (b - a) * (u + v) / 2
        second += (b - a) * (u*u + u*v + v*v) / 3
    return first, second - first**2


def bracket(right, below):
    """Bisect an interval with opposite endpoint tests."""
    left = Q(0)
    assert below(left) and not below(right)
    for _ in range(STEPS):
        mid = (left + right) / 2
        if below(mid):
            left = mid
        else:
            right = mid
    return left, right


def check(z, delta):
    t = M + z
    q = 1 - t
    gamma = (t*t - M*M) / 2
    cube = gamma * min(delta, z)
    x, top = bracket(Q(1), lambda u: (8*u)**3 <= cube)
    assert 0 < x < q and x**3 <= cube/512 < top**3 <= 2*x**3
    mean, v = moments([0, M, t, 1], [0, 0, z, z])
    assert v == z*z * (Q(1, 4) - z/6 - z*z/4)
    assert z*z/5 < v < z*z/4

    def excess(d):
        gap = q*d + (d*d - x*x)/2
        return (x**3 + 2*d**3)/3 + q*d*d - d*x*x - gap**2 - 2*gamma*gap

    leading = x*x/(2*q)
    correction = x**3/(6*gamma*q)
    limit = 2*(leading + correction)
    assert limit < z
    lo, hi = bracket(limit, lambda d: excess(d) > 0)
    assert hi - lo == limit / (1 << STEPS)
    for d in (lo, hi):
        # Compare directly integrated moments with the bisection polynomial.
        knots = [0, M, t-d, t, 1-x, 1]
        base = [0, 0, z-d, z, z, z]
        alt = [0, 0, z-d, z-d, z-d, z-d+x]
        diff = [a-b for a, b in zip(alt, base)]
        mu, var = moments(knots, alt)
        shift, w2sq = moments(knots, diff)
        gap = mean - mu
        assert gap == -shift == q*d + (d*d - x*x)/2
        assert var - v == excess(d) == w2sq + d**3/3 - 2*gamma*gap
        if delta == z*z:
            # Both terms contribute at order z^2. The residual is O(z^3).
            assert correction > z*z/2000
            assert abs(d-leading-correction) < z**3/100
        if d == hi:
            assert var <= v and 0 < gap <= min(delta, z)
        else:
            assert var > v
    # The final iteration above evaluated the feasible width hi.
    slope = x + hi
    winf = max(abs(y - shift) for y in diff)
    assert cube/1024 <= slope**3 <= cube/64
    assert cube/8192 <= winf**3 <= 8*w2sq
    assert cube/16384 <= w2sq <= 2*gamma*gap <= 2*cube


if __name__ == "__main__":
    powers = (3, 6, 9, 12, 18, 24, 36, 48)
    for k in powers:
        z = Q(1, 1 << k)
        for delta in (z**3, z**2, z, Q(1, 1 << (k//2))):
            check(z, delta)
    print("Band [0,1], split 1/2, z = 2^(-k) for k in", powers)
    print("Budgets z^3, z^2, z and 2^(-floor(k/2))")
    print("32 variance brackets, 64 direct endpoint checks, 96 bisections per bracket")
    print("All slope, gap, centered supremum and squared W2 checks passed.")
    print("Two-term deletion check passed at eight points with budget z^2.")
