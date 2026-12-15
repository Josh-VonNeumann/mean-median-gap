"""Rational sign brackets for the terminal transfer in Supplement S2.

The lower slope is a = p on (0,m) and zero elsewhere, with b = a + 1.
Integrate piecewise affine quantiles at two explicit deletion widths.
Continuity gives a root between them. The script also checks the two peak variances in Section 6.3.
The uniform estimates require the written proofs.
"""
from fractions import Fraction as Q
from math import isqrt


def moments(widths, heights):
    """Mean and variance under a uniform rank, by integration on each piece."""
    mu = second = Q(0)
    for w, a, b in zip(widths, heights, heights[1:]):
        mu += w * (a + b) / 2
        second += w * (a*a + a*b + b*b) / 3
    return mu, second - mu*mu


def check(m, z, case):
    t = m + z
    q = 1 - t
    p = int(case != "expansion")
    gamma = (t*t - (1-p)*m*m) / 2
    if case == "cap":
        # Here gamma*z > z^(3/2), so L_* = sqrt(z).
        delta, x = z, Q(1, 2*isqrt(z.denominator))
        assert (2*x)**2 == z and gamma > 2*x
    elif case == "cube":
        # Choose the budget to make the cubic scale exactly z.
        delta, x = z**3 / gamma, z/2
        assert delta < z and gamma*delta == (2*x)**3 and (2*x)**2 < z
    else:
        assert case == "expansion"
        delta, x = z*z, z/4
    first, second = x*x/(2*q), x**3/(6*gamma*q)
    radius = z**3/100 if not p else second/2
    lo, hi = first + second - radius, first + second + radius
    assert 0 < lo < hi < min(x, z) and x < q
    for d in (lo, hi):
        # Slopes after m are (1,1,0,0) before and (1,0,0,1) after transfer.
        widths = (m, z-d, d, q-x, x)
        a, b = p*m, p*m + z
        base = (Q(0), a, b-d, b, b, b)
        alt = (Q(0), a, b-d, b-d, b-d, b-d+x)
        diff = [v-u for u, v in zip(base, alt)]
        mu, var = moments(widths, base)
        nu, new_var = moments(widths, alt)
        shift, w2sq = moments(widths, diff)
        gap = mu - nu
        assert gap == -shift == q*d + (d*d - x*x)/2
        assert new_var - var == w2sq + d**3/3 - 2*gamma*gap
        # The gap increases with d. The oscillation is x throughout [lo,hi].
        assert 0 < gap <= delta
        winf = max(abs(v-shift) for v in diff)
        assert x/2 <= winf <= x < x+d <= 2*x
        if d == lo:
            assert new_var > var
        else:
            assert new_var < var
            assert winf**3 <= 8*w2sq and w2sq <= 2*gamma*min(delta, z)


def coverage_example():
    """Section 6.3. Use reflected ranks for a uniform loss on [0,2]."""
    m, ceiling, loading = Q(1, 2), Q(3, 32), Q(1, 8)
    for a, vmin, vpeak, critical in [
        (1, Q(1, 12), Q(37, 192), Q(4, 7)),
        (0, Q(0), Q(5, 48), Q(2, 3)),
    ]:
        # At the peak, the slope changes from a to 2 at m.
        assert moments((Q(1),), (Q(0), Q(a)))[1] == vmin
        points = (Q(0), a*m, a*m + 2*(1-m))
        assert moments((m, 1-m), points)[1] == vpeak
        gamma_one = a*m*m/2 + 1-m*m
        assert 1/(2*gamma_one) == critical
        assert vmin < ceiling < vpeak and 0 < loading < critical
    print("Coverage example: both variance ceilings bind at 3/32 and loading 1/8.")


if __name__ == "__main__":
    coverage_example()
    powers = (10, 12, 16, 20, 24, 32, 48, 64)
    for k in powers:
        z = Q(1, 1 << k)
        for m in (Q(1, 2), Q(1, 3)):
            check(m, z, "cap")
            check(m, z, "cube")
        check(Q(1, 3), z, "expansion")
    print("z = 2^(-k) for k in", powers)
    print("Positive lower slope before m = 1/2 or 1/3: 16 sqrt(z) and 16 cubic cases.")
    print("Band [0,1], m = 1/3, x = z/4: 8 two-term deletion brackets of radius z^3/100.")
    print("40 variance brackets and 80 endpoint checks passed in rational arithmetic.")
