"""Additional spot checks for Sections 3.3, 4 and 6.2.

Run with python3 -I ExactChecks.py. Uses only the standard library.
Integrals use exact rational arithmetic on each affine segment. These finite
tests do not establish existence of the roots or the general stability bounds.
"""

from fractions import Fraction as F


HALF = F(1, 2)
PEAK = F(37, 192)
WIDTHS = tuple(F(1, n) for n in (4, 5, 8, 13, 16, 41, 100, 1024))


def ramp(u, a):
    return max(u - a, F(0))


def moments(f, knots):
    """Integrate f and its square from the values at consecutive knots."""
    cuts = sorted({F(0), HALF, F(1), *knots})
    assert cuts[0] == 0 and cuts[-1] == 1
    mean = second = F(0)
    for a, b in zip(cuts, cuts[1:]):
        left, right = f(a), f(b)
        mean += (b - a) * (left + right) / 2
        second += (b - a) * (left**2 + left * right + right**2) / 3
    return mean, second - mean**2


def compare(ref, alt, knots):
    """Variance, variance change, signed deficit and centered W2 squared."""
    mu, v = moments(ref, knots)
    nu, w = moments(alt, knots)
    gap_loss = (mu - ref(HALF)) - (nu - alt(HALF))
    _, w2sq = moments(lambda u: alt(u) - ref(u), knots)
    return v, w - v, gap_loss, w2sq


def peak(u):
    return u + ramp(u, HALF)


def moving(q, t):
    def ref(u):
        return peak(u) - ramp(u, 1 - q)

    def alt(u):
        return peak(u) - t * ramp(u, 1 - 2*q) + t * ramp(u, 1 - q)

    v, dv, loss, dist = compare(ref, alt, (1 - 2*q, 1 - q))
    a, b, c = (3*t - 1)/2, (4*t*t - 3*t + 1)/3, (4*t*t + 14*t - 3)/3
    assert v == PEAK - q**2 * (F(7, 8) - q + q**2/4)
    assert dv == q**2 * (q*c - a * (F(7, 4) + q*q*(1 + a)))
    assert loss == q**2 * a
    assert dist == q**3 * (b - q*a*a)
    return dv


def fixed(x, t):
    def alt(u):
        return 2*u - ramp(u, x) + ramp(u, HALF) - t*ramp(u, 1 - x)

    v, dv, loss, dist = compare(peak, alt, (x, 1 - x))
    assert v == PEAK
    assert dv/x**2 == (5 - 7*t)/8 + x*(2*t + t*t)/3 - x**2*(1 + t)**2/4
    assert loss == x**2 * (1 + t)/2
    assert dist == x**3 * ((1 + t*t)/3 - x*(1 + t)**2/4)
    return dv


def deletion(s, loading):
    """Compute cost from the original payment and retention for X = 2u."""
    def cost(payment):
        mean, variance = moments(payment, (s,))
        median_retention = 1 - payment(HALF)
        return median_retention + mean + loading * variance

    base = cost(lambda u: 2*u - ramp(u, HALF))
    changed = cost(lambda u: u - ramp(u, HALF) + ramp(u, s))
    assert changed - base == (1 - 7*loading/4)*s**2/2 + loading*(s**3 - s**4/4)
    if loading == F(4, 7):
        assert 1 - base == F(5, 336)


def orientations(q, k):
    """Use d = k*ell to make both gap-preserving interval lengths rational."""
    ell = 2*q*(1 - k)/(1 + k*k)
    d = k * ell
    e = 32*q*ell**2  # c_1^2 = 1/32 in the band [1,2]
    assert 0 < d < ell and 32*ell**2 <= q**2 and e <= F(1, 16)
    tau = 1 - q
    assert q*d + d**2/2 == q*ell - ell**2/2

    def lower(u):
        return peak(u) - ramp(u, tau)

    def lower_alt(u):
        return lower(u) + 2*ramp(u, tau) - ramp(u, tau - d) - ramp(u, tau + ell)

    def upper(u):
        return peak(u) + u - ramp(u, q)

    def upper_alt(u):
        return upper(u) + 2*ramp(u, q) - ramp(u, q - ell) - ramp(u, q + d)

    _, dl, gl, _ = compare(lower, lower_alt, (tau - d, tau, tau + ell))
    _, du, gu, _ = compare(upper, upper_alt, (q - ell, q, q + d))
    assert gl == gu == 0
    assert 0 < dl <= e and 0 < -du <= e


def run():
    if not __debug__:
        raise RuntimeError("Run without Python optimization so the assertions execute.")
    for w in WIDTHS:
        changes = [moving(w, F(1, 3) + F(i, 24)) for i in range(5)]
        assert changes[0] > 0 > changes[-1]
        changes = [fixed(w, F(i, 4)) for i in range(5)]
        assert changes[0] > 0 > changes[-1]
    print("Section 4 passed for 40 moving and 40 fixed parameter pairs.")
    print("Both families passed all 8 variance sign brackets apiece.")

    for n in (2, 3, 8, 64):
        for loading in map(F, ("0", "1/8", "4/7", "5/7", "2")):
            deletion(F(1, n), loading)
    print("Section 6.2 passed for 20 deletion and loading pairs, including the critical loading.")
    print("The saving relative to no insurance at the critical loading is 5/336.")

    for n in range(201):
        q = F(n, 400)
        _, left = moments(lambda u: peak(u) - ramp(u, 1-q), (1-q,))
        _, right = moments(lambda u: peak(u) + min(q,u), (q,))
        assert left - PEAK == -q**2 * (F(7,8) - q + q*q/4)
        assert right - PEAK == q**2 * (F(5,8) - q*q/4)
    print("Figure 1 variance coordinates passed at 201 rational switch distances on each branch.")
    print("The lower-branch variance is also the one used in Figure 2.")

    for q in WIDTHS[1:]:
        for k in (F(7, 8), F(15, 16), F(63, 64)):
            orientations(q, k)
    print("Section 3.3 passed for 21 paired lower and upper branch perturbations.")
    print("Each preserves the gap. Original variance rises below the peak and falls above it.")
    print("All computations used exact fractions. These checks apply only to the tested cases.")


if __name__ == "__main__":
    run()
