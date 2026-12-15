"""Exact diagnostics for the loading window in the uniform loss example.

Use reflected ranks, m=1/2 and 1 <= g <= 2, with width bound h=1.
The test integrates piecewise affine payment curves over each rank interval.
The finite grids test specific competitors and cannot certify suprema.
All comparisons use fractions, including powered Wasserstein distances.
"""
from fractions import Fraction as Q
from math import isqrt

zero, one, m = Q(0), Q(1), Q(1, 2)
peak, floor = Q(37, 192), Q(1, 12)
lambda_c, lambda_a = Q(4, 7), Q(2)
# Numerical guardrails for this grid only, in the order returned by trial.
ratio_denominators = (16, 32, 128, 2048, 262144, 32)


def power(lo, hi, j):
    """Mean of the absolute j-th power along a line from lo to hi."""
    if lo == hi:
        return abs(lo)**j
    return (hi*abs(hi)**j - lo*abs(lo)**j) / ((j+1)*(hi-lo))


def trial(tau, lo, hi, sign, lam):
    """Perturb G_tau on (lo,hi). Return cost, ceiling data and errors."""
    nodes = sorted({zero, m, one, tau, lo, hi})
    assert zero <= lo < hi <= one and m <= tau <= one
    curves = [[zero], [zero]]
    means, variances, gaps = [], [], []
    for j, path in enumerate(curves):
        mean = second = zero
        for left, right in zip(nodes, nodes[1:]):
            width = right-left
            slope = 1 + (m < right <= tau) + j*sign*(lo < right <= hi)
            assert 1 <= slope <= 2
            a = path[-1]
            b = a + width*slope
            path.append(b)
            mean += width*(a+b)/2
            second += width*power(a, b, 2)
        means.append(mean)
        variances.append(second-mean**2)
        gaps.append(mean-path[nodes.index(m)])
    diff = [y-x for x, y in zip(*curves)]
    centered = [u-(means[1]-means[0]) for u in diff]
    # Anchor at rank zero after reversing the reflected coordinates.
    raw = [diff[-1]-u for u in diff]

    def moment(path, j):
        return sum((b-a)*power(x, y, j)
                   for a, b, x, y in zip(nodes, nodes[1:], path, path[1:]))

    v, V = variances
    cost = gaps[0]-gaps[1] + lam*(V-v)
    err = (hi-lo, moment(raw, 1), moment(centered, 1),
           moment(centered, 2), moment(centered, 4), max(map(abs, centered)))
    return cost, v, V, err


def post_threshold(H, beta, slack):
    # beta=1/lambda_a-1/lambda. Here H^2=delta/lambda.
    lam = 1/(m-beta)
    delta = lam*H**2
    assert lam >= lambda_a
    J = H if not beta else min(H, H**2/beta)
    sq = min(H**2, slack)
    u = Q(isqrt(sq.numerator), isqrt(sq.denominator))
    assert u**2 == sq
    w = min(J, slack)
    assert 0 < w <= u <= H
    # Check endpoint additions and an addition immediately after the split.
    s, z = u/8, w/8
    samples = []
    for lo, hi in [(zero, s), (one-s, one), (m, m+z)]:
        cost, v, V, errors = trial(m, lo, hi, 1, lam)
        assert v == floor < V <= min(peak, floor+slack)
        assert 0 < cost <= delta
        # For G_m=1 the first variation of variance is t(1-t).
        var_linear = (hi**2-lo**2)/2-(hi**3-lo**3)/3
        gap_loss = (hi**2-lo**2)/2-(hi-lo if lo >= m else 0)
        assert V-v == var_linear + errors[3]
        assert cost == gap_loss+lam*(var_linear+errors[3])
        samples.append(errors)
    scales = (u, u, u**2+w, u**3+w**2, u**5+w**4, u+w)
    for values, target, den in zip(zip(*samples), scales, ratio_denominators):
        assert target/den <= max(values) <= 2*target


def free_ceiling(tau, L):
    """Deletion at a free switch and a ceiling exactly equal to its variance."""
    q, s = one-tau, L/8
    lam = 1/(tau*tau+tau-Q(1, 4))
    assert lambda_c <= lam < lambda_a and tau-s >= m
    cost, v, V, errors = trial(tau, tau-s, tau, -1, lam)
    assert floor <= V < v <= peak and (v == peak) == (q == 0)
    assert 0 < cost <= L**2*(q+L)
    deficit = q*s+s**2/2
    assert cost == lam*(3*q*s**2/2+s**3-deficit**2)
    scales = (L, L, L*(q+L), L**2*(q+L), L**4*(q+L), L)
    for value, target, den in zip(errors, scales, ratio_denominators):
        assert target/den <= value <= 2*target
    if q > 0:
        # A sufficiently short addition is in the band, but exceeds the cap.
        _, v0, V0, _ = trial(tau, tau, tau+min(q, s), 1, lam)
        assert v0 == v < V0


def active_ceiling(H, eps):
    """A fixed binding switch and a varying distance from the free optimum."""
    tau, q = Q(3, 4), Q(1, 4)
    delta = q*H**2
    lam = (1-eps)/(tau*tau+tau-Q(1, 4))
    assert lambda_c < lam < Q(16, 17)
    width = min(H, delta/(eps*q))
    s = width/8
    cost, v, V, errors = trial(tau, tau-s, tau, -1, lam)
    assert floor < V < v < peak
    deficit = q*s+s**2/2
    assert cost == eps*deficit + lam*(3*q*s**2/2+s**3-deficit**2)
    assert delta/256 <= cost <= delta
    for value, j in zip(errors, (1, 1, 1, 2, 4, 1)):
        assert (width/64)**j <= value <= width**j


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable the checks.')
    post = free = active = 0
    for n in range(3, 11):
        root = Q(1, 2**n)
        H = root**2
        for beta in (zero, H**2, H, root, Q(1, 6), Q(1, 4), m-H):
            for slack in (one, peak-floor, H, H**2, H**4):
                post_threshold(H, beta, slack)
                post += 1
        for tau in (m+H, Q(3, 4), one-root, one-H, one):
            free_ceiling(tau, H)
            free += 1
        for eps in (H**2, H, root, Q(1, 4)):
            active_ceiling(H, eps)
            active += 1
    # At the minimum ceiling any positive addition is infeasible.
    for lam in (lambda_a, Q(3)):
        _, v, V, _ = trial(m, m, m+Q(1, 1024), 1, lam)
        assert v == floor < V
    print('Uniform loss, exact rational computations in the reflected band [1,2]')
    print(f'{post} budgets at or above lambda_a, {3*post} additions')
    print('Slope, mean raw error, W1, squared W2, fourth power of W4 and Winf')
    print(f'{free} free-switch deletions at the exact variance ceiling')
    print(f'{active} active-ceiling deletions below the free switch')
    print('Minimum-ceiling exclusions and all scale comparisons passed.')
