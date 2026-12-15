"""Numerical check of two-threshold competitors at a prescribed variance.

K denotes kappa in the manuscript. Run with Python 3 and mpmath 1.3.0. All logarithms are natural.
The ratios compare a feasible squared distance to the threshold integral
and to the explicit asymptotic equivalent in Proposition B.1. This computation does not certify optimality.
"""

from mpmath import mp

mp.dps = 70


def check(p, K, log_budget):
    """Use u = log(1/t) and v = log(1/s) for the two cutoffs."""
    p, K = mp.mpf(p), mp.mpf(K)
    delta = mp.exp(-log_budget)

    def moments(u):
        # G = (psi - psi(t))_+ on (0, 1/2). Substitute x = t exp(-w).
        t, L = mp.exp(-u), 2*p + u
        a = mp.exp(u/p) / L

        def integral(i, j):
            # Integral of x^i psi(x)^j from 0 to t, including j=p=2.
            z = (i + 1 - j/p)*L
            return t**(i + 1) * a**j * L * mp.exp(z) * mp.expint(j, z)

        first = integral(0, 1)
        mass = first - t*a
        cross = integral(0, 2) - a*first
        square = cross - a*mass
        rank = integral(1, 1) - t*t*a/2
        return mass, cross, square, rank

    half = mp.log(2)
    a_half = mp.exp(half/p) / (2*p + half)
    mean = mp.mpf("0.5") + moments(half)[0]

    def quantities(u, v):
        # Q - P is G_t(1-x) on the right and K G_s(x) on the left.
        m_right, cross, n_right, rank_right = moments(u)
        m_left, _, n_left, rank_left = moments(v)
        gap = m_right + K*m_left
        distance2 = n_right + K*K*n_left - gap**2
        cov = cross + (1 - a_half - mean)*m_right - rank_right
        cov += K*(rank_left - mean*m_left)
        return gap, distance2, distance2 - 2*cov

    def equations(u, v):
        gap, distance2, variance_change = quantities(u, v)
        return mp.log(gap/delta), variance_change/distance2

    def cutoff(mass):
        start = -mp.log(mass)*p/(p - 1)
        return mp.findroot(lambda u: mp.log(moments(u)[0]/mass), start)

    if p == 2:
        w = cutoff(delta)
        target = 2*min(1, K*K)*moments(w)[1]
        leading = min(mp.mpf(1), K*K) / log_budget
        # The smaller mass can be exponentially smaller than delta.
        u0 = (w + 2*p)*max(1, K**-2) - 2*p
        v0 = (w + 2*p)*max(1, K*K) - 2*p
    else:
        theta = (p - 2)/(p - 1)
        c = 1/(1 + ((p - 1)/K**(2 - theta))**(1/theta))
        u0, v0 = cutoff(c*delta), cutoff((1 - c)*delta/K)
        target = 2*moments(u0)[1]
        leading = (2*(p-1)/(p-2) * p**(-1/(p-1)) * (c*delta)**theta
                   * mp.mpf(log_budget)**(-p/(p-1)))

    u, v = mp.findroot(equations, (u0, v0))
    gap, distance2, change = quantities(u, v)
    gap_error, variance_error = abs(gap/delta - 1), abs(change/distance2)
    assert min(u, v) > half and distance2 > 0
    assert max(gap_error, variance_error) < mp.mpf("1e-48")
    return distance2, distance2/target, distance2/leading, gap_error, variance_error


if __name__ == "__main__":
    print("p    K  log(1/delta)            W2^2   W2^2 / threshold    W2^2 / leading")
    max_gap = max_var = 0
    for p in (2, 3, 4):
        for K in (0.5, 2):
            for d in (25, 100, 1000, 10000):
                w2, ratio, explicit, eg, ev = check(p, K, d)
                max_gap, max_var = max(max_gap, eg), max(max_var, ev)
                print(f"{p}  {K:3g}  {d:12}  {mp.nstr(w2, 8):>14}  {mp.nstr(ratio, 11):>18} {mp.nstr(explicit, 11):>17}")
    print("Maximum relative deficit error", mp.nstr(max_gap, 4))
    print("Maximum absolute variance change divided by W2^2", mp.nstr(max_var, 4))
