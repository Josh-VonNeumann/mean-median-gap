"""Rational tests for Section 5 of Sharp stability and loss of uniformity.

Run python3 -I TailChecks.py using only the standard library. Each interval
uses an affine slope a + b*t. The primitive has degree at most two and the
potential has degree at most three. Exact polynomial integrals check finite
examples, leaving the analytic proofs to handle the full parameter ranges.
"""
from fractions import Fraction as R
from functools import lru_cache

if not __debug__:
    raise SystemExit("Run without optimization to enable all assertions.")


def area(coef, left, right):
    return sum(c * (right**k - left**k) / k for k, c in enumerate(coef, 1))


def moments(slopes, split):
    """Mean gap and variance by integrating the primitive and its square."""
    y = mean = second = R(0)
    at_split = None
    for left, right, a, b in slopes:
        c = b / 2
        d = y - a*left - c*left**2
        if split == left:
            at_split = y
        mean += area((d, a, c), left, right)
        second += area((d*d, 2*d*a, a*a+2*d*c, 2*a*c, c*c), left, right)
        y = d + a*right + c*right**2
    assert at_split is not None
    return mean-at_split, second-mean**2


def potential(slopes):
    """Direct integration of the kernel K(t,s) against an affine slope."""
    @lru_cache(None)
    def value(t):
        out = R(0)
        for left, right, a, b in slopes:
            if left < t:
                out += (1-t)*area((0, a, b), left, min(t, right))
            if right > t:
                out += t*area((a, b-a, -b), max(t, left), right)
        return out
    return value


def evaluate(m, tau, kind, start, end, height, d):
    """Return variance change, gap deficit and centered squared distance."""
    q = 1-tau
    assert 0 <= d <= tau-m and tau <= start < end <= 1 and 0 < height <= 1
    cuts = sorted({R(0), m/2, m, tau-d, tau, start, end, 1-q/3, R(1)})
    base, change, rival = [], [], []
    for left, right in zip(cuts, cuts[1:]):
        t = (left+right)/2
        if kind == 'power':
            a, b = R(1), R(-1)
        else:
            # Includes a flat segment just beyond the switch, even with a positive tail.
            a = R(1, 3) if t < m/2 else R(0)
            if kind == 'adjacent' and t > 1-q/3:
                a += R(3, 4)
            b = R(0)
        g = a + int(m < t < tau)
        f = height*int(start < t < end) - int(tau-d < t < tau)
        assert a <= g + f <= a+1
        base.append((left, right, g, b))
        change.append((left, right, f, R(0)))
        rival.append((left, right, g+f, b))
    gap, v = moments(base, m)
    other, w = moments(rival, m)
    gain, dist = moments(change, m)
    assert other - gap == gain and dist > 0
    T = potential(base)
    gamma = T(tau)/q
    assert gamma > 0
    weighted = R(0)
    for l, r, f, _ in change:
        if f == 0:
            continue
        mid = (l+r)/2
        # All nonzero changes here are above the split. Simpson is exact on cubics.
        vals = [f*(T(t) - gamma*(1-t)) for t in (l, mid, r)]
        assert min(vals) >= 0
        weighted += (r-l)*(vals[0] + 4*vals[1] + vals[2])/6
    assert 2*gamma*(gap-other) == v-w + dist + 2*weighted
    return w-v, gap-other, dist


def three_rows():
    """Use rational parametrizations to match the gap exactly in all three rows."""
    count = 0
    for m in (R(1, 5), R(1, 2), R(4, 5)):
        for part in (R(1, 4), R(1, 2), R(7, 8)):
            tau = m + (1-m)*part
            q = 1-tau
            for ell in (8, 12, 17, 26):
                u = R(1, 2**ell)
                k = 1-u
                x1 = 2*q*(1-k)/(1+k*k)
                x2 = 2*q*u/(1-u*u)
                x3 = 2*u + u*u
                rows = [
                    ('adjacent', tau, tau+x1, R(1), 2*x1, k*x1),
                    ('terminal', 1-x2, R(1), R(1), x2*x2/q, u*x2),
                    ('diffuse', tau, R(1), x3, q*x3, q*u),
                ]
                for kind, start, end, height, cap, root in rows:
                    args = m, tau, kind, start, end, height
                    assert 0 < root <= cap
                    assert evaluate(*args, R(0))[0] > 0
                    assert evaluate(*args, cap)[0] < 0
                    dv, deficit, _ = evaluate(*args, root)
                    assert deficit == 0 and dv > 0
                    count += 1
    print(f'Proposition 5.1 passed {count} variance brackets and {count} exact gap matches.')


def disappearing_floor():
    """A fixed power band realizes positive but vanishing normalized tail mass."""
    count = 0
    for m in (R(1, 5), R(1, 2), R(4, 5)):
        for n in (5, 8, 12, 17, 26):
            q = R(1, 2**n)
            tau, rho = 1-q, q/3
            args = m, tau, 'power', tau, R(1), rho
            assert evaluate(*args, R(0))[0] > 0
            dv, deficit, _ = evaluate(*args, rho*q)
            assert dv < 0 and deficit == (rho+rho**2)*q**2/2
            count += 1
    print(f'Corollary 5.1 passed {count} variance brackets for a(t) = 1-t.')


def reflected_upper():
    """Test the exact weight needed in Section 5.2 against a stronger invalid one."""
    count = 0
    beta, eta = R(1, 2), R(1, 2)
    eff = min(eta**3*beta/4, beta**2/8)
    m, t = eta, R(3, 4)
    for n in (12, 16, 23, 32):
        q = R(1, 2**n)
        tau, eps = 1-q, q
        # Reflected optimizer = 1 on the outer intervals, 0 in the middle.
        # Add eps there in the rival. S is the sum of both oriented slopes.
        S = [(R(0), m, R(2), R(0)), (m, tau, eps, R(0)), (tau, R(1), R(2), R(0))]
        phi = potential(S)
        D = phi(tau)/q
        assert D == m*m + eps*(tau*tau-m*m)/2 + tau*q
        inc = D - phi(t)/(1-t)
        assert inc == (tau-t)*(eps/2+(1-eps/2)*q/(1-t))
        d = min(t, tau-t, 1-t)
        assert eff*q*d/2 <= (1-t)*inc/D < eff*(1-t)*(tau-t)
        count += 1
    print(f'The reduced weight held in {count} reflected examples where the full pointwise weight fails.')


if __name__ == '__main__':
    three_rows()
    disappearing_floor()
    reflected_upper()
