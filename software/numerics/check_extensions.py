"""Exact finite tests of the tail criterion and variance premium.

Quantiles are integrated directly on affine pieces. Rational bisection
brackets variance equality. These numerical tests do not prove asymptotics.
"""
from fractions import Fraction as F

m, tau, q = F(1, 2), F(3, 4), F(1, 4)
widths = [F(1, 2**k) for k in (8, 12, 16, 20, 24)]


def stats(cuts, slope):
    """Anchor Q at zero and return E Q, Var Q and Q(m)."""
    y = mean = second = prev = F(0)
    for t in sorted({m, F(1), *cuts}):
        w = t-prev
        z = y+w*slope(t)
        mean += w*(y+z)/2
        second += w*(y*y+y*z+z*z)/3
        if t == m:
            median = z
        prev, y = t, z
    return mean, second-mean**2, median


def tail(family, x):
    # Band [a,a+1], a=1 on (tau,1) only in the positive-tail case.
    positive = family == 'positive'
    gamma = ((tau if positive else tau**2)-m**2)/2

    def base(t):
        return int(m < t <= tau or (positive and t > tau))

    E, v, Qm = stats([tau], base)
    if positive:
        left, right, height, hi = tau, tau+x, 1, 2*x
    elif family == 'terminal':
        left, right, height, hi = 1-x, 1, 1, x*x/q
    else:
        left, right, height, hi = tau, 1, x, q*x

    def trial(d):
        def change(t):
            return height*int(left < t <= right)-int(tau-d < t <= tau)

        cuts = [tau-d, tau, left, right]
        mean, V, median = stats(cuts, lambda t: base(t)+change(t))
        _, W22, _ = stats(cuts, change)
        gap = (E-Qm)-(mean-median)
        # Integrate omega F separately. Above m the weight is
        # (1-t)(t-tau)/2 in the positive case and -(tau-t)_+^2/2 otherwise.
        residual = d**3/6
        if positive:
            residual += q*(x*x+d*d)/4-x**3/6
        assert residual >= 0
        assert 2*gamma*gap == v-V+W22+2*residual
        return V-v, gap, W22

    lo = F(0)
    assert trial(lo)[0] > 0 > trial(hi)[0]
    for _ in range(72):
        mid = (lo+hi)/2
        if trial(mid)[0] > 0:
            lo = mid
        else:
            hi = mid
    err, gap, W22 = trial(hi)
    size = x**3 if family == 'terminal' else x*x
    assert trial(lo)[0] > 0 and 0 <= -err <= size/10**6
    assert 0 < 2*gamma*gap <= 12*size-err
    assert W22 >= height**2*(right-left)**3/12


def premium(s):
    # Uniform loss on [0,2]. Work in original (unreflected) ranks.
    a, v, y = stats([], lambda t: 1+int(t <= m))
    b, V, z = stats([s], lambda t: 1+int(s < t <= m))
    _, W22, _ = stats([s], lambda t: -int(t <= s))
    critical = F(4, 7)
    assert v == F(37, 192) and V < v
    assert 1-((1-y)+a+critical*v) == F(5, 336)
    assert W22 == s**3/3-s**4/4
    for rate in (0, critical/2, critical*(1-s), critical, 2*critical):
        direct = (1-z+b+rate*V)-(1-y+a+rate*v)
        eps = 1-rate/critical
        # In reflected ranks T_1(1-d)=d(7/8-d) on the deleted interval.
        linear = eps*s*s/2+2*rate*s**3/3
        assert direct == linear+rate*W22 == eps*s*s/2+rate*s**3*(1-s/4)
        if eps >= 0:
            size = eps*s*s+s**3
            assert size/8 <= direct <= size
        else:
            assert direct < 0


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable the checks.')
    for family in ('positive', 'terminal', 'diffuse'):
        for width in widths:
            tail(family, width)
        print(f'{family}: {len(widths)} variance brackets, 72 rational bisections each')
    for width in widths:
        premium(width)
    print(f'{5*len(widths)} direct cost comparisons including critical and supercritical rates')
    print('All rational checks passed.')
