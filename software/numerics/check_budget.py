"""Exact gap-preserving perturbations at positive variance tolerance.

Use the three perturbations in Proposition 5.1. Parametrize the deletion
identity over the rationals. Its left side is q*d + d^2/2 and its right
side is the weighted integral of the added slope, with weight 1-t.
Each candidate is integrated on its own affine pieces.
The ratio bounds are diagnostics on this grid only.
"""
from fractions import Fraction as Q


def moments(nodes, slope):
    y = mean = second = median = absolute = maximum = Q(0)
    for a, b in zip(nodes, nodes[1:]):
        w = b-a
        z = y+w*slope(b)
        mean += w*(y+z)/2
        second += w*(y*y+y*z+z*z)/3
        absolute += w*(abs(y+z) if y*z >= 0 else (y*y+z*z)/abs(y-z))/2
        maximum = max(maximum, abs(z))
        if b == Q(1, 2):
            median = z
        y = z
    return mean-median, second-mean*mean, mean, absolute, maximum


def check(family, q, r):
    tau, m = 1-q, Q(1, 2)
    if family == 'adjacent':
        x = 2*q*r/(1+(1-r)**2)  # d/x = 1-r
        d, left, right, height = (1-r)*x, tau, tau+x, 1
    elif family == 'terminal':
        x = 2*q*r/(1-r*r)      # d/x = r
        d, left, right, height = r*x, 1-x, 1, 1
    else:
        x = 2*r+r*r            # d/q = r
        d, left, right, height = q*r, tau, 1, x
    assert m <= tau-d < tau <= left < right <= 1
    assert d*(2*q+d) == height*(right-left)*(2-left-right)
    nodes = sorted({Q(0), m, Q(2, 3), tau-d, tau, left, right, Q(1)})

    def change(t):
        return height*int(left < t <= right)-int(tau-d < t <= tau)

    def slope(t, altered):
        lower = int(family == 'adjacent' or t <= Q(2, 3))
        g = lower+int(m < t <= tau)+altered*change(t)
        assert lower <= g <= lower+1
        return g

    gap, v, *_ = moments(nodes, lambda t: slope(t, False))
    new_gap, V, *_ = moments(nodes, lambda t: slope(t, True))
    _, W22, mean, W1, Winf = moments(nodes, change)
    assert gap == new_gap and mean == 0  # the change is already centered
    mass = sum((b-a)*abs(change(b)) for a, b in zip(nodes, nodes[1:]))
    e = 4*x**(3 if family == 'terminal' else 2)
    assert 0 < V-v <= e  # band width h=1
    scale = x if family == 'diffuse' else x*x
    for ratio in ((V-v)/e, mass/x, W1/scale, W22/(x*scale), Winf/x):
        assert Q(1, 10000) <= ratio <= 8


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable the checks.')
    for name in ('adjacent', 'terminal', 'diffuse'):
        for denominator in (3, 4, 5):
            for k in range(6, 41, 2):
                check(name, Q(1, denominator), Q(1, 2**k))
        print(f'{name}: 54 exact gap equalities with 0 < variance excess <= e')
    print('162 rational cases passed, including slope, W1, squared W2 and Winf checks.')
