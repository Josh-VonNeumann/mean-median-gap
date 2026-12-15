"""Finite numerical checks for lower switches in a power-law slope band.

Use [a,a+1] with a(t)=(1-t)^alpha and the median split. Integrate each
quantile and its square by polynomial antiderivatives. Bracket variance
equality by bisection. Differences of quantiles are piecewise affine.
Decimal arithmetic is rounded. These checks test the constructions,
not a supremum over arbitrary slopes or a proof of an asymptotic rate.
"""
from decimal import Decimal as D, getcontext
from collections import Counter

getcontext().prec = 96
zero, one, m = D(0), D(1), D('0.5')
orders = [one, D('1.5'), D(2), D(4)]  # infinity handled separately
tol = D('1e-44')
steps = 184


def curve(alpha, tau, width=zero, mass=zero, d=zero, at_left=False):
    """Return variance, signed mean-minus-median gap and slope-change primitive."""
    n = alpha+1
    lo = zero if at_left else tau
    hi = lo+width
    height = mass/width if width else zero
    assert 0 <= height <= 1 and m <= tau-d <= tau <= 1
    assert hi <= (m if at_left else one)
    nodes = sorted({zero, m, tau-d, tau, lo, hi, one})
    mean = second = level = zero
    primitive = [zero]
    for u, v in zip(nodes, nodes[1:]):
        # With x=1-t the translated quantile on this piece is c-s*x-x^n/n.
        # The same additive constant is omitted on all pieces and both curves.
        s = D(int(m < v <= tau-d)) + height*int(lo < v <= hi)
        assert 0 <= s <= 1
        c = level+s*(1-u)
        x, y = 1-u, 1-v

        def moment(j):
            return (x**(j+1)-y**(j+1))/(j+1)

        p, r, w = moment(1), moment(2), moment(n)
        mean += c*(v-u)-s*p-w/n
        second += (c*c*(v-u)-2*c*s*p+s*s*r-2*c*w/n
                   +2*s*moment(n+1)/n+moment(2*n)/(n*n))
        level += s*(v-u)
        if v == m:
            median = level-y**n/n
        primitive.append(level-max(zero, min(v, tau)-m))
    return second-mean**2, mean-median, nodes, primitive


def norms(nodes, primitive):
    """Directly integrate the centered piecewise affine difference."""
    widths = [b-a for a, b in zip(nodes, nodes[1:])]
    mu = sum(w*(a+b)/2 for w, a, b in zip(widths, primitive, primitive[1:]))
    Y = [a-mu for a in primitive]
    values = [sum(abs(b-a) for a, b in zip(Y, Y[1:]))]
    for j in orders:
        p = j+1

        def integral(x, y):
            if x == y:
                return abs(x)**j
            return (y*abs(y)**j-x*abs(x)**j)/(p*(y-x))

        values.append(sum(w*integral(a, b) for w, a, b in zip(widths, Y, Y[1:]))**(1/j))
    return values+[max(map(abs, Y))]


def candidate(alpha, tau, v, gap, delta, width, x, at_left):
    def trial(d):
        return curve(alpha, tau, width, x, d, at_left)

    lo, hi = zero, 4*x
    assert trial(lo)[0] > v > trial(hi)[0]
    for _ in range(steps):
        mid = (lo+hi)/2
        if trial(mid)[0] > v:
            lo = mid
        else:
            hi = mid
    V, Dg, nodes, Y = trial(hi)
    assert trial(lo)[0] > v >= V and v-V < tol
    assert 0 < gap-Dg <= delta
    values = norms(nodes, Y)
    assert abs(values[0]-x-hi) < tol
    return values


def run(alpha, q, k, delta, counts):
    tau = 1-q
    v, gap = curve(alpha, tau)[:2]
    # k=R_tau/q. Two distinct changes can control different Wasserstein orders.
    flat = k**3 < delta < q**3
    if delta <= k**3:
        regime, L = 'small', (delta/k).sqrt()
    elif flat:
        L = delta**(one/3)
        ell = min(q, delta/(k*k))
        regime = 'partial tilt' if ell < q else 'full tilt'
    else:
        regime, L = 'large', q+delta.sqrt()
    counts[regime] += 1
    scales = [L]
    for j in orders:
        if flat and j < 2:
            scales.append(delta.sqrt()*ell**(1/j-m))
        else:
            scales.append(L**(1+1/j))
    scales.append(L)

    at_left = delta >= q*q
    if delta >= q**3:
        x = (delta.sqrt() if at_left else q)/32
    else:
        x = L/32
    rows = [candidate(alpha, tau, v, gap, delta, x, x, at_left)]
    if flat:
        x = (delta/ell).sqrt()/32
        rows.append(candidate(alpha, tau, v, gap, delta, ell, x, False))
    ratios = [max(column)/scale for column, scale in zip(zip(*rows), scales)]
    # Broad diagnostics for this grid only. They are not theorem constants.
    assert min(ratios) > D('1e-6') and max(ratios) < 12
    return len(rows), ratios


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable the checks.')
    counts, rows, nroots = Counter(), [], 0
    for alpha in (1, 2):
        for exponent in (3, 5, 7, 9, 11):
            q = one/2**exponent
            k = q**(alpha+1)/(alpha+2)
            for delta in (k**3/16, k**3, k*k*(k*q).sqrt(), k*k*q,
                          k*q*q, q**3, q*q*q.sqrt(), q*q, 4*q*q):
                number, ratios = run(alpha, q, k, delta, counts)
                nroots += number
                rows.append(ratios)
    print('Power bands with alpha=1,2 and q=2^{-3,-5,-7,-9,-11}')
    print(f'{len(rows)} budgets, {nroots} variance brackets, {steps} bisections each')
    print('96-digit Decimal arithmetic, absolute variance residual below 1e-44')
    for regime, count in counts.items():
        print(f'{regime}: {count} budgets')
    print('Best constructed distances divided by predicted scales on this grid')
    for name, col in zip(('slope', 'W1', 'W3/2', 'W2', 'W4', 'Winf'), zip(*rows)):
        print(f'{name:5}   min {min(col):.6E}   max {max(col):.6E}')
