"""Grid checks of the lower constructions in Sections 3.2 and 3.3.

Each orientation uses 25 switch distances q, six variance tolerances e
and 16 gap budgets delta. Analytic integration on each affine piece
yields the moments. The Decimal arithmetic rounds the calculations.
"""
from decimal import Decimal as D, getcontext
from collections import Counter
from functools import lru_cache
getcontext().prec = 55
zero, one, m, quarter = map(D, ('0', '1', '.5', '.25'))
tol = D('1e-31')
counts = Counter()


def curve(q, orientation, plus=(zero, zero), minus=(zero, zero), extra=(zero, zero)):
    """orientation +1 is the lower branch and -1 the reflected upper."""
    tau = 1-q
    nodes = sorted({zero, one, m, tau, *plus, *minus, *extra})
    assert nodes[0] == zero and nodes[-1] == one
    x = y = avg = second = mean_y = zero
    ys = [zero]
    for a, b in zip(nodes, nodes[1:]):
        size = b-a
        middle = m < b <= tau
        g0 = 1 + int(middle if orientation == 1 else not middle)
        f = int(plus[0] < b <= plus[1])+int(extra[0] < b <= extra[1])-int(minus[0] < b <= minus[1])
        g = g0 + orientation*f
        assert 1 <= g <= 2, (q,orientation,plus,minus,a,b,tau,g,g0,f)
        X, Y = x+size*g, y+size*f
        if b == m:
            median_y = Y
        avg += size*(x+X)/2
        second += size*(x*x+x*X+X*X)/3
        mean_y += size*(y+Y)/2
        x, y = X, Y
        ys.append(y)
    return second-avg*avg, median_y-mean_y, nodes, [u-mean_y for u in ys]


def metrics(row):
    _, _, nodes, ys = row
    first = second = zero
    for a, b, x, y in zip(nodes, nodes[1:], ys, ys[1:]):
        first += (b-a)*(abs(x+y) if x*y >= 0 else (x*x+y*y)/abs(x-y))/2
        second += (b-a)*(x*x+x*y+y*y)/3
    return first, second.sqrt(), max(map(abs, ys))


@lru_cache(None)
def exact(q, s, delta, divisor):
    """Each exact-variance row is shared by all six variance tolerances."""
    v = curve(q, s)[0]
    tau = 1-q
    d = min(delta, tau-m)
    base = d.sqrt()
    ell = d/(32*(q+base))
    rows = []

    def balance(name, maker, upper):
        low, high = zero, upper
        left = maker(low)[0]-v
        right = maker(high)[0]-v
        assert left*right < 0
        for _ in range(115):
            x = (low+high)/2
            row = maker(x)
            if (row[0]-v)*left > 0:
                low = x
            else:
                high = x
        assert abs(row[0]-v) <= tol
        assert -tol <= row[1] <= delta+tol
        rows.append((name, metrics(row)))

    balance('endpoint', lambda x: curve(q, s, (zero, x*base), (tau-ell, tau)), one)
    if 0 < q < quarter and delta <= q*q:
        ell = min(q, (delta/q).sqrt())/divisor
        balance('adjacent', lambda x: curve(q, s, (tau, tau+ell), (tau-x*ell, tau)), D(8))
    return v, rows


def run(q, s, delta, e, divisor):
    v, exact_rows = exact(q, s, delta, divisor)
    rows = list(exact_rows)
    tau = 1-q
    c = m.sqrt()/4
    if e and q:
        if q >= quarter:
            ell = c*e.sqrt()
            d = q-(q*q-ell*ell).sqrt()
            row = curve(q, s, (zero, ell), extra=(tau, tau+d))
            name = 'gap-fixed far'
        else:
            ell = c*min(q, (e/q).sqrt())
            d = (q*q+2*q*ell-ell*ell).sqrt()-q
            row = curve(q, s, (tau, tau+ell), (tau-d, tau))
            name = 'gap-fixed near'
        assert abs(row[1]) <= tol and abs(row[0]-v) <= e+tol
        rows.append((name, metrics(row)))
    for name, _ in rows:
        counts[name] += 1
    L = min(q+delta.sqrt(), (tau-m+e).sqrt())
    if q:
        L = min(L, ((delta+e)/q).sqrt())
    scale = [L*L, L*L.sqrt(), L]
    return [max(row[j] for _, row in rows)/den for j, den in enumerate(scale)]


qs = [zero]+[D(10)**(-D(k)/4) for k in range(2, 21)]+list(map(D, ['.25','.3','.4','.45','.4999']))
ds = [D(10)**(-D(k)/2) for k in range(18, 3, -1)]+[one/16]
es = list(map(D, ['0','1e-9','1e-6','1e-4','1e-3']))+[one/16]
for divisor in (32, 64):
    counts.clear()
    print('Adjacent-interval coefficient c0 = 1/'+str(divisor))
    answers = [run(q, s, delta, e, divisor) for s in (1,-1) for q in qs for delta in ds for e in es]
    assert len(answers) == 4800 and min(map(min, answers)) > 0
    print('Independent grid with 2 orientations, 25 q, 16 delta and 6 e values')
    print('4800 budgets passed at absolute tolerance 1e-31 using 55-digit Decimal')
    print('Exact-variance candidates reused across e. Candidate uses by family')
    for key in sorted(counts):
        print(key, counts[key])
    print('Minima of best constructed ratios W1/L^2, W2/L^(3/2), Winf/L')
    print(' '.join(format(min(a), '.8E') for a in zip(*answers)))
