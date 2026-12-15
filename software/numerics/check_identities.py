"""Exact polynomial and rational-function identities from Section 4 and Supplement S4.2.

Integrate the quantiles themselves, independently of the kernel calculation.
Breakpoints must be in increasing order. Center after taking moments.
Requires SymPy. This checks algebra, not the optimization arguments.
"""
from sympy import Integer, Rational, cancel, diff, symbols

H = Rational(1, 2)
q, t, x, w, y, d, rho = symbols("q t x w y d rho", real=True)


def moments(points, slopes):
    assert len(points) == len(slopes) + 1
    level = first = second = Integer(0)
    at_median = None
    for start, stop, slope in zip(points, points[1:], slopes):
        if start == H:
            at_median = level
        width = stop - start
        end = level + slope * width
        first += width * (level + end) / 2
        second += width * (level**2 + level*end + end**2) / 3
        level = end
    assert at_median is not None
    return cancel(first - at_median), cancel(second - first**2)


def verify(label, actual, expected):
    residual = cancel(actual - expected)
    if residual != 0:
        raise ValueError((label, residual))
    print("OK", label)


def compare(ranks, base, other):
    gap, var = moments(ranks, base)
    gap2, var2 = moments(ranks, other)
    _, distance2 = moments(ranks, [a-b for a, b in zip(base, other)])
    return var, var2-var, gap-gap2, distance2


peak = Rational(37, 192)
V, change, deficit, cost = compare([0, H, 1-2*q, 1-q, 1], [1, 2, 2, 1], [1, 2, 2-t, 2])
a, b, c = (3*t-1)/2, (4*t**2-3*t+1)/3, (4*t**2+14*t-3)/3
verify("moving variance", V, peak-q**2*(Rational(7, 8)-q+q**2/4))
verify("moving variance difference", change, q**2*(q*c-a*(Rational(7, 4)+q**2*(1+a))))
verify("moving deficit", deficit, q**2*a)
verify("moving squared W2", cost, q**3*(b-q*a**2))

V, change, deficit, cost = compare([0, x, H, 1-x, 1], [1, 1, 2, 2], [2, 1, 2, 2-t])
verify("peak variance", V, peak)
verify("peak variance difference", change, x**2*((5-7*t)/8+x*(2*t+t**2)/3-x**2*(1+t)**2/4))
verify("peak deficit", deficit, x**2*(1+t)/2)
verify("peak squared W2", cost, x**3*((1+t**2)/3-x*(1+t)**2/4))

# The extra payment slope is one on (y-w/2, y+w/2).
V, change, deficit, _ = compare([0, y-w/2, y+w/2, H, 1], [1, 1, 1, 2], [1, 2, 1, 2])
verify("loaded extra cost", deficit + rho*w, (y+rho)*w)
verify("loaded variance increment", change, 5*w*y/4-w*y**2+w**2*(y-y**2)-w**3/4)
fixed = cancel(change.subs(y, d/w-rho))
slope = diff(fixed, w)
verify("curvature at fixed cost", diff(slope, w), -2*d**2/w**3-2*rho*(1+rho)-3*w/2)
verify("largest width", slope.subs(d, rho*w+w**2/2), rho*(w**2-Rational(5, 4)))
verify("smallest width", slope.subs(d, (rho+H)*w-w**2/2), (1+2*w)*(1-2*w-rho*(1+2*w))/4)
