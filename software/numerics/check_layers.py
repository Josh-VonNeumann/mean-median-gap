"""Exact examples for X uniform on [0,1], median 1/2, and 0 <= I' <= 1.

Integrate payment schedules in the original loss coordinates. The candidate
is a layer from q = 1-tau to m. Distances use centered payment differences.
All inequalities on the selected finite grids are rational checks only.
"""
from fractions import Fraction as Q
from itertools import product

zero, m, one = Q(0), Q(1, 2), Q(1)
critical = Q(4, 3)


def schedule(nodes, slopes):
    """Integrate a slope vector and compute retained median plus mean payment."""
    y = mean = second = zero
    Y = [y]
    for u, v, g in zip(nodes, nodes[1:], slopes):
        z = y + g*(v-u)
        mean += (v-u)*(y+z)/2
        second += (v-u)*(y*y+y*z+z*z)/3
        y = z
        Y.append(y)
    assert len(Y) == len(nodes)
    base = m - Y[nodes.index(m)] + mean
    return base, second-mean**2, [y-mean for y in Y]


def layer(tau):
    """Base cost and variance computed from the layer width."""
    w = tau-m
    return m-(m*m-(1-tau)**2)/2, w**3/3 + w*w/2 - (w*w/2+w/2)**2


def loading(tau):
    # The reciprocal is twice the weighted integral of slope on [m,tau].
    return 1/(tau*tau-m*m)


def compare():
    ranks = [m, m+Q(1, 256), Q(5, 8), Q(3, 4), Q(7, 8), one]
    caps = [(t, layer(t)[1]) for t in ranks] + [(one, Q(1, 12))]
    rates = [(zero, one), (critical/2, one)] + [(loading(t), t) for t in ranks[1:]]
    assert layer(one)[1] == Q(5, 192) and loading(one) == critical
    assert loading(Q(3, 4)) == Q(16, 5)
    nodes = sorted({zero, m, one, Q(3, 4)} | {1-t for t in ranks})
    menus = []
    for slopes in product((zero, m, one), repeat=len(nodes)-1):
        cost, v, _ = schedule(nodes, slopes)
        menus.append((cost, v))
    tests = feasible = supported = 0
    for cap_t, cap in caps:
        for lam, free in rates:
            tau = min(cap_t, free)
            base, v = layer(tau)
            direct = schedule(nodes, [int(1-tau < t <= m) for t in nodes[1:]])
            assert direct[:2] == (base, v) and v <= cap
            assert (v == 0) == (cap == 0)
            assert base+lam*v < m if cap else base+lam*v == m
            # A zero cap admits only the zero payment. No finite multiplier
            # supports this endpoint. For a positive cap, the multiplier
            # is the extra loading needed to support a binding interior cut.
            if cap:
                mu = loading(tau)-lam if cap_t < free else zero
                assert mu >= 0 and mu*(cap-v) == 0
                gamma = (tau*tau-m*m)/2
                if tau < one:
                    assert 2*(mu+lam)*gamma == 1
                else:
                    assert 2*(mu+lam)*gamma <= 1
            ties = 0
            for cost, V in menus:
                tests += 1
                excess = cost-base + lam*(V-v)
                if cap:
                    assert excess+mu*(V-v) >= 0
                    supported += 1
                if V <= cap:
                    assert excess >= 0
                    feasible += 1
                    ties += int(excess == 0)
            assert ties == 1
    print('Uniform [0,1], median 1/2, band [0,1], critical loading 4/3, peak 5/192')
    print(f'{len(rates)} loadings, {len(caps)} caps including zero, {len(menus)} schedules')
    print(f'{tests} comparisons, {feasible} feasible, {supported} multiplier inequalities')


def norms(nodes, slopes):
    gap, w22, centered = schedule(nodes, slopes)
    mass = absolute = zero
    for a, b, f, u, v in zip(nodes, nodes[1:], slopes, centered, centered[1:]):
        mass += (b-a)*abs(f)
        absolute += (b-a)*(abs(u+v) if u*v >= 0 else (u*u+v*v)/abs(u-v))/2
    return gap-m, w22, mass, absolute, max(map(abs, centered))


def fixed_variance(x, diffuse):
    """Scale a transfer by its nonzero variance root in the amplitude."""
    tau = Q(3, 4)
    q = 1-tau
    width, height, d = ((q, x, q*(x/2-3*x*x/32)) if diffuse else
                        (x, one, x*x/(2*q)+x**3))
    nodes = sorted({zero, width, q, q+d, m, one})
    star = [int(q < t <= m) for t in nodes[1:]]
    move = [height*int(t <= width)-int(q < t <= q+d) for t in nodes[1:]]
    base, v = layer(tau)
    raw = [g+f for g, f in zip(star, move)]
    # V(I+rY)-V(I) = r*(V(I+Y)-V(I)-V(Y)) + r^2 V(Y).
    variance_change = schedule(nodes, raw)[1]-v
    r = 1-variance_change/schedule(nodes, move)[1]
    assert Q(1, 8) <= r <= one
    change = [r*f for f in move]
    candidate = [g+f for g, f in zip(star, change)]
    assert all(0 <= g <= 1 for g in candidate)
    cost, V, _ = schedule(nodes, candidate)
    delta, w22, mass, w1, winf = norms(nodes, change)
    assert V == v and cost-base == delta > 0
    # A pure tail addition has excess lam*W2^2 only at the free
    # interior switch. It increases variance, so a binding cap excludes it.
    addition = [height*int(t <= width) for t in nodes[1:]]
    added, new_v, _ = schedule(nodes, [g+f for g, f in zip(star, addition)])
    tail_w22 = schedule(nodes, addition)[1]
    assert new_v > v and added < base
    assert added-base+loading(tau)*(new_v-v) == loading(tau)*tail_w22
    # At tau the layer is optimal both under the binding cap for lam=0
    # and without a cap at lam=16/5. Equal variance keeps both costs aligned.
    for lam in (zero, critical, loading(tau)):
        assert cost+lam*V-(base+lam*v) == delta
    assert Q(1, 2048) <= delta/x**(2 if diffuse else 3) <= 1
    ratios = ((mass**2, w1**2, w22, winf**2) if diffuse else
              (mass**3, w1*w1/mass, w22, winf**3))
    for value in ratios:
        assert delta/256 <= value <= 256*delta


def peak(x):
    nodes = [zero, x, m, one]
    cost, v, _ = schedule(nodes, [zero, one, zero])
    base, vmax = layer(one)
    _, w22, mass, w1, winf = norms(nodes, [-one, zero, zero])
    assert v < vmax and mass == x and x/2 <= winf <= x
    assert x*x/4 <= w1 <= x*x and w22 == x**3/3-x**4/4
    for lam in (zero, critical/2, critical):
        excess = cost-base+lam*(v-vmax)
        assert excess == (1-lam/critical)*x*x/2 + lam*(2*x**3/3-x**4/4)
        size = x**(3 if lam == critical else 2)
        assert size/4 <= excess <= size


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable the checks.')
    compare()
    widths = [Q(1, 2**k) for k in range(5, 24)]
    for x in widths:
        fixed_variance(x, False)
        fixed_variance(x, True)
        peak(x)
    print(f'{2*len(widths)} exact equal-variance transfers, terminal and diffuse')
    print(f'{2*len(widths)} tail additions at loading 16/5, with strictly increased variance')
    print(f'{3*len(widths)} peak deletion costs at zero, half-critical and critical loading')
    print('All rational layer checks passed.')
