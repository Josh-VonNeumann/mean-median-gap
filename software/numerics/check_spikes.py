"""Exact checks for the fixed infinite spike band, with q_1 = 1/16.
The finite grid illustrates the two-weight example in Supplement S1.1.
"""
from fractions import Fraction as F

m = F(1, 2)


def variance(spikes, tau, x=0, d=0):
    """Integrate the piecewise affine quantile for the retained spikes."""
    cuts = sorted({F(0), m, tau-d, tau, 1-x, F(1),
                   *(t for pair in spikes for t in pair)})
    y = first = second = F(0)
    for u, v in zip(cuts, cuts[1:]):
        a = sum(lo < v <= hi for lo, hi in spikes)
        g = a + (m < v <= tau-d) + (1-x < v)
        assert 0 <= a <= 1 and a <= g <= a+1
        z = y+(v-u)*g
        first += (v-u)*(y+z)/2
        second += (v-u)*(y*y+y*z+z*z)/3
        y = z
    return second-first**2


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable the checks.')
    print('Infinite spike band, q = 2^(-e), delta = q^10')
    print('Lower bounds refer to the constructed slope error / sqrt(delta/k).')
    spikes = []
    for n in range(1, 6):
        e = 4*3**(n-1)
        q = F(1, 2**e)
        tau, delta = 1-q, q**10
        spikes.append((tau, tau+q*q))
        # For subsequent radii r=q^3,q^9,..., successive r^p have
        # ratio at most q^(6p). Each spike has length r^2 and 1-t <= r.
        length = q**6/(1-q**12)
        weighted = q**9/(1-q**18)
        k = (q**2-q**3/2, q**2-q**3/2+weighted/q)
        kp = (q**3/2, q**3/2+length)
        assert q*q/2 <= k[0] <= k[1] <= q*q
        assert q**3/2 <= kp[0] <= kp[1] < k[0]
        # Both scales select their square-root term. Their ratio
        # squared lies between 1/q and 2/q, including all later spikes.
        assert delta <= kp[0]**3 and delta/kp[0] <= q*q
        assert 1/q <= k[0]/kp[1] <= k[1]/kp[0] <= 2/q

        x = F(1, 8*2**(7*e//2))  # q^(7/2)/8
        v = variance(spikes, tau)
        for sign, d in [(1, x*x/(2*q)), (-1, (x*x+delta)/(2*q))]:
            assert 0 < x < q and 0 < d < tau-m
            gap = q*d + d*d/2 - x*x/2
            assert 0 < gap <= delta
            # The omitted slope is common to both curves. Its only
            # effect on the variance difference is a cross term.
            # K(t,s) <= 1-s, and the slope change has mass x+d.
            dv = variance(spikes, tau, x, d)-v
            assert sign*dv > 2*(x+d)*weighted
        # Continuity brackets an exact root for the infinite band.
        # The gap increases with d and the slope error is at least x.
        power = e//2-4
        assert x*x*k[0]/delta > F(2)**(2*power)
        print(f'n={n}  e={e:3}  variance bracket passed  ratio > 2^({power})')
    print('Five exact rational brackets. All tail bounds passed.')
