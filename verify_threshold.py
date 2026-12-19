"""Enclose the one-photon threshold by exact fractions and Decimal intervals.

Use the alternating bounds obtained from Binet's integral, after shifting
the Gamma arguments. Both signs are checked at fixed decimal rationals.
"""
from fractions import Fraction as F
from math import factorial
from verify_orders import elementary


def stirling(x):
    """Bounds for R(x), using successively seven and eight terms."""
    coefficients = (F(1, 12), F(-1, 360), F(1, 1260), F(-1, 1680),
                    F(1, 1188), F(-691, 360360), F(1, 156), F(-3617, 122400))
    top = sum(c / x**(2*j+1) for j, c in enumerate(coefficients[:-1]))
    return top + coefficients[-1] / x**15, top


def residual(a):
    """Enclose log Gamma(1+a) - a log a - (1-a) log(4/sqrt(e)-1)."""
    m = 64
    # Subtract Stirling at m from Stirling at m+a before summation.
    y = m + a
    b0, b1 = stirling(F(m))
    r0, r1 = stirling(y)
    lo, hi = -a + r0 - b1, -a + r1 - b0
    terms = [(F(1), F(factorial(m))), (y + F(1, 2), y),
             (-(m + F(1, 2)), F(m)), (-a, a)]
    terms.extend((F(-1), a+j) for j in range(1, m+1))
    for c, t in terms:
        v, w = sorted(c*x for x in elementary(t, "log"))
        lo += v
        hi += w
    p, q = elementary(F(-1, 2), "exp")
    lo -= (1-a)*elementary(4*q-1, "log")[1]
    hi -= (1-a)*elementary(4*p-1, "log")[0]
    if lo > hi:
        raise ArithmeticError("inverted enclosure")
    return lo, hi


if __name__ == "__main__":
    left = "0.288703377115638"
    right = "0.288703377115639"
    if residual(F(left))[1] >= 0 or residual(F(right))[0] <= 0:
        raise ArithmeticError("one-photon sign check failed")
    print(f"Certified one-photon threshold: {left} < a_* < {right}.")
