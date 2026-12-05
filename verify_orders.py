"""Reproduce the finite inequalities in the phase-invariant order theorem.

Run with Python 3 and NumPy. Floating-point eigenvalues only suggest brackets.
All decisions use exact rational arithmetic and outward-rounded enclosures.
"""

from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import comb, factorial

import numpy as np


def elementary(argument, operation):
    """Enclose log or exp of a rational using correctly rounded Decimal calls."""
    argument = F(argument)
    with localcontext() as ctx:
        ctx.prec = 85
        x = Decimal(argument.numerator) / Decimal(argument.denominator)
        func = ctx.ln if operation == "log" else ctx.exp
        return F(func(x.next_minus()).next_minus()), F(func(x.next_plus()).next_plus())


def scale(interval, factor):
    left, right = (endpoint * factor for endpoint in interval)
    return (left, right) if factor >= 0 else (right, left)


def polynomial(coefficients, x):
    value = coefficients[-1]
    denominator = 1
    for coefficient in reversed(coefficients[:-1]):
        denominator *= x.denominator
        value = value * x.numerator + coefficient * denominator
    return F(value, denominator)


def wigner_norm(n):
    """Enclose one half the integral of |exp(-u/2) L_n(u)|."""
    fact = factorial(n)
    laguerre = [(-1)**j * comb(n, j) * (fact // factorial(j)) for j in range(n + 1)]
    primitive = laguerre.copy()
    for j in reversed(range(n)):
        primitive[j] += 2 * (j + 1) * primitive[j + 1]

    index = np.arange(n, dtype=float)
    jacobi = np.diag(2 * index + 1) + np.diag(index[1:], 1) + np.diag(index[1:], -1)
    grid = 2**36
    extrema = [(F((-1)**n), F((-1)**n))]
    previous_right = F(0)
    for suggestion in np.linalg.eigvalsh(jacobi):
        center = F(round(float(suggestion) * grid), grid)
        radius = F(2, grid)
        left, right = center - radius, center + radius
        if left <= previous_right or polynomial(laguerre, left) * polynomial(laguerre, right) >= 0:
            raise ArithmeticError(f"uncertified Laguerre root for n={n}")
        previous_right = right
        mid = scale(elementary(-center / 2, "exp"), polynomial(primitive, center) / fact)
        # |T_n'| <= 1/2 by the displaced-parity representation.
        extrema.append((mid[0] - radius / 2, mid[1] + radius / 2))
    extrema.append((F(0), F(0)))
    lower = upper = F(0)
    for (a, b), (c, d) in zip(extrema, extrema[1:]):
        lower += max(F(0), a - d, c - b)
        upper += max(abs(a - d), abs(b - c))
    return lower, upper


def lower_log_gamma_one_plus(x):
    """Lower Stirling enclosure after shifting by 32; the log(2*pi) cancels."""
    m = 32
    y = m + x
    lower = elementary(factorial(m), "log")[0]
    lower += (y + F(1, 2)) * elementary(y, "log")[0]
    lower -= (m + F(1, 2)) * elementary(m, "log")[1] + x
    lower += 1 / (12 * y) - 1 / (360 * y**3) - F(1, 12 * m)
    return lower - sum(elementary(x + j, "log")[1] for j in range(1, m + 1))


def high_level_certificate():
    n = 64
    last, current = 1, 2 * n + 1
    for k in range(1, 48):
        numerator = (2 * k + 1) * (2 * n + 1) * current + k**3 * last
        next_moment, remainder = divmod(numerator, k + 1)
        assert remainder == 0
        last, current = current, next_moment
    # Independent coefficient formula for the same moment.
    assert current == factorial(48) * sum(comb(48, j) * comb(48 + j, j) * comb(n, j)
                                           for j in range(49))
    assert 50 * current < F(21 * n, 5)**48
    assert 1 / (1 - F(22, 7 * 48)**2 / 6) < F(1001, 1000)
    assert F(21, 20) * F(51, 50) * F(1001, 1000) < F(26, 25)**2
    assert (2 * F(157, 50))**5 * F(2, 7)**7 > F(26, 25)**10
    return current


def main():
    a = F(2, 7)
    gaps = []
    for n in range(2, 64):
        upper_norm = wigner_norm(n)[1]
        log_b = (lower_log_gamma_one_plus(a * n)
                 - a * elementary(factorial(n), "log")[1]
                 - a * n * elementary(a, "log")[1]) / (1 - a)
        lower_gap = log_b - elementary(upper_norm, "log")[1]
        if lower_gap <= 0:
            raise ArithmeticError(f"no positive gap for n={n}")
        gaps.append((lower_gap, n))
    smallest, index = min(gaps)
    print(f"Levels 2 through 63 certified. Smallest lower log gap > "
          f"{int(smallest * 10**8) / 10**8:.8f} (n={index}).")
    print(f"M_48(64) = {high_level_certificate()}")
    print("Every rational comparison for n >= 64 passed.")


if __name__ == "__main__":
    main()
