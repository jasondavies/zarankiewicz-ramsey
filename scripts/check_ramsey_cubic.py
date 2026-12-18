"""Exact coefficient checks for the variable-deletion Ramsey estimates.

Requires SymPy. No floating-point approximations or parameter sampling.
"""

from math import comb

from sympy import Poly, symbols


def check_cubic():
    """Verify the rational tangent choice and the polynomial checks in CubicPolynomial.lean."""
    q, r, s, x, z, t, u = symbols("q r s x z t u")
    n = q**2 + q + 1 - r
    a = n - r*(q+1) + q + 1
    L = q + 1 - r + s
    B = 2*L*(q+1)*a - n*L*(L+1) + s*(s+1)*a - a*(a-1)
    C = -q + 2*r + s**2 + 5*s
    G = 4*(r-s-4)*B - q*C**2
    H = (G - q*(3*q**2 - 4*r**3)).subs({q: (r+1)*x, s: x-z}).expand()
    parts = [H.coeff(z, 0), H.subs(z, 1)-H.subs(z, 0),
             *(-H.coeff(z, j) for j in (2, 3, 4))]
    assert (H - parts[0] - z*parts[1] -
            sum((z-z**j)*parts[j] for j in (2, 3, 4))).expand() == 0
    for i, part in enumerate(parts):
        expanded = (256*part).subs(r, (3*x**2+u-4)/4).subs(x, 7+t)
        f = Poly(expanded, t, u)
        assert min(f.coeffs()) > 0 and f.TC() > 0
        print("P", i, "terms", len(f.terms()), "min", min(f.coeffs()), "constant", f.TC())

    for low, high in [(17, 21), (22, 49), (50, 279)]:
        values = []
        for order in range(low, high+1):
            root = 0
            while 4*(root+1)**3 <= 3*order**2:
                root += 1
            slope = 1 if order <= 21 else 2 if order <= 49 else order//(root+1)
            assert 1 <= slope and root > slope+4 and 2*slope+2 <= root and 2*root <= order
            values.append(G.subs({q: order, r: root, s: slope}))
        assert min(values) > 0
        print(low, high, "minimum G", min(values))


def check_discriminant():
    # Set q = 6 p^3. The two rounding errors x and y belong to [0, 1).
    z, x, y = symbols("z x y")
    p = 3 + z
    q, r, s = 6*p**3, 3*p**2 - x, 2*p - y
    n = q**2 + q + 1 - r
    a = n - r*(q+1) + q + 1
    L = q + 1 - r + s
    B = 2*L*(q+1)*a - n*L*(L+1) + s*(s+1)*a - a*(a-1)
    C = -q + 2*r + s**2 + 5*s
    G = Poly(4*(r-s-4)*B - q*C**2, z, x, y)
    assert G.degree_list() == (8, 4, 4)

    # Substitute x = X/(1+X), y = Y/(1+Y) and clear (1+X)^4 (1+Y)^4.
    # Each x^i contributes X^i (1+X)^(4-i), and likewise for y.
    minima = []
    for k in range(9):
        coeffs = [
            sum(c * comb(4-i, b-i) * comb(4-j, d-j)
                for (degree, i, j), c in G.terms() if degree == k and i <= b and j <= d)
            for b in range(5) for d in range(5)
        ]
        assert min(coeffs) > 0
        minima.append(min(coeffs))
    print("Minimum coefficient at each z degree from 0 to 8", minima)


def check_small():
    for lo, hi, s in [(17, 21, 1), (22, 49, 2), (50, 93, 4), (94, 161, 5)]:
        values = []
        for q in range(lo, hi+1):
            r = 0
            while 4*(r+1)**3 <= 3*q*q:
                r += 1
            n = q**2 + q + 1 - r
            a = n - r*(q+1) + q + 1
            L = q + 1 - r + s
            B = 2*L*(q+1)*a - n*L*(L+1) + s*(s+1)*a - a*(a-1)
            C = -q + 2*r + s**2 + 5*s
            assert q <= a and r > s+4 and 0 < 2*L <= 2*q-r
            values.append(4*(r-s-4)*B - q*C**2)
        assert min(values) > 0
        print(lo, hi, "s =", s, "minimum G =", min(values))


def check_intervals():
    # Independent check of the eight polynomials in the proposed interval proof.
    q, r, j, i, v, t, s = symbols("q r j i v t s")
    n = q**2 + q + 1 - r
    a = n - r*(q+1) + q + 1
    m, d = a + j*q, q - r + j + 1
    e = (q+1)*m - d*n
    D = n*d*(d-1) + 2*d*e - m*(m-1)
    R, L = q-r+1, q-r+j+4

    def slack(h, b, H):
        x0 = (2*q-r)*h - (q-1)*a
        return 2*(b-L)*x0 + 2*L*H - h*b*(b+1) - (n-h)*L*(L+1) - h*(h-1)

    A = slack(a, R, (q+1)*a)
    C = slack(a-1, R, q*(a-1)+a) - A + 1
    left, right = (slack(a+u*q, R+i, (q+1)*(a+u*q)) for u in (i, i+1))

    def poly(f):
        return Poly(f, i, v, t, s)

    J = poly(i+v+1)
    Rr = 2*J**2 + poly(10+t)
    Q = Rr**2 + poly(s)
    for name, expr, power, count, constant in [
        ("e", e, 4, 215, 69312), ("n-e", n-e, 4, 153, 14608),
        ("D", D, 6, 363, 132864), ("A", A, 6, 428, 988672),
        ("gap", (q-1)**2-a, 4, 153, 9584), ("C", C, 6, 133, 4544),
        ("left", left, 6, 422, 988672), ("right", right, 6, 422, 928768),
    ]:
        result = poly(0)
        for (u, b, c, d), coeff in Poly(expr, q, r, j, i).terms():
            result += coeff*Q**u*Rr**b*J**c*poly(i)**d*(J+1)**(power-u)
        assert len(result.terms()) == count and result.TC() == constant
        assert min(result.coeffs()) > 0
        print(name, count, constant, "minimum", min(result.coeffs()))


if __name__ == "__main__":
    check_cubic()
    check_discriminant()
    check_small()
    check_intervals()
