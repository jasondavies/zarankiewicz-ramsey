"""Algebra checks for Lemma 2, Theorems 4 and 5 and Section 7.

These SymPy checks cover selected identities and sign estimates. See README.md
for the scope of the independent Lean proofs.
"""

from pathlib import Path

from sympy import Poly, Rational, cancel, symbols


def identity(lhs, rhs=0):
    difference = cancel(lhs - rhs)
    assert difference == 0, difference


def positive(poly):
    """Sufficient certificate on s >= 5/2 and q >= s(s+1)^2."""
    expression = poly.subs(q, threshold + z).subs(s, Rational(5, 2) + t)
    coefficients = Poly(expression, t, z)
    assert coefficients.TC() > 0 and min(coefficients.coeffs()) > 0, coefficients


q, s, u, v, t, z = symbols("q s u v t z")
P, Q, D, E, X = symbols("P Q D E X")
N = q**2 + q + 1


def check_integer_bound():
    r, w = symbols("r w")
    n = N-r
    a = n-r*(q+1)+w
    L = q+1-r+s
    h = a+u
    deficit = s*h-(q-1)*u
    base = 2*L*(q+1)*a-n*L*(L+1)+s*(s+1)*a-a*(a-1)
    slope = q+2*r+s**2+5*s+2-2*w
    identity(2*L*(q+1)*h-n*L*(L+1)+deficit+deficit**2/h-h*(h-1),
             base+slope*u+((q-1)**2/h-1)*u**2)
    four = {r: 4, w: 9, s: 1}
    identity(base.subs(four))
    identity(slope.subs(four), q-2)
    identity(deficit.subs(four), (q-2)*((q-1)**2-h.subs(four)))


def check_seven_equality():
    """Keep both the light remainder and the overlap shortfall in Section 6.3."""
    n = N-7
    a = (q-2)*(q-4)
    h, k = a+u, a+v
    L = q-4
    identity((q+1)*a, a*(L-2)+(n-a)*L)
    identity(2*L*(q+1)*a-n*L*(L+1)+6*a-a*(a-1))

    def slack(b, light, heavy):
        twice = (2*q-7)*(h+heavy)-2*(q-1)*a
        return (2*light*(q+1)*h+(b-light)*twice-heavy*b*(b+1)
                -(n-heavy)*light*(light+1)-h*(h-1))

    for p, c in [(2, 3), (1, 1)]:
        # For z >= 2 the coefficient of the deficiency already suffices.
        assert 2*p >= c
        for i in (-1, 0, 1):
            for d in range(i+2):
                assert (i-3)*(i-2)+p*i*d >= c*d
        b = L-p
        identity(slack(b, L, k)-slack(b, L, h), p*(2*q-7-b-L-1)*(h-k))
    identity(slack(L-2, L, k)+3*v, u*(2*q-10-u)+h-k)
    mid = u*(4*q-16-u)-2*a
    identity(slack(L-1, L, k)+v, mid)
    for end in (2*q-10, 2*q-6):
        identity(mid.subs(u, end), 2*((q-5)**2-3))
    m = a+2*q-3
    identity(2*(q-3)*(q+1)*m-n*(q-3)*(q-2)-m*(m-1), 2*(2*q-7))
    last = slack(q-5, q-3, h)
    identity(last, u*(4*q-7-u)-2*q**2-2*q+12)
    identity(last.subs(u, 2*q-5), 2*(q**2-8*q+11))
    identity(last.subs(u, 2*q-4), 2*(q-6)*(q-2))
    for endpoint in [mid.subs(u, 2*q-10), last.subs(u, 2*q-5), last.subs(u, 2*q-4)]:
        assert min(Poly(endpoint.subs(q, 7+t), t).all_coeffs()) > 0
    # The two-step count excludes all disagreements except possibly at q = 7.
    identity((s*(s+1)**2-s**2)-s**3, s*(s+1))
    assert (7-4)**2 <= 4*3*1 < (8-4)**2


def check_obstructions():
    r = s**2+1
    w = (s+1)*(s**2+s+1-2*s)+3*(s-1)
    identity(w, s**3+3*s-2)
    identity(((N-r)**2-q*((q+1)*(N-2*r)+w)).subs(q, s**3), s**3*(3-2*s))
    identity(r*(s+1)-w, (s-1)**2+2)
    # Two successive complements, in orders v and v².
    ell = symbols("ell")
    d = v**4-ell
    first = (v+1)*(v**2+v+1-2*(v+1-ell))+3*(v-ell)
    nested = (v**2+1)*(v**4+v**2+1-2*(v**2+ell))+first
    identity(nested, v**6+v**3+v-ell*(2*v**2-2*v+3))
    identity(2*(nested-v**6-v**2-1),
             (v-1)*(2*v-1)+(v-1-2*ell)*(2*v**2-2*v+3))
    identity((d+1)*(v**2+1)-nested, v**4-v**3+v**2-v+1+ell*(v**2-2*v+2))
    identity(((N-d-1)**2-q*((q+1)*(N-2*d-2)+nested)).subs(q, v**6),
             d**2-v**6*(nested-v**6-1))


check_integer_bound()
check_seven_equality()
check_obstructions()
print("Square deletion and density identities verified.")

r = s**2 + s + 1
w = r*(s+1)
threshold = s*(s+1)**2
n = N-r
a = (q-s)*(q-s**2)
h, k = a+u, a+v
H, K = (q+1)*h+P, (q+1)*k+Q
R = q+1-r
X0 = (q-r/2)*(h+k)-(q-1)*a
identity(n, (q-s)*(q+s+1))
identity(q*n+a, (q+1)*(N-2*r)+w)
identity(n-a, (q-s)*r)
# D and E denote sums over both sides. The last term is nonpositive.
overlap = (n-1)*(h+k)-(q-1)*(H+K)+q*D-E
identity(overlap, 2*X0-E+D+(q-1)*(D-u-v-P-Q))

h0 = n*q/(q+r)
pair = H**2-n*H-n*h*(h-1)
identity(pair, P**2+(2*(q+1)*h-n)*P-(q+r)*h*(h0-h))
identity((q+r)*(h0-a), s**2*r*(q-s))
identity(2*(q-1)*a/(2*q-r)-h0, (r-2)*a/(2*q-r)-(h0-a))
identity(pair.subs(P, -u), ((q+1-r)*h-(n-a))*(-u)-h*s**2*r*(q-s))
positive((5*(r-2)-14)*(s+2)-14*s**2)
positive(q**2-(a+s*q))
positive(a*s-(s-1)*q**2)
positive(q-s*r)
positive((q+r)*(q+s+1)-(s+2)*q*r)
positive(2*(s**2-1)-r)
positive(8*q-7*w)
print("Degree and range identities verified.")


def F(u, v):
    b, L = R+u/q, R+u/q+s
    heavy, light = a+v, n-a-v
    rows = a+u
    return ((2*b-1)*X0 - heavy*b**2
            + (2*L-1)*((q+1)*rows-X0) - light*L**2 - rows*(rows-1))


A = q-2*s*r+s**2+4*s
identity(F(u, v)+F(v, u),
         A*(u+v)+(q+r-1)*(u**2+v**2)/q**2+4*s*u*v/q)
ell = s-1
p, m = s**2-u/q, v/q
y, b = symbols("y b")
identity((p-b)**2+2*ell*b*y,
         2*ell*p*y-ell**2*y**2+(b-p+ell*y)**2)
identity(q*(y-m)**2+2*ell*p*y-ell**2*y**2,
         2*ell*p*m-ell**2*m**2+2*ell*(p-ell*m)*(y-m)+(q-ell**2)*(y-m)**2)
identity(X0-h*(R+m), (r/2-1)*(u+v)+(2*r-1-w-u)*v/q)
identity(h*(p**2-(p-ell*m)**2)/q, h*v*(2*ell*p-ell**2*m)/q**2)
identity(2*ell*s**2-ell**2*s, s**3-s)
positive(q-ell**2)
positive(q-ell*(s**2+2*s))
positive(r/2-1-(s+Rational(8, 7)))
B = (1-1/s)*(s**3-s)
low = 2*(q-s**2-2*s)-1-2*ell
positive(low)
identity(A-2*ell+B, q-w+s+4)
identity(-(A-2*ell)+low-(4*s**2+s+r-2), q+2*s**3-6*s**2-8*s)
positive(q+2*s**3-6*s**2-8*s)
print("Deviation identities and final coefficient signs verified.")


def condition(q, d):
    return q**2-q*d-d**3


identity(n**2-q*((q+1)*(N-2*r)+w), q*(q+1-w)+(r-1)**2)
identity(q*(q+1-w)+(r-1)**2, (q-s)*(q-threshold))
identity(condition(q, r-1), (q-threshold)*(q+s**2*(s+1)))
identity(condition(t**3, t**2-t/3), t**3/27)
for side in range(2, 1001):
    saving = side**2 - (side+2)//3
    assert condition(side**3, saving) > 0 >= condition(side**3, saving+1)
identity(condition(q, t-1)-(q/2-t)**2-q-(2*t-1)*(t-1), 3*q**2/4-t**3)
thresholds = [next(k for k in range(1, 53) if condition(k, d) > 0)
              for d in range(3, 13)]
assert thresholds == [7, 11, 14, 19, 23, 27, 32, 38, 43, 49]


source = (Path(__file__).resolve().parents[1] / "paper" / "zarankiewicz-ramsey.tex").read_text()


def table_row(label):
    ramsey = source.split(r"\textbf{Corollary 6.}")[1]
    row, = [line for line in ramsey.splitlines() if line.startswith(label + ' &')]
    return [int(x) for x in row.rstrip('\\').split('&')[1:]]


sizes = table_row('$r$')
assert sizes == list(range(4, 10))
caps = table_row("Excess bound $w'$")
small = source.split(r"\textbf{Theorem 1.}")[1].split(r"\bottomrule")[0]
extra = source.split(r"\textbf{Three further exact families.}")[1].split(r"\bottomrule")[0]
expected = {int(line[0]): int(line.split('&')[2])
            for line in small.splitlines() if line.startswith(('4 ', '5 ', '6 ', '7 '))}
expected.update({int(line[0]): int(line.split('&')[1])-1
                 for line in extra.splitlines() if line.startswith(('8 ', '9 '))})
assert caps == [expected[size] for size in sizes]
first = table_row('First $q$ with $d(q)\\ge r-1$')
assert first == thresholds[:6]
starts = table_row('$q_0$')
assert len(starts) == len(sizes)
for size, cap, start, required, valid in zip(sizes, caps, starts, first, [2, 2, 4, 4, 20, 26]):
    assert valid <= start <= required
    # The margin is positive at start and strictly increasing thereafter.
    assert start*(start+1-cap)+(size-1)**2 > 0 and 2*start+1 > cap
print("Small-order Ramsey table verified against the deletion bounds.")
print("Ramsey identities verified. First orders for r = 4 to 13:", thresholds)
print("q, previous cubic saving below q^2+q, new saving below q^2+q")
for k in [32, 38, 43, 49, 52, 105, 512, 5324, 10**6]:
    old = next(d for d in range(1, k+2) if 4*d**3 > 3*k**2)-2
    new = next(d for d in range(1, k+2) if condition(k, d) <= 0)-1
    print(k, old, new)
