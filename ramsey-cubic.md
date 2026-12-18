# An alternative proof of the cubic estimate

Write \(N=q^2+q+1\) and \(z(n)=z(n,n;2,2)\). Use the notation of
[Lemma 2 of the paper](paper.tex).
The following argument keeps the quadratic term in its proof.

**Claim.** For integer \(q\ge17\) and \(R=\lfloor(3q^2/4)^{1/3}\rfloor\),
\[
 z(N-r)\le (q+1)(N-2r)+q\qquad(0\le r\le R).
\]
Consequently
\[
 b_q(2)\le q^2+q+1-\lfloor(3q^2/4)^{1/3}\rfloor\qquad(q\ge7).
\]
This note supplements the [paper](paper.pdf).
Corollary 6 there strengthens the second assertion.
The [Lean library](LEAN.md) retains a separate proof
using a rational tangent choice and low-degree row and column removal. This note records the original alternative using two rounding
errors and averaging. [The exact arithmetic checks](check_ramsey_cubic.py)
cover both choices of tangent.

## A discriminant criterion

First consider a single deletion count \(r\). Suppose a rectangle-free array has
one more mark than the proposed cap, discarding any surplus. In Lemma 2 take
\(w=q+1\), so the number of marks is \(qn+a\), where
\[
 n=N-r,\qquad a=q^2+(2-r)q+2-2r.
\]
For an integer \(s\ge1\), put
\[
\begin{aligned}
 L&=q+1-r+s,\\
 B&=2L(q+1)a-nL(L+1)+s(s+1)a-a(a-1),\\
 C&=-q+2r+s^2+5s,\\
 G&=4(r-s-4)B-qC^2 .
\end{aligned}
\]
It suffices that \(a\ge q\), \(r>s+4\), \(0<L\le q-r/2\) and \(G>0\).

Indeed, orient the matrix so that the number \(h\) of heavy rows is at least
the number of heavy columns. Then \(h>0\). For \(x\) an integer put
\(D_x=sx-(q-1)(x-a)\). We have \(D_a>0\), whereas
\[
 D_{a+sq}=s\{a-q(q-1-s)\}<0 .
\]
Let \(p\) be the first integer after \(a\) with \(D_p<0\). Then
\(p\le a+sq\) and \(-p<D_p<0\), since the decrement is \(q-1-s<p\).

There is an integer \(0<x\le a+sq\) satisfying
\[
 0\ge B+C(x-a)+\left(\frac{(q-1)^2}{x}-1\right)(x-a)^2. \tag{1}
\]
If \(h<p\), take \(x=h\). Here \(D_h\ge0\), so the Cauchy–Schwarz
calculation in Lemma 2 gives (1) after dropping \(2L\max(0,a-h)\).
If \(h\ge p\), take \(x=p\). Counting pairs in any \(p\) heavy rows with
tangent \(L\) gives
\[
 0\ge2L(q+1)p-nL(L+1)-p(p-1).
\]
Adding the nonpositive \(D_p+D_p^2/p\) to the right gives (1) by expansion.
Both arguments apply regardless of the sign of \(C\).

Now \((q-1)^2-(a+sq)=(r-s-4)q+2r-1>0\). Thus \(x<q^2\) and
\[
 \frac{(q-1)^2}{x}-1\ge\frac{r-s-4}{q}.
\]
The quadratic \(B+Cu+(r-s-4)u^2/q\) has positive leading coefficient
and discriminant \(-G/q<0\). This contradicts (1).

## Choosing the parameters

For \(q\ge162\), take \(p=(q/6)^{1/3}\ge3\), now a real parameter, and set
\(r=\lfloor3p^2\rfloor=R\), \(s=\lfloor2p\rfloor\).
The size conditions follow from \(2s+2\le r\), \(r>s+4\) and \(r\le q/2\).
For the last check set
\[
 p=3+z,\quad q=6p^3,\quad
 r=3p^2-\frac{X}{1+X},\quad s=2p-\frac{Y}{1+Y}.
\]
The variables \(z,X,Y\) are nonnegative, since the fractions can represent
any rounding errors in \([0,1)\). The polynomial \((1+X)^4(1+Y)^4G\)
has degrees \((8,4,4)\) in \((z,X,Y)\). For each ascending power of \(z\)
from 0 to 8 the minimum of its 25 coefficients in \(X,Y\) is respectively
\[
 334800,\ 1090032,\ 1399136,\ 959224,\ 389844,\ 96624,\ 14232,\ 1128,\ 36 .
\]
In particular \(G>0\). The accompanying script expands the polynomial
over the integers and checks all these signs.

For \(17\le q<162\) the same criterion with \(r=R\) gives the following
finite checks. The script computes \(R\) by integer cubing.

| Range of \(q\) | \(s\) | Minimum \(G\) |
|---|---:|---:|
| 17–21 | 1 | 295 |
| 22–49 | 2 | 112 |
| 50–93 | 4 | 7384 |
| 94–161 | 5 | 66336 |

At \(r=R\) the gap between \(n^2\) and \(q\) times the cap is
\(q+(R-1)^2>0\). The colour classes therefore cannot cover the array.
For \(7\le q\le16\), the table in the proof of Corollary 6 supplies the result directly.
In this range \(R\le5\), with \(R\le4\) for \(q<10\).

## Comparing one-colour bounds

For \(0\le r\le R\), let \(m=N-R\), \(d=R-r\). Whenever
\(z(m)\le E=(q+1)(N-2R)+w\) and \(2w\le(q+1)R\), averaging over
\(m\) by \(m\) subarrays gives
\[
 z(m+d)\le (1+d/m)^2 E\le E+2d(q+1).
\]
Indeed \(E=(q+1)m-((q+1)R-w)\), and
\(dE/m\le d(q+1)\le 2((q+1)R-w)\). Taking \(w=q\) proves the
remaining one-colour bounds in the claim.

The proposed interval argument assumes \(j\ge1\), \(r\ge2j^2+10\)
and \(r^2\le(j+1)q\). These imply \(q\ge17\), since \(r\ge 2(j+1)\)
and \(r\ge12\). Also \(3r\ge4(j+1)^2\), so \(4r^3\le3q^2\).
The claim thus includes the entire proposed interval result.

The earlier square-root cap with \(w=r^2\), \(6\le r\le\sqrt q\),
already follows separately from Theorem 5 of the draft. Choose the least
\(s\ge2\) with \(R'=s^2+s+1\ge r\). For \(s=2\), \(q\ge36\) suffices.
For \(s\ge3\),
\[
 q\ge r^2\ge(s^2-s+2)^2\ge R'(s+1).
\]
The last difference has nonnegative coefficients in \(s-3\).
Apply Theorem 5 at \(R'\), then the same averaging argument with
\(w=R'(s+1)\le r^2\) and \(2(s+1)\le q+1\).
