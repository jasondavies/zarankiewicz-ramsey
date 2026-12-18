# No rectangle-free seven-colouring of the 53 × 53 grid

A rectangle means four cells at the intersections of two distinct rows and two distinct columns. We prove that the largest set of cells containing no rectangle has size **401**. Since
\[
7\cdot401=2807<2809=53^2,
\]
seven such sets cannot cover the grid.

## Upper bound

Suppose we can mark 402 cells without forming a rectangle. If we started with more, we could discard marks to reach 402. Call a row or column **heavy** if it contains at least eight marks, and **light** otherwise.

Let \(h\) heavy rows contain a total of \(H\) marks, and let \(k\) heavy columns contain a total of \(K\) marks. Let \(X\) count marks whose row and column are both heavy.

### Bounding the overlap

Write \(d_j\) for the number of marks in column \(j\). For each row \(i\),
\[
\sum_{j\text{ marked in }i}(d_j-1)\le 52,
\]
since each other row can meet row \(i\) in at most one marked column.

Sum this inequality over heavy rows. Each mark contributes a baseline of 6, with at least 1 extra in heavy columns. Each light column contributes a shortfall of at most \(6(7-d_j)\), since a nonzero shortfall requires \(d_j\le6\), and at most \(d_j\) marks lie in heavy rows. Thus
\[
52h\ge 6H+X-6\sum_{j\text{ light}}(7-d_j)
=6H+X-6(K-7k-31).
\]
Here the sum is \(7(53-k)-(402-K)\). Adding the transposed inequality cancels \(H\) and \(K\), giving
\[
X\le 5(h+k)-186. \tag{1}
\]

### Counting pairs of heavy rows

Let \(x_j\) count marks in column \(j\) belonging to heavy rows, and put \(b_j=1\) for light columns and 0 otherwise. Then
\[
\sum_j x_j(x_j-1)\le h(h-1),
\]
because each ordered pair of distinct heavy rows occurs together in at most one column.

To use (1), consider \(2x_j-b_j\). Its square is
\(4x_j(x_j-1)+4x_j(1-b_j)+b_j\), so the middle terms sum to \(4X\). Cauchy–Schwarz gives
\[
(2H-53+k)^2\le 53\sum_j(2x_j-b_j)^2
\le 53\bigl(4h(h-1)+4X+53-k\bigr).
\]
Add the transposed inequality and apply (1). We get
\[
(2H-53+k)^2+(2K-53+h)^2
\le 53\bigl(4(h^2+k^2)+35(h+k)-1382\bigr). \tag{2}
\]

Heavy rows contain at least eight marks each, and light rows contain at most seven each. Hence
\[
H\ge M(h),\quad K\ge M(k),\qquad M(t)=\max(8t,7t+31).
\]
Both expressions being squared on the left of (2) are positive even with these lower bounds, since \(2\cdot31-53=9\).

### The contradiction

Let \(D\) be the left side of (2) with \(H,K\) replaced by \(M(h),M(k)\), minus the right side. We need \(D\le0\). In fact **\(D\ge124\)**, with equality at \(h=k=31\).

Here is a direct check. Write \(s=h-31\), \(t=k-31\), so \(-31\le s,t\le22\). Put \(f(u)=\max(14u,16u)\). The terms being squared are now \(474+f(s)+t\) and \(474+f(t)+s\). Expanding gives
\[
D=124+g(s)+g(t)+2t f(s)+2s f(t),\qquad
g(u)=
\begin{cases}
45u^2+1117u & u\ge0,\\
-15u^2-779u & u<0.
\end{cases}
\]
For \(st\ge0\) all terms after 124 are nonnegative, since \(g(-x)=x(779-15x)\ge0\) for \(0\le x\le31\). For opposite signs write \(s=-x,t=y\) by symmetry, with \(0\le x\le31\) and \(y\ge0\). Since \(779x\ge25x^2\) and \(1117y\ge36xy\),
\[
\begin{aligned}
D-124&=779x-15x^2+1117y+45y^2-60xy\\
&\ge 10x^2-24xy+45y^2\\
&=(3x-4y)^2+x^2+29y^2\ge0.
\end{aligned}
\]
This contradicts (2), proving the upper bound without a computer search.

## Sharpness for a single colour

Take the incidence matrix of the projective plane over the field of seven elements. Its 57 points and 57 lines each have eight incidences, and two distinct points determine a unique line, so the matrix contains no rectangle of ones.

Delete four points, three on a line and one off it. Delete that line and the three lines joining the fourth point to the first three. The deleted rows and columns overlap in \(3+2+2+2=9\) incidences. The remaining 53 × 53 matrix has
\[
57\cdot8-8\cdot8+9=401
\]
ones, as required.

The accompanying script `check53.py` verifies the inequality for all 2,916 integer pairs \((h,k)\) directly and constructs and checks this 401-cell example.
