# No rectangle-free seven-colouring of the 53 × 53 grid

A rectangle means four cells at the intersections of two distinct rows and two distinct columns. We prove that the largest set of cells containing no rectangle has size **401**. Since
$$
7\cdot401=2807<2809=53^2,
$$
seven such sets cannot cover the grid.

## Upper bound

Suppose we can mark 402 cells without forming a rectangle. If we started with more, we could discard marks to reach 402. Call a row or column **heavy** if it contains at least eight marks, and **light** otherwise.

Let $h$ heavy rows contain a total of $H$ marks, and let $k$ heavy columns contain a total of $K$ marks. Let $X$ count marks whose row and column are both heavy.

### Bounding the overlap

Write $d_j$ for the number of marks in column $j$. For each row $i$,
$$
\sum_{j\text{ marked in }i}(d_j-1)\le 52,
$$
since each other row can meet row $i$ in at most one marked column.

Sum this inequality over heavy rows. Each mark contributes a baseline of 6, with at least 1 extra in heavy columns. Each light column contributes a shortfall of at most $6(7-d_j)$, since a nonzero shortfall requires $d_j\le6$, and at most $d_j$ marks lie in heavy rows. Thus
$$
52h\ge 6H+X-6\sum_{j\text{ light}}(7-d_j)
=6H+X-6(K-7k-31).
$$
Here the sum is $7(53-k)-(402-K)$. Adding the transposed inequality cancels $H$ and $K$, giving
$$
X\le 5(h+k)-186. \tag{1}
$$

### Counting pairs of heavy rows

Transpose if necessary so that $h\ge k$. Both are positive since $402>7\cdot53$.

Choose any $m$ heavy rows and let $x_j$ count their marks in column $j$. Each ordered pair of distinct rows occurs together in at most one column. Since $x(x-1)=10x-30+(5-x)(6-x)$, we have
$$
m(m-1)\ge\sum_j x_j(x_j-1)
\ge 80m-30\cdot53,
$$
where the remainder $(5-x)(6-x)$ is nonnegative for integer $x$. Taking $m=36$ would give $1260\ge1290$, so $h\le35$.

Now take all $h$ heavy rows and keep the remainder in each heavy column. By (1),
$$
S=\sum_{j\text{ heavy}}(5-x_j)=5k-X\ge186-5h=:D>0.
$$
By Cauchy–Schwarz the remainders in these columns sum to at least $S+S^2/k\ge D+D^2/h$. Thus
$$
h(h-1)\ge 10H-30\cdot53+D+D^2/h.
$$

Put $u=h-31$. The heavy rows contain at least $8h$ marks and the light rows at most $7(53-h)$, so $H\ge\max(8h,7h+31)=8h+\max(0,-u)$. Substituting and expanding gives
$$
0\ge 22+3\max(0,u)+7\max(0,-u)+\left(\frac{36}{h}-1\right)u^2.
$$
The right side is at least 22, a contradiction.

## Sharpness for a single colour

Take the incidence matrix of the projective plane over the field of seven elements. Its 57 points and 57 lines each have eight incidences, and two distinct points determine a unique line, so the matrix contains no rectangle of ones.

Delete four points, three on a line and one off it. Delete that line and the three lines joining the fourth point to the first three. The deleted rows and columns overlap in $3+2+2+2=9$ incidences. The remaining 53 × 53 matrix has
$$
57\cdot8-8\cdot8+9=401
$$
ones, as required.

The accompanying script [check53.py](../scripts/check53.py) checks the upper-bound calculation for every possible heavy row count and constructs and verifies the 401-cell example.
