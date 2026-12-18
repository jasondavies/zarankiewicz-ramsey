# Lean formalisation

The [theorem index](README.md#theorem-index) links each result in the
[paper](paper/zarankiewicz-ramsey.pdf) to its Lean declarations. These notes
explain how the proofs fit together, where the notation differs and which
results the classification at side 50 takes as hypotheses.
See [Lean verification](README.md#lean-verification) for build instructions.

## The uniform deletion bound

`orderOfSize r` is $(\sqrt{4r-3}-1)/2$. Writing $s$ for this root,
`recovery r` is $\lfloor r(1+s)\rfloor$. For $r\ge10$ and
$q\ge s(s+1)^2$, `uniformUpper` proves
`Upper (side q r) (bound q r (recovery r))`. The separate equality
statements concern the unrounded bound.

* [Range.lean](ZarRamsey/Range.lean) defines the statistics and bounds
  the displacements. Its `u` and `v` equal the paper’s $u/q$ and $v/q$.
* [Deficiency.lean](ZarRamsey/Deficiency.lean) proves the row estimate
  by combining two column costs at the smaller of their two values of $z$.
  [UniformCounts.lean](ZarRamsey/UniformCounts.lean) proves that
  the statistics come from the incidence matrix in both orientations.
* [UniformAlgebra.lean](ZarRamsey/UniformAlgebra.lean) proves the
  combined inequality and the equality conditions over the reals.
  Its `Gap` equals twice the paper’s $\Delta$.

The Lean proofs are independent of Python. With SymPy installed,
`python3 scripts/check_algebra.py` checks the main polynomial identities,
signs and small thresholds separately.

## Recognising a deleted plane

In the namespace `ZarRamsey.Recovery`, [IntoPlane](ZarRamsey/Align.lean)
allows any two injections into a plane of order $q$ that preserve the original
marks. A completion can add marks to old cells. `UniqueCompletion` asserts
existence and a unique pair of bijections identifying any other completion
with the given one, fixing the old labels on both sides.

* [Equality.lean](ZarRamsey/Equality.lean) proves the degree conclusions
  of Lemma 2 for $a>0$. In [Transfer.lean](ZarRamsey/Transfer.lean)
  the sign conditions imply $a\ge q-1-s$, enough for the first crossing.
* [TestColumns.lean](ZarRamsey/TestColumns.lean) identifies the missing
  columns and proves the Gram identity on the retained rows.
  [Augment.lean](ZarRamsey/Augment.lean) appends them, leaving the other
  rows blank on these columns. [Align.lean](ZarRamsey/Align.lean)
  proves the column identifications are forced in every completion.
  [Recognition.lean](ZarRamsey/Recognition.lean) then completes the rows.
* [FourRows.lean](ZarRamsey/FourRows.lean) applies the criterion for
  four deletions when $q\ge3$. [Triangle.lean](ZarRamsey/Triangle.lean)
  treats $q=2$. [FourDeletion.lean](ZarRamsey/FourDeletion.lean)
  proves that in every completion the missing block is a near-pencil.
* For $r=s^2+s+1$, [Regular.lean](ZarRamsey/Regular.lean) gives the block
  degrees at equality for $s\ge3$ and $q\ge s(s+1)^2$, and for $s=2$ and $q\ge7$.
  In the latter case [SevenEquality.lean](ZarRamsey/SevenEquality.lean)
  retains both the shortfall in the overlap inequality and the integer
  remainder on light columns. [Positive.lean](ZarRamsey/Positive.lean)
  counts pairs of rows reached in two steps. A disagreement between
  proposed lines forces $(q-s^2)^2\le s^2(s^2-1)(s^2-s-1)$. This is impossible
  throughout the first range, and in the second range for $q\ge8$.
* For the subplane case of Theorem 5, [Unique.lean](ZarRamsey/Unique.lean)
  allows every competing plane that preserves the original marks. Extremality
  forces equality on all old cells. Counting the remaining marks gives the
  plane bound on the new block, which forces all its degrees to equal $s+1$.
  Uniqueness then holds up to relabelling the new points and lines.

## Fano configurations

* [Hall.lean](ZarRamsey/Hall.lean) constructs a plane of square order using
  scalar maps and maps satisfying an irreducible quadratic. The explicit seven
  points and lines in [Fano.lean](ZarRamsey/Fano.lean) give the odd-square
  lower bound without assuming an external existence theorem.
* [NoFano.lean](ZarRamsey/NoFano.lean) proves that in a coordinate
  plane the Fano configuration forces $2=0$ in the field. Put the three
  diagonal points on the line at infinity. Each pairing of the four
  remaining points is parallel. After normalising the four vectors to
  have last coordinate one, the fourth is the sum of the first three.
  Thus $1=3$. The upper bound of 20 incidences holds over any field of
  characteristic other than two. The matching construction in Lean
  assumes the field is finite.

## The two extremal arrays of side 50

The equality `exact50` and the two examples are unconditional.
[BitArray.lean](ZarRamsey/BitArray.lean) reduces the incidence and
intersection counts to finite sums of natural numbers. The kernel evaluates
them directly with `decide +kernel`. [Hoffman.lean](ZarRamsey/Hoffman.lean)
uses coordinates over the field of five elements.
[Alternate.lean](ZarRamsey/Alternate.lean) uses the triples of a
seven-element set. In each array a degree-seven row misses two rows
that already meet. They would have to meet again in its one new column.
The invariant `Fifty.allTops` separates the two examples even if one
of them is transposed.

The classification of *all* extremisers uses two external results as
explicit hypotheses of [Fifty.classification](ZarRamsey/FiftyIso.lean).

1. `¬ContainsPlane 7 2` is [Pierce’s theorem](https://doi.org/10.1090/S0002-9939-1953-0058985-2).
   [SubplaneIn.lean](ZarRamsey/SubplaneIn.lean) shows why this rules
   out every completion. [FiftyRows.lean](ZarRamsey/FiftyRows.lean)
   excludes components of size five in the graph of missing pairs.
   [FiftyGraph.lean](ZarRamsey/FiftyGraph.lean) recovers a 7-regular
   graph of diameter two on 50 vertices with an independent set of size 15.
2. [Fifty.MooreLabelling](ZarRamsey/FiftyLabels.lean) states the
   consequence of [Hoffman and Singleton](https://doi.org/10.1147/rd.45.0497)
   and [the stabiliser and orbit description](https://aeb.win.tue.nl/drg/graphs/Hoffman-Singleton.html)
   used in the paper. The graph with its specified independent set has
   a common model on 35 triples and 15 further labels. The group preserving
   that set acts transitively on the seven letters.

[Johnson.lean](ZarRamsey/Johnson.lean) proves the partition theorem for
the Johnson graph $J(7,3)$ independently of either input. It identifies the
possible missing tops and proves that they determine the partition.
[FiftyIso.lean](ZarRamsey/FiftyIso.lean) recovers all remaining marks and
the row and column permutations. The final orbit count of labelled arrays
in Appendix A is a separate calculation in the paper.

Run `python3 scripts/check50.py` for an independent check. It constructs both
examples, reproduces the two Lean bit tables, tests both orientations and
enumerates the eight edge partitions of the Johnson graph using all
140 four-cliques.

## Ramsey bounds and the limits of counting

* [Saving.lean](ZarRamsey/Saving.lean) finds the largest integer $d$
  satisfying $d^3+qd<q^2$. It also constructs $x\ge1$ with $x^3=q$, giving
  the saving $\lfloor x^2-x/3\rfloor$. For $q=s^3$ with $s\ge2$, `savingCube`
  proves that the largest $d$ is $s^2-\lceil s/3\rceil$.
* [Sharpness.lean](ZarRamsey/Sharpness.lean) deletes the complement
  of $s$ points and $s$ lines within the subfield plane of order $s$ in the
  plane of order $q=s^3$. It retains density above $1/q$ at every side
  from one through $q^2+q-s^2$ by deleting a suitable row or column at
  each step. This obstructs even a saving of exactly $q^{2/3}$ via the
  colour-class inequality.
* [Nested.lean](ZarRamsey/Nested.lean) uses planes of orders $v$, $v^2$
  and $q=v^6$. The nested complements increase the upper endpoint of
  this obstruction by $\lfloor(v-1)/2\rfloor$.

## Earlier bounds

For $q>0$, let $R$ be the value of `cubicRoot q`. The theorem
`cubicRoot_spec` gives $4R^3\le3q^2<4(R+1)^3$.
The declaration `cubicUpper` handles every deletion
count from zero to $R$ when $q\ge17$. The declaration `ramseyCubic` proves
`Forces q (q²+q+1−R)` for every integer $q\ge7$.

Lean checks the 263 cases from 17 to 279 by kernel reduction. From 280
onwards the proof uses [a discriminant](ZarRamsey/Discriminant.lean)
and [polynomial positivity](ZarRamsey/CubicPolynomial.lean).
Run `python3 scripts/check_ramsey_cubic.py` with SymPy installed to reproduce the
algebra, including the [alternative derivation](paper/ramsey-cubic.md).

The earlier subplane Ramsey estimate in [Growth.lean](ZarRamsey/Growth.lean) gives
$b_q(2)\le q^2+q-s^2-s$ for $q\ge128$, where $2(s+1)^3\le q<2(s+2)^3$.
Thus $s$ lies within two of the cube root of $q/2$.

## A local obstruction at order six

The [supplement](paper/order-six.pdf) rules out 224 marks at side 36.
[SixDegrees.lean](ZarRamsey/SixDegrees.lean) treats the hypothetical
degree pattern separately from the higher orders. The matching check uses
kernel reduction. The resulting `upper36` has the statement `Upper 36 223`.
Run `python3 scripts/check36.py` to reproduce the local table and the separate
Python check using all 6,240 labelled one-factorisations.
