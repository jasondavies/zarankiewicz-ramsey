# Zarankiewicz numbers near projective planes and bipartite Ramsey bounds

[Jason Davies](mailto:jason@jasondavies.com)

**[Read the paper (PDF)](paper/zarankiewicz-ramsey.pdf)** · [LaTeX source](paper/zarankiewicz-ramsey.tex) · [Lean verification](#lean-verification) · [Theorem index](#theorem-index)

Two distinct rows and two distinct columns of a grid determine a rectangle.
Can we colour a $53\times53$ grid with seven colours so that no rectangle has
four corners of the same colour?

**No.** A single colour can occupy at most 401 cells without forming a rectangle.
Seven colours cover at most $7\cdot401=2807$ cells, two short of $53^2$.
There is a [short proof for this grid](paper/proof53.md).

More generally, write $z(n)$ for the maximum number of marks in a
rectangle-free square of side $n$. For every prime power $q$ we prove

$$z(q^2+q-3)=q^3+2q^2-6q+2.$$

This resolves [Conjecture 5 of Dybizbański, Dzido and Radziszowski](https://www.cs.rit.edu/~spr/PUBL/zr14.pdf#page=7).

## The idea

A projective plane of order $q$ has $N=q^2+q+1$ points and just as many lines.
Marking its incidences gives a rectangle-free square because two points
determine just one line. Delete four points and four lines, choosing three
collinear points and a fourth off their line. Taking the four lines determined
by these points gives nine incidences among the deleted labels. We counted
each of those nine marks twice when subtracting the deleted rows and columns.
At $q=7$ this leaves $8(57-8)+9=401$ marks.

For the upper bound, call a row or column heavy if it has at least $q+1$
marks. Counting how other rows meet a heavy row limits the marks shared by
heavy rows and heavy columns. A second count looks at pairs of heavy rows.
They can meet in at most one column. Using different integer bounds in heavy
and light columns rules out one more mark.

[See how the four missing lines are recovered from 401 marks.](paper/figures/completion.pdf)

## Results and scope

* **Exact values.** Whenever a plane of order $q$ exists, Theorem 1 gives
  $z(N-4)$ and $z(N-5)$ for $q\ge2$, and $z(N-6)$ for $q\ge4$.
  At seven deletions, [the Fano configuration](paper/figures/fano.pdf)
  explains why a single incidence can matter.
* **Reconstruction.** At four deletions every extremiser completes uniquely
  to a plane. Theorem 5 also recognises deleted subplanes. For seven deletions
  at $q=7$ we find $z(50)=365$ and two inequivalent arrays that admit no completion.
* **Ramsey bound.** Write $b_q(2)$ for the least side forcing a monochromatic
  rectangle in every $q$-colouring. For every integer $q\ge7$ we prove

$$b_q(2)\le q^2+q-\left\lfloor q^{2/3}-q^{1/3}/3\right\rfloor.$$

Theorem 4 allows the number of deletions to grow with $q$. Proposition 7
shows why a larger leading coefficient in the saving cannot follow from
bounding the size of each colour class separately.

The [order-six supplement](paper/order-six.pdf) proves $z(36)\le223$.
An [alternative cubic estimate](paper/ramsey-cubic.md) is also formalised.

**Formal scope.** Lean proves $z(50)=365$, constructs both examples and
distinguishes them. The classification of *all* extremisers in Appendix A
uses two explicit hypotheses about planes and graphs. The enumeration of
labelled arrays is on paper. [Details of the classification](#the-two-extremal-arrays-of-side-50).

**Use of AI.** Jason Davies directed the investigation. OpenAI’s Codex
contributed to the mathematics, Lean proofs, computational checks and
preparation of the paper.

## Lean verification

The [toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json)
pin Lean 4.37.0 and Mathlib v4.37.0. With [Elan](https://github.com/leanprover/elan)
installed, run these commands from the repository root.

```sh
make cache
lake build Solution
make audit kernel
```

The first command fetches the required Mathlib cache. [Solution.lean](Solution.lean)
imports [the full proof library](ZarRamsey.lean). The last command builds
all targets, runs [the axiom audit](validation/Axioms.lean) and replays
the library through the Lean kernel. The [recorded audit](validation/axioms.txt)
lists exactly `propext`, `Classical.choice` and `Quot.sound` for each of
103 declarations. Any explicit hypotheses remain part of the theorem
statement. Checking the proofs requires no Python or computer algebra.

### Palomar comparison

[Challenge.lean](Challenge.lean) states 30 results independently of the
proof library. A full `lake build` reports a `sorry` warning for each
deliberate placeholder in this file. The solution imports only the proof
library. [comparator.json](comparator.json) selects
the statements, and [formalization.yaml](formalization.yaml) matches them
to the paper and their Lean modules.

To compare the statements and check the solutions with Lean, NanoDa and
con-ron, run the following on Linux with Bubblewrap (`bwrap`) and Python 3
after `make cache`.

```sh
./scripts/palomar/verify-comparator.sh
```

<details>
<summary>Local comparison and optional preflight</summary>

The [local scripts](scripts/palomar/) are adapted from the
[Palomar template](https://github.com/PalomarRegistry/PalomarTemplate).
The comparator script adds the two bundled external kernels to a temporary
copy of the configuration. If `.lake/packages` is a symlink, it also copies
the packages into a temporary project visible inside the sandbox. Set
`TMPDIR` to a directory with space for the copy if necessary.

The [preflight workflow](.github/workflows/palomar-preflight.yml) runs
only when started manually. Neither the local check nor the preflight
submits the project. See [Palomar’s guide](https://palomar-registry.org/how-to-submit).

</details>

## Theorem index

Declarations below belong to the `ZarRamsey` namespace.

`Free M` specifies a zero–one matrix in which two distinct rows share at
most one marked column. `Upper n e` bounds the number of marks on any two
finite label sets of size $n$. `Attains n e` supplies a witness and
`Exact n e` combines the two. `Forces q n` quantifies over all colourings
of an $n$ by $n$ grid with $q$ colours. The definitions of `side` and `bound` are

* `side q r = q² + q + 1 − r`
* `bound q r z = (q + 1)(q² + q + 1 − 2r) + z`

| Paper result | Lean declarations |
| --- | --- |
| Seven colours on the 53 by 53 grid | [noSevenColouring](ZarRamsey/Ramsey.lean), [exact53, exact69](ZarRamsey/More.lean) |
| Theorem 1, upper bounds | [four, five](ZarRamsey/Families.lean), [six](ZarRamsey/Endpoint.lean), [seven](ZarRamsey/Tables.lean) |
| Prime powers and Conjecture 5 | [conjecture5, exactFive, exactSix](ZarRamsey/Constructions.lean), [sevenBinary, sevenGap](ZarRamsey/More.lean), [sevenOddSquare, exact84](ZarRamsey/Fano.lean) |
| General planes | [Plane.four, Plane.five](ZarRamsey/Geometry.lean), [Plane.diagonals](ZarRamsey/Quadrangle.lean), [fanoExact](ZarRamsey/Subfield.lean) |
| Section 3.1, seven points and lines in odd characteristic | [Free.fanoFrame](ZarRamsey/Quadrangle.lean), [Coord.frameChar, Coord.oddSeven, Coord.oddSevenAttained](ZarRamsey/NoFano.lean) |
| Lemma 2 and Corollary 3 | [Counts.rigid](ZarRamsey/Transfer.lean), [AtBound.equality](ZarRamsey/Equality.lean), [transfer](ZarRamsey/Families.lean), [fixedDeletion](ZarRamsey/More.lean) |
| Further deletion families | [upper8 through upper12](ZarRamsey/Tables.lean), [Plane.thirds](ZarRamsey/Geometry.lean), [powersThree](ZarRamsey/Subfield.lean) |
| Theorem 4, uniform deletion and equality | [realUpper, uniformUpper, integralOrder](ZarRamsey/Uniform.lean), [Uniform.blocks](ZarRamsey/UniformCounts.lean) |
| Supplementary cubic bound | [cubicUpper](ZarRamsey/Smaller.lean), [cubicRoot_spec](ZarRamsey/Cubic.lean) |
| Section 6, completion criterion | [OneSide.Core.intersectingCompletion](ZarRamsey/ForcedLines.lean), [Recovery.criterion](ZarRamsey/Recognition.lean) |
| Theorem 5, four deletions and the near-pencil | [Recovery.fourDeletion, Recovery.fourIffPlane](ZarRamsey/FourDeletion.lean) |
| Theorem 5, subplane bound and constructions | [seven](ZarRamsey/Tables.lean), [fanoExact, powersExact](ZarRamsey/Subfield.lean), [uniformSubplane, uniformSubplaneExact](ZarRamsey/Uniform.lean) |
| Theorem 5, reconstruction and uniqueness for deleted subplanes | [Tight.pairs, Tight.same](ZarRamsey/Positive.lean), [completion](ZarRamsey/Completion.lean), [Tight.forcedSubplane, Large.uniqueCompletion](ZarRamsey/Unique.lean), [Tight.contains](ZarRamsey/SubplaneIn.lean), [exact_iff_subplane](ZarRamsey/Converse.lean) |
| Section 6.3, seven deletions at equality | [Seven.Data.atBound](ZarRamsey/SevenEquality.lean), [Tight.profile](ZarRamsey/Regular.lean) |
| The exact value z(50) = 365 and a failure of completion | [exact50, Hoffman.free, Hoffman.size, Hoffman.noCompletion](ZarRamsey/Hoffman.lean) |
| Seven-deletion dichotomy for prime powers at least 8 | [sevenDichotomy](ZarRamsey/Converse.lean) |
| Corollary 6, integer and floor bounds | [saving_spec, saving_max, savingCube, ramseySaving, ramseyFloor](ZarRamsey/Saving.lean), [fixed bounds](ZarRamsey/Ramsey.lean) |
| Proposition 7, limitation of the colour-class method | [cubicBlock, subfieldDensity, densityObstruction](ZarRamsey/Sharpness.lean) |
| Section 7, nested complements | [tower](ZarRamsey/Subfield.lean), [Recovery.nestedBlock, Recovery.nestedDensity](ZarRamsey/Nested.lean) |
| Appendix A, second array and inequivalence | [Fifty.free, Fifty.size, Fifty.noCompletion, Fifty.inequivalent](ZarRamsey/Alternate.lean) |
| Appendix A, classification with the two classical inputs | [Fifty.recovered](ZarRamsey/FiftyGraph.lean), [Johnson.Partition.dichotomy](ZarRamsey/Johnson.lean), [Fifty.MooreLabelling](ZarRamsey/FiftyLabels.lean), [Fifty.classification](ZarRamsey/FiftyIso.lean) |
| Order-six supplement | [ThirtySix.Data.atBound](ZarRamsey/SixDegrees.lean), [upper36](ZarRamsey/OrderSix.lean) |

<details>
<summary>Checking the uniform deletion theorem</summary>

`orderOfSize r` is the real root (√(4r−3)−1)/2. Writing $s$ for this root,
`recovery r` is $\lfloor r(1+s)\rfloor$. For r ≥ 10 and
q ≥ s(s+1)², `uniformUpper` proves
`Upper (side q r) (bound q r (recovery r))`. The separate equality
statements concern the unrounded bound.

* [Range.lean](ZarRamsey/Range.lean) defines the statistics and bounds
  the displacements. Its u and v equal the paper's u/q and v/q.
* [Deficiency.lean](ZarRamsey/Deficiency.lean) proves the row estimate
  by combining two column costs at the smaller of their two values of z.
  [UniformCounts.lean](ZarRamsey/UniformCounts.lean) proves that
  the statistics come from the incidence matrix in both orientations.
* [UniformAlgebra.lean](ZarRamsey/UniformAlgebra.lean) proves the
  combined inequality and the equality conditions over the reals.
  Its `Gap` equals twice the paper's Δ.
* [Saving.lean](ZarRamsey/Saving.lean) proves the largest integer rule
  d³ + qd < q². It also constructs x ≥ 1 with x³ = q, giving the floor
  version with saving ⌊x² − x/3⌋. For q = s³ with s ≥ 2, `savingCube`
  proves that the largest d is s² − ⌈s/3⌉.
* [Sharpness.lean](ZarRamsey/Sharpness.lean) deletes the complement
  of s points and s lines within the subfield plane of order s in the
  plane of order q = s³. It retains density above 1/q at every side
  from one through q²+q−s² by deleting a suitable row or column at
  each step. This obstructs even a saving of exactly q^(2/3) via the
  colour-class inequality.
* [Nested.lean](ZarRamsey/Nested.lean) uses planes of orders v, v²
  and q = v⁶. The nested complements increase the upper endpoint of
  this obstruction by ⌊(v−1)/2⌋.

The Lean proofs are independent of Python. With SymPy installed,
`python3 scripts/check_algebra.py` checks the main polynomial identities,
signs and small thresholds separately.

</details>

<details>
<summary>Additional bounds</summary>

The library retains the earlier proof of the cubic estimate.
For positive q, `cubicRoot_spec` proves that R = cubicRoot q satisfies
4R³ ≤ 3q² < 4(R+1)³. The declaration `cubicUpper` handles every deletion
count from zero to R when q ≥ 17. The declaration `ramseyCubic` proves
`Forces q (q²+q+1−R)` for every integer q ≥ 7.

Lean checks the 263 cases from 17 to 279 by kernel reduction. From 280
onwards the proof uses [a discriminant](ZarRamsey/Discriminant.lean)
and [polynomial positivity](ZarRamsey/CubicPolynomial.lean).
Run `python3 scripts/check_ramsey_cubic.py` with SymPy installed to reproduce the
algebra, including the [alternative derivation](paper/ramsey-cubic.md).

</details>

<details>
<summary>Recognising a deleted plane</summary>

In the namespace `ZarRamsey.Recovery`, [IntoPlane](ZarRamsey/Align.lean)
allows any two injections into a plane of order q that preserve the original
marks. A completion can add marks to old cells. `UniqueCompletion` asserts
existence and a unique pair of bijections identifying any other completion
with the given one, fixing the old labels on both sides.

* [Equality.lean](ZarRamsey/Equality.lean) proves the degree conclusions
  of Lemma 2 for arbitrary positive a. In [Transfer.lean](ZarRamsey/Transfer.lean)
  the sign conditions imply a ≥ q−1−s, enough for the first crossing.
* [TestColumns.lean](ZarRamsey/TestColumns.lean) identifies the missing
  columns and proves the Gram identity on the retained rows.
  [Augment.lean](ZarRamsey/Augment.lean) appends them, leaving the other
  rows blank on these columns. [Align.lean](ZarRamsey/Align.lean)
  proves the column identifications are forced in every completion.
  [Recognition.lean](ZarRamsey/Recognition.lean) then completes the rows.
* [FourRows.lean](ZarRamsey/FourRows.lean) applies the criterion for
  four deletions when q ≥ 3. [Triangle.lean](ZarRamsey/Triangle.lean)
  treats q = 2. [FourDeletion.lean](ZarRamsey/FourDeletion.lean)
  proves that in every completion the missing block is a near-pencil.
* For r = s²+s+1, [Regular.lean](ZarRamsey/Regular.lean) gives the block
  degrees at equality for s ≥ 3 and q ≥ s(s+1)², and for s = 2 and q ≥ 7.
  In the latter case [SevenEquality.lean](ZarRamsey/SevenEquality.lean)
  retains both the shortfall in the overlap inequality and the integer
  remainder on light columns. [Positive.lean](ZarRamsey/Positive.lean)
  counts pairs of rows reached in two steps. A disagreement between
  proposed lines forces (q−s²)² ≤ s²(s²−1)(s²−s−1). This is impossible
  throughout the first range, and in the second range for q ≥ 8.

</details>

### The two extremal arrays of side 50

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
the Johnson graph J(7,3) independently of either input. It identifies the
possible missing tops and proves that they determine the partition.
[FiftyIso.lean](ZarRamsey/FiftyIso.lean) recovers all remaining marks and
the row and column permutations. The final orbit count of labelled arrays
in Appendix A is a separate calculation in the paper.

Run `python3 scripts/check50.py` for an independent check. It constructs both
examples, reproduces the two Lean bit tables, tests both orientations and
enumerates the eight edge partitions using all 140 four-cliques. This
enumeration starts with the Johnson graph. It does not search over all
zero–one matrices.

<details>
<summary>Proof choices and scope</summary>

* For the subplane case of Theorem 5, [Unique.lean](ZarRamsey/Unique.lean)
  allows every competing plane that preserves the original marks. Extremality
  forces equality on all old cells. Counting the remaining marks gives the
  plane bound on the new block, which forces all its degrees to equal s+1.
  Uniqueness then holds up to relabelling the new points and lines.
* [Hall.lean](ZarRamsey/Hall.lean) constructs a plane of square order using
  scalar maps and maps satisfying an irreducible quadratic. The explicit seven
  points and lines in [Fano.lean](ZarRamsey/Fano.lean) give the odd-square
  lower bound without assuming an external existence theorem.
* [NoFano.lean](ZarRamsey/NoFano.lean) proves that in a coordinate
  plane the Fano configuration forces 2 = 0 in the field. Put the three
  diagonal points on the line at infinity. Each pairing of the four
  remaining points is parallel. After normalising the four vectors to
  have last coordinate one, the fourth is the sum of the first three.
  Thus 1 = 3. The upper bound of 20 incidences holds over any field of
  characteristic other than two. The matching construction in Lean
  assumes the field is finite.
* The earlier subplane Ramsey estimate in [Growth.lean](ZarRamsey/Growth.lean) uses an integer witness. For every q ≥ 128,
  Lean gives s with 2(s+1)³ ≤ q < 2(s+2)³ and the bound q²+q−s²−s.
  This locates s within two of the cube root of q/2.

</details>

<details>
<summary>A local obstruction at order six</summary>

The [supplement](paper/order-six.pdf) rules out 224 marks at side 36.
[SixDegrees.lean](ZarRamsey/SixDegrees.lean) treats the hypothetical
degree pattern separately from the higher orders. The matching check uses
kernel reduction. The resulting `upper36` has the statement `Upper 36 223`.
Run `python3 scripts/check36.py` to reproduce the local table and the separate
check using all 6,240 labelled one-factorisations. The latter is an
additional Python check.

</details>

## Computational checks

The examples check the seven-colour bound, the two arrays of side 50
and the perfect matchings used in the order-six supplement. The algebra
scripts check polynomial identities and thresholds for the deletion and
Ramsey bounds.

`make examples` needs only Python 3.10 or later and its standard library.
For `make algebra`, install the pinned version of SymPy. To run both
sets of checks together with the Lean and metadata checks, use Bash,
Make, Ruby and the Lean toolchain above.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r scripts/requirements.txt
PYTHON=.venv/bin/python ./scripts/check.sh
```

The scripts write fresh output to `build/` and compare it with
[the recorded results](validation/). The [CI workflow](.github/workflows/ci.yml)
runs these checks and rebuilds the figures and paper in a separate job.

## Repository layout

* [paper/](paper/) contains the paper, its sources and [the figures](paper/figures/).
* [ZarRamsey/](ZarRamsey/) contains the Lean proofs, imported by [ZarRamsey.lean](ZarRamsey.lean).
* [scripts/](scripts/) contains the figure generator, independent checks and Palomar tools.
* [validation/](validation/) contains the Lean axiom audit and expected outputs.

## Building the paper

`make paper` runs pdfLaTeX twice and checks the log for warnings.
The output goes to `build/zarankiewicz-ramsey.pdf` and `build/order-six.pdf`.
The [paper build job](.github/workflows/ci.yml) lists the TeX Live packages
for Ubuntu. To regenerate the vector figures from incidence data, run
`make figures` with Python and TikZ installed before `make paper`.

After `make cache` and the Python setup above, `make verify PYTHON=.venv/bin/python`
builds the paper with the supplied figures and runs `scripts/check.sh`.
The sandboxed comparison is a separate command.

## Licence

This repository is licensed under the [Apache License 2.0](LICENSE).
