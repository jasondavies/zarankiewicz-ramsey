# Zarankiewicz numbers near projective planes and bipartite Ramsey bounds for C₄

Jason Davies

[Hexagon 2612.04024](https://hexagonmath.org/2612.04024) · **[Read the paper (PDF)](paper/zarankiewicz-ramsey.pdf)** · [LaTeX source](paper/zarankiewicz-ramsey.tex) · [Lean verification](#lean-verification) · [Theorem index](#theorem-index)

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
marks. Two rows can share at most one marked column. Counting how often
heavy rows meet other rows limits how many marks can lie in both a heavy
row and a heavy column. Counting pairs of heavy rows under this constraint
rules out even one extra mark.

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
distinguishes them. For the [classification of all extremisers](FORMALISATION.md#the-two-extremal-arrays-of-side-50),
the Lean proof takes two classical results on planes and graphs as explicit
hypotheses. Appendix A also counts the labelled arrays on paper.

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

All declarations below belong to the `ZarRamsey` namespace. The
[formalisation notes](FORMALISATION.md) explain how the proofs fit together
and relate the Lean notation to the paper.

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
