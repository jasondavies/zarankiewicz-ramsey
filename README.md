# Zarankiewicz numbers near projective planes and bipartite Ramsey bounds

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean theorem index](LEAN.md)

Let N = q² + q + 1. For every prime power q, the largest rectangle-free
set in a square of side N − 4 has q³ + 2q² − 6q + 2 marks. This settles
[Conjecture 5 of Dybizbański, Dzido and Radziszowski](https://www.cs.rit.edu/~spr/PUBL/zr14.pdf#page=7).
In particular, z(53) = 401. Seven colour classes can cover at most 2,807
of the 2,809 cells. A [standalone proof for side 53](proof53.md) is included.

The paper gives bounds for growing deletion sizes, reconstructs extremal
arrays and proves a multicolour bipartite Ramsey bound with a saving of
order q^(2/3). Its leading coefficient is optimal for the argument that
bounds the size of each colour class separately.

[Appendix A](paper.pdf#page=14) classifies the two extremal arrays of
side 50. The two examples and the exact value z(50) = 365 are proved in
Lean. The classification uses [two explicit external hypotheses](LEAN.md#the-two-extremal-arrays-of-side-50).
The labelled count is proved on paper.

The [order-six supplement](order-six.pdf) proves z(36) ≤ 223 using a
local enumeration of perfect matchings. The separate
[cubic estimate](ramsey-cubic.md) documents another bound proved by
the library.

## Reproducing the results

This repository is self-contained apart from the standard tools and
packages below. All paths are relative to its root.

| Command | Result |
| --- | --- |
| `make paper` | Typeset the supplied LaTeX sources twice with pdfLaTeX. The output is in `build/`. |
| `make figures` | Regenerate the vector figures from incidence data using Python and pdfLaTeX with TikZ. |
| `make audit kernel` | Build the Lean library, check the axiom lists and replay its modules through the kernel. |
| `make examples` | Run the finite checks with Python 3.10 or later and its standard library. |
| `make algebra` | Check the algebra independently with SymPy. |
| `make verify` | Run the typesetting, Lean, example and algebra checks with the supplied figures. |

See [the Lean guide](LEAN.md#building-and-checking) for the initial cache
download. The [toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json)
pin the compiler and libraries. To run the algebra checks in a virtual
environment, use

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
make algebra PYTHON=.venv/bin/python
```

For the combined check use `make verify PYTHON=.venv/bin/python`.
