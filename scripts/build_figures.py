"""Rebuild the two vector figures with Python and pdfLaTeX."""

from itertools import combinations, product
from pathlib import Path
from shutil import copyfile
from subprocess import run
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parents[1] / "paper" / "figures"


def completion():
    """Derive the blocks from the retained array, then test against the full plane."""
    pts = [(1, i, j) for i, j in product(range(7), repeat=2)]
    pts += [(0, 1, j) for j in range(7)] + [(0, 0, 1)]
    deleted_p = [(0, 0, 1), (1, 0, 0), (0, 1, 0), (1, 1, 0)]
    deleted_l = [(0, 0, 1), (1, 0, 0), (0, 1, 0), (1, 6, 0)]

    def incident(p, line):
        return sum(a*b for a, b in zip(p, line)) % 7 == 0

    def ordered(removed, dual):
        kept = [p for p in pts if p not in removed]
        return sorted(kept, key=lambda p: next(
            (i for i, line in enumerate(dual) if incident(p, line)), 4))

    rows = ordered(deleted_p, deleted_l)
    cols = ordered(deleted_l, deleted_p)
    marked = [{j for j, line in enumerate(cols) if incident(p, line)} for p in rows]
    assert len(cols) == len(rows) == 53 and sum(map(len, marked)) == 401
    assert all(len(a & b) <= 1 for a, b in combinations(marked, 2))
    assert [len(row) for row in marked] == [7]*23 + [8]*30
    groups = []
    for i, row in enumerate(marked[:23]):
        group = {i} | {j for j, other in enumerate(marked) if not row & other}
        if group not in groups:
            groups.append(group)
    assert list(map(len, groups)) == [5, 6, 6, 6]
    assert set.union(*groups) == set(range(23))
    for group, line in zip(groups, deleted_l):
        assert group == {i for i, p in enumerate(rows) if incident(p, line)}
    assert sum(incident(p, line) for p in deleted_p for line in deleted_l) == 9

    for i, p in enumerate(rows+deleted_p):
        for j, line in enumerate(cols+deleted_l):
            if not incident(p, line):
                continue
            x = 12 + (j+.5)*3.4 + (5 if j >= 53 else 0)
            y = 23 + (i+.5)*3.4 + (5 if i >= 53 else 0)
            if max(i, j) < 53:
                yield rf"\fill[ink] ({x:.2f},{y:.2f}) circle[radius=1.08pt];"
            else:
                colour = "ink" if min(i, j) >= 53 else "restore"
                yield rf"\fill[{colour}] ({x-1.28:.2f},{y-1.28:.2f}) rectangle ++(2.56,2.56);"
    for k, group in enumerate(groups):
        for i in sorted(group):
            y = 23 + i*7
            for j in sorted(group):
                x = 246 + j*7
                yield rf"\fill[sea] ({x+.72},{y+.72}) rectangle ++(5.56,5.56);"
            yield rf"\fill[restore] ({414+k*7+.72},{y+.72}) rectangle ++(5.56,5.56);"


def seven_points():
    """Check the labelled geometry in characteristics 2, 3, 5 and 7."""
    points = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1),
              (0, 1, 1), (1, 0, 1), (1, 1, 0)]
    lines = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, -1),
             (1, 0, -1), (1, -1, 0), (1, 1, -1)]
    def incidences(p):
        return {(i, j) for i, point in enumerate(points) for j, line in enumerate(lines)
                if sum(a*b for a, b in zip(point, line)) % p == 0}
    usual = incidences(3)
    assert len(usual) == 20 and usual == incidences(5) == incidences(7)
    assert incidences(2) == usual | {(6, 6)}
    for i, j in sorted(usual):
        colour = "sea" if j == 6 else "ink"
        yield rf"\fill[{colour}] ({50+19*j},{167+11*i}) circle[radius=2.65pt];"


def compile_pdf(tmp, stem):
    proc = run(["pdflatex", "-halt-on-error", "-interaction=nonstopmode", stem+".tex"],
               cwd=tmp, capture_output=True, text=True)
    problems = [line for line in proc.stdout.splitlines()
                if "Overfull" in line or "LaTeX Warning" in line]
    if proc.returncode or problems:
        raise RuntimeError(proc.stdout[-2200:] + str(problems))
    print(stem + ".pdf")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        for path in HERE.glob("*.tex"):
            copyfile(path, tmp / path.name)
        figures = {"completion": completion, "fano": seven_points}
        for name, generate in figures.items():
            (tmp / (name+"-data.tex")).write_text("\n".join(generate()) + "\n")
            compile_pdf(tmp, name)
        for name in figures:
            copyfile(tmp/(name+".pdf"), HERE/(name+".pdf"))
