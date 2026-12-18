"""Independent integer checks for paper/proof53.md. Run with python3 scripts/check53.py."""

from fractions import Fraction
from itertools import combinations, product


def gap(h):
    rows = max(8 * h, 402 - 7 * (53 - h))
    # Subtract the overlap bound from 5k. The terms in k cancel.
    deficit = 6 * (402 - 7 * 53) - 5 * h
    assert deficit > 0
    pairs = 10 * rows - 30 * 53 + deficit + Fraction(deficit**2, h)
    excess = pairs - h * (h - 1)
    u = h - 31
    assert excess == 22 + 3 * max(0, u) + 7 * max(0, -u) + (Fraction(36, h) - 1) * u**2
    return excess


def example():
    # Use homogeneous coordinates with first nonzero entry normalised to 1.
    vectors = [(1, a, b) for a, b in product(range(7), repeat=2)]
    vectors += [(0, 1, a) for a in range(7)] + [(0, 0, 1)]
    basis = {(1, 0, 0), (0, 1, 0), (0, 0, 1)}
    points = set(vectors) - basis - {(1, 1, 0)}
    lines = set(vectors) - basis - {(1, 6, 0)}
    assert len(points) == len(lines) == 53
    return [{line for line in lines if sum(x * y for x, y in zip(p, line)) % 7 == 0}
            for p in points]


if __name__ == '__main__':
    assert 36 * 35 < 10 * 8 * 36 - 30 * 53
    minimum, h = min((gap(h), h) for h in range(1, 36))
    assert (minimum, h) == (22, 31)
    print(f'Minimum gap of {minimum} at h = {h} for 1 to 35 heavy rows.')
    rows = example()
    assert sum(map(len, rows)) == 401
    assert all(len(a & b) <= 1 for a, b in combinations(rows, 2))
    print('Verified a rectangle-free set of 401 cells.')
    print('Seven colours cover at most', 7 * 401, 'of', 53**2, 'cells.')
