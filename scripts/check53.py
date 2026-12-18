"""Independent integer checks for paper/proof53.md. Run with python3 scripts/check53.py."""

from itertools import combinations, product


def gap(h, k):
    # Lower bound the number of marks in heavy rows and columns.
    rows = max(8 * h, 402 - 7 * (53 - h))
    cols = max(8 * k, 402 - 7 * (53 - k))
    left = (2 * rows - (53 - k)) ** 2 + (2 * cols - (53 - h)) ** 2
    # Add the two overlap bounds before applying Cauchy–Schwarz.
    twice_overlap = 52 * (h + k) - 6 * (7 * (h + k) + 62)
    right = 53 * (4 * h * (h - 1) + 4 * k * (k - 1)
                  + 4 * twice_overlap + (53 - h) + (53 - k))
    return left - right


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
    minimum = min((gap(h, k), h, k) for h, k in product(range(54), repeat=2))
    assert minimum == (124, 31, 31)
    print('Minimum gap and corresponding h, k', minimum)
    rows = example()
    assert sum(map(len, rows)) == 401
    assert all(len(a & b) <= 1 for a, b in combinations(rows, 2))
    print('Verified a rectangle-free set of 401 cells.')
    print('Seven colours cover at most', 7 * 401, 'of', 53**2, 'cells.')
