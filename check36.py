"""Order six. Check the inequalities and all local matchings for the 36 by 36 note.

Run with Python 3.10 or later. Only the standard library is needed.
"""

from collections import Counter
from itertools import combinations

V = frozenset(range(8))
E = frozenset(combinations(sorted(V), 2))
F = frozenset({(0, 1), (2, 3), (4, 5), (6, 7)})
e = (0, 1)


def degrees():
    for b, light, cost in [(0, 2, 15), (1, 2, 7), (0, 1, 6)]:
        for x in range(7):
            for delta in range(7-x):
                assert (light-x)*(light-x+1) + (cost-2*(light-b)*x)*delta >= 0
        for u in range(-7, 9):
            for v in range(-7, 9):
                for p, q in [(0, 0), (0, 1), (1, 0)]:
                    h, k = 8+u, 8+v
                    actual = (2*light*(7*h+p) + 10*(light-b)*p - cost*(v+q)
                              - b*(b+1)*k - light*(light+1)*(36-k) - h*(h-1))
                    expected = {(0, 2): 13*u-u*u-9*v+24*p-15*q,
                                (1, 2): 13*u-u*u-3*v-16+14*p-7*q,
                                (0, 1): -u-u*u-4*v+12*p-6*q}
                    assert actual == expected[b, light]
    assert 6*7*17-36*12-17*16 == 10
    assert 37*16-352 == 16*15
    for u in range(1, 8):
        for v in range(-u, u+1):
            if v <= 0:
                assert 4*u*(8-u)-v*(41+5*v) > 0
            elif u <= 3:
                assert u*(4-u)+v*(4-v) > 0
            else:
                assert u*(23-2*u)+v*(7-v)-48 > 0
    print('Verified the degree inequalities for all admissible deviations.')


def matchings(points):
    """Perfect matchings, with each edge written in increasing order."""
    if not points:
        yield frozenset()
        return
    a = min(points)
    for b in sorted(points-{a}):
        for rest in matchings(points-{a, b}):
            yield rest | {(a, b)}


def decompositions(edges, available):
    """Partition edges into allowed perfect matchings, choosing the least edge first."""
    if not edges:
        yield ()
        return
    first = min(edges)
    for g in available:
        if first in g and g <= edges:
            for tail in decompositions(edges-g, available):
                yield (g,) + tail


def compatible(a, b):
    return all(len(g & h) <= 1 for g in a for h in b)


def local():
    all_factors = list(matchings(V))
    assert len(set(all_factors)) == len(all_factors) == 105
    through = [g for g in all_factors if g & F == {e}]
    outside = [g for g in all_factors if not g & F]
    assert len(through) == 8 and len(outside) == 60
    counts = Counter()
    for neighbours in combinations(through, 3):
        if any(g & h != {e} for g, h in combinations(neighbours, 2)):
            continue
        allowed = [g for g in outside if compatible([g], neighbours)]
        covers = list(decompositions(E-F, allowed))
        pairs = sum(compatible(a, b) for a, b in combinations(covers, 2))
        counts[len(allowed), len(covers), pairs] += 1
    assert counts == {(42, 52, 0): 8}
    print('All eight choices give 42 allowed matchings, 52 partitions and no compatible pair.')


def global_check():
    """Separate check using all labelled one-factorisations of the complete graph."""
    all_factors = list(matchings(V))
    families = list(decompositions(E, all_factors))
    assert len(families) == 6240
    # Use bit sets for the families containing each factor.
    through = {f: 0 for f in all_factors}
    for i, family in enumerate(families):
        for f in family:
            through[f] |= 1 << i
    assert {b.bit_count() for b in through.values()} == {416}
    # A neighbour must use one common factor and share at most one
    # edge between any two distinct factors of the two families.
    bad = {}
    for f in all_factors:
        bad[f] = 0
        for g in all_factors:
            if f != g and len(f & g) > 1:
                bad[f] |= through[g]
    neighbours = []
    for family in families:
        hit, excluded = 0, 0
        for f in family:
            excluded |= (hit & through[f]) | bad[f]
            hit |= through[f]
        neighbours.append(hit & ~excluded)
    histogram = Counter()
    good = 0
    for i, family in enumerate(families):
        score = sum(bool(through[f] & neighbours[i]) for f in family)
        histogram[score] += 1
        if score == 7:
            good |= 1 << i
    assert histogram == {0: 1380, 1: 1680, 2: 3150, 7: 30}
    assert not any(good & mask for i, mask in enumerate(neighbours) if (good >> i) & 1)
    print('Of 6,240 one-factorisations, 30 pass all seven local tests. No two are compatible.')


if __name__ == '__main__':
    degrees()
    local()
    global_check()
