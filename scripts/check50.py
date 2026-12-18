"""Order seven at 50 by 50. Reproduce the incidence array in Hoffman.lean.

Robertson's construction of the Hoffman–Singleton graph, in the coordinates of
Hafner (2004), Definition 1 and Corollary 19. Vertices 0 to 24 are points (x,y),
then 25 to 49 are lines (m,c). Add a mark on the diagonal of the 15-coclique.

The second construction uses the action of A_7 on Fano planes. Check all
partitions of the edges of J(7,3) into 4-cliques after recovering the graph
as in Appendix A. This does not assume the star and top classification.
"""

from collections import Counter
from itertools import combinations, permutations
from pathlib import Path


def adjacent(i, j):
    if i > j:
        return adjacent(j, i)
    x, y = divmod(i, 5)
    m, c = divmod(j % 25, 5)
    if j < 25:
        return x == m and (y-c) % 5 in (1, 4)
    if i >= 25:
        return x-5 == m and (y-c) % 5 in (2, 3)
    return (y-m*x-c) % 5 == 0


def in_set(i):
    x, y = divmod(i % 25, 5)
    return (y-x*x) % 5 in ((0,) if i < 25 else (2, 3))


def check():
    vertices = set(range(50))
    graph = {i: {j for j in vertices if adjacent(i, j)} for i in vertices}
    special = {i for i in vertices if in_set(i)}
    assert len(special) == 15 and all(graph[i].isdisjoint(special) for i in special)
    assert all(len(graph[i]) == 7 and i not in graph[i] for i in graph)
    assert all(len(graph[i] & graph[k]) == int(k not in graph[i])
               for i, k in combinations(vertices, 2))
    matrix = {i: row | ({i} & special) for i, row in graph.items()}
    assert sum(map(len, matrix.values())) == 365
    assert Counter(len(matrix[i] & matrix[k]) for i, k in combinations(vertices, 2)) == {
        1: 1155, 0: 70}
    ordinary = vertices - special
    for i in ordinary:
        missed = {j for j in ordinary if matrix[i].isdisjoint(matrix[j])}
        assert missed == graph[i] & ordinary and len(missed) == 4
        # Each pair would be forced onto the same new column, yet meets already.
        assert all(len(matrix[j] & matrix[k]) == 1 for j, k in combinations(missed, 2))
    print('Verified 365 marks, 1,155 meeting pairs and 70 missing pairs on the 50 by 50 grid.')
    return matrix


U = frozenset(range(1, 8))


def subsets(x, n):
    return tuple(frozenset(y) for y in combinations(sorted(x), n))


triples = subsets(U, 3)


def four_cliques():
    """All K4s of J(7,3), without using the star/top distinction."""
    adjacent = {x: {y for y in triples if len(x & y) == 2} for x in triples}
    for group in combinations(triples, 4):
        if all(y in adjacent[x] for x, y in combinations(group, 2)):
            yield frozenset(group)


def decompositions():
    """Enumerate edge partitions by branching on a least-covered edge."""
    blocks = list(four_cliques())
    assert len(blocks) == 140
    edges = {frozenset((x, y)) for x, y in combinations(triples, 2) if len(x & y) == 2}
    assert len(edges) == 210
    incidence = [frozenset(e for e in edges if e <= b) for b in blocks]
    options = {e: {i for i, f in enumerate(incidence) if e in f} for e in edges}
    assert all(len(o) == 4 for o in options.values())
    prohibited = [set.union(*(options[e] for e in f)) for f in incidence]

    def visit(uncovered, possible, chosen):
        if not uncovered:
            yield frozenset(blocks[i] for i in chosen)
            return
        choices = min((options[e] & possible for e in uncovered), key=len)
        for i in choices:
            yield from visit(uncovered - incidence[i], possible - prohibited[i], chosen + [i])

    return list(visit(edges, set(range(len(blocks))), []))


def fano_planes():
    # Original Fano lines are triples with bitwise XOR zero.
    lines = [(a-1, b-1, c-1) for a, b, c in triples if a ^ b ^ c == 0]
    planes = set()
    for p in permutations(sorted(U)):
        if sum(x > y for i, x in enumerate(p) for y in p[i+1:]) % 2 == 0:
            planes.add(frozenset(frozenset(p[i] for i in line) for line in lines))
    assert len(planes) == 15
    assert all(len(x & y) == 1 for x, y in combinations(planes, 2))
    return sorted(planes, key=lambda f: sorted(map(sorted, f)))


def ordinary_column(t, z):
    if z in t:
        return frozenset(x for x in triples if z not in x and t-{z} <= x)
    return frozenset(x for x in triples if x.isdisjoint(t))


def columns_on_triples(planes, z):
    # Column supports. Only the 35 by 35 ordinary block depends on z.
    return {**{p: p | {p} for p in planes},
            **{t: {p for p in planes if t in p} | ordinary_column(t, z) for t in triples}}


def transpose(matrix):
    return {x: {y for y in matrix if x in matrix[y]} for x in matrix}


def count_tops(rows):
    assert sum(map(len, rows.values())) == 365
    assert Counter(len(r & s) for r, s in combinations(rows.values(), 2)) == {1: 1155, 0: 70}
    missed = {frozenset(y for y in triples if rows[x].isdisjoint(rows[y])) for x in triples}
    assert len(missed) == 35 and all(len(block) == 4 for block in missed)
    # In either orientation full labels have degree eight. Check the obstruction.
    assert {x for x in rows if len(rows[x]) == 7} == set(triples)
    assert all(len(rows[x] & rows[y]) == 1 for b in missed for x, y in combinations(b, 2))
    columns = transpose(rows)
    return sum(frozenset(columns[t].intersection(triples)) in missed for t in triples)


def check_partitions():
    partitions = decompositions()
    assert len(partitions) == 8
    planes = fano_planes()
    # The two lists are the only precomputed data in the second Lean witness.
    source = (Path(__file__).resolve().parents[1] / 'ZarRamsey' / 'Alternate.lean').read_text()
    for name, masks in [
        ('triple', [sum(1 << (i-1) for i in x) for x in triples]),
        ('lines', [sum(1 << i for i, x in enumerate(triples) if x in p) for p in planes])
    ]:
        table = source.split('def '+name+' (i : ℕ) : ℕ :=', 1)[1].split('].getD', 1)[0]
        assert list(map(int, table.split('[', 1)[1].split(','))) == masks
    for z in range(8):
        expected = frozenset(ordinary_column(t, z) for t in triples)
        partitions.remove(expected)
        columns = columns_on_triples(planes, z)
        rows = transpose(columns)
        assert count_tops(rows) == count_tops(columns) == (20 if z else 35)
        if z == 0:
            assert columns == rows
        # The column on each triple is forced by its four ordinary rows.
        for t in triples:
            seen = {p for x in ordinary_column(t, z) for p in planes if x in p}
            assert len(seen) == 12 and set(planes)-seen == columns[t].intersection(planes)
    assert not partitions
    print('Verified 140 cliques, eight partitions and the two counts of 35 and 20 tops.')


if __name__ == '__main__':
    check()
    check_partitions()
