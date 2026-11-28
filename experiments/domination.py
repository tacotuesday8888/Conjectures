"""Recheck the Graffiti.pc 253 witness with the Python standard library."""

from collections import Counter, deque
from itertools import combinations

EDGES = [
    (0, 1), (0, 6), (0, 7), (0, 12), (0, 13), (0, 14),
    (1, 8), (1, 15), (1, 16), (1, 17), (1, 18),
    (2, 3), (2, 9), (2, 10), (2, 19), (2, 20), (2, 21),
    (3, 6), (3, 11), (3, 22), (3, 23), (3, 24),
    (4, 5), (4, 8), (4, 9), (4, 25), (4, 26), (4, 27),
    (5, 7), (5, 10), (5, 11), (5, 28), (5, 29),
    (8, 20), (8, 22), (9, 14), (9, 18),
    (12, 20), (12, 23), (12, 26), (12, 29), (14, 28),
    (16, 21), (16, 23), (16, 27), (16, 28),
    (18, 24), (18, 29), (20, 28), (21, 29), (22, 29),
    (24, 26), (24, 28),
]


def verify():
    neighbors = [set() for _ in range(30)]
    assert len(set(EDGES)) == len(EDGES) == 53
    for u, v in EDGES:
        assert 0 <= u < v < len(neighbors)
        neighbors[u].add(v)
        neighbors[v].add(u)

    queue = deque([0])
    seen = {0}
    while queue:
        fresh = neighbors[queue.popleft()] - seen
        queue.extend(fresh)
        seen.update(fresh)
    assert len(seen) == 30

    # A triangle supplies a common neighbor of adjacent vertices. A square
    # supplies two common neighbors of its distinct opposite vertices.
    assert all(not (neighbors[u] & neighbors[v]) for u, v in EDGES)
    assert all(len(a & b) <= 1 for a, b in combinations(neighbors, 2))
    pentagon = [0, 1, 8, 20, 12, 0]
    assert all(v in neighbors[u] for u, v in zip(pentagon, pentagon[1:]))
    frequencies = Counter(map(len, neighbors))
    assert frequencies == {1: 5, 2: 5, 3: 5, 4: 5, 5: 4, 6: 6}
    core = set(range(6))
    assert all(core & neighborhood for neighborhood in neighbors)
    print(f"30 vertices, {len(EDGES)} edges, connected, girth 5.")
    print(f"Degree frequencies: {dict(sorted(frequencies.items()))}")
    print("Unique modal degree 6. Vertices 0 through 5 totally dominate.")
    print("Adjacency bit masks:", [sum(1 << v for v in a) for a in neighbors])


if __name__ == "__main__":
    verify()
