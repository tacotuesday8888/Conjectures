"""Recheck the Graffiti.pc 253 witness with the Python standard library."""

import argparse
import random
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
    packing = [13, 15, 19, 25, 22, 28]
    assert all(not (neighbors[u] & neighbors[v]) for u, v in combinations(packing, 2))
    print(f"30 vertices, {len(EDGES)} edges, connected, girth 5.")
    print(f"Degree frequencies: {dict(sorted(frequencies.items()))}")
    print("Unique modal degree 6. Vertices 0 through 5 totally dominate.")
    print(f"Pairwise disjoint open neighborhoods at {packing} imply the minimum is six.")
    print("Adjacency bit masks:", [sum(1 << v for v in a) for a in neighbors])


def search_trial(rng, size):
    """Keep the core at constant degree while varying all outside degrees."""
    neighbors = [set() for _ in range(size)]

    def attach(first, second):
        neighbors[first].add(second)
        neighbors[second].add(first)

    def detach(first, second):
        neighbors[first].remove(second)
        neighbors[second].remove(first)

    def new_vertex():
        neighbors.append(set())
        return len(neighbors) - 1

    def admissible(first, second):
        # No existing path of length 1, 2 or 3 may join the two vertices.
        if second in neighbors[first] or neighbors[first] & neighbors[second]:
            return False
        return all(not (neighbors[v] & neighbors[second]) for v in neighbors[first])

    inclusion = rng.uniform(0.6, 1)
    for first in range(0, size - 1, 2):
        attach(first, first + 1)
    if size % 2:
        attach(size - 2, size - 1)
    for first, second in combinations(range(size), 2):
        if second not in neighbors[first] and not (neighbors[first] & neighbors[second]):
            if rng.random() <= inclusion:
                shared = new_vertex()
                attach(first, shared)
                attach(second, shared)
    for v in range(size):
        while len(neighbors[v]) < size:
            attach(v, new_vertex())

    outside = range(size, len(neighbors))
    if len(outside) > (size - 1) ** 2:
        return None
    moves = [(u, v) for u, v in combinations(outside, 2) if admissible(u, v)]
    rng.shuffle(moves)

    def penalty():
        counts = Counter(len(neighbors[v]) for v in outside)
        return sum(max(0, count - size + 1) ** 2 for count in counts.values())

    def edges():
        return sorted((u, v) for u, near in enumerate(neighbors) for v in near if u < v)

    score = penalty()
    if score == 0:
        return edges()
    for _ in range(3500):
        if not moves:
            break
        u, v = rng.choice(moves)
        if v in neighbors[u]:
            detach(u, v)
            undo = attach
        elif admissible(u, v):
            attach(u, v)
            undo = detach
        else:
            continue
        proposal = penalty()
        if proposal == 0:
            return edges()
        if proposal > score and rng.random() > 0.08 ** (proposal - score):
            undo(u, v)
        else:
            score = proposal
    return None


def rediscover():
    rng = random.Random(253)
    for trial in range(1, 655):
        for size in (5, 7, 6):
            found = search_trial(rng, size)
            if found is not None:
                assert found == EDGES
                print(f"Rediscovered the recorded edge list in round {trial}, core size {size}.")
                return
    raise AssertionError("Deterministic search did not recover the recorded witness")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rediscover", action="store_true", help="also replay the seeded search")
    if parser.parse_args().rediscover:
        rediscover()
    verify()
