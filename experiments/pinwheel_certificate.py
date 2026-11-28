"""Generate the descending certificate for the five-class pinwheel obstruction.

A row gives componentwise lower bounds on nine ages. Each possible move either
misses a deadline or leads to ages at least as large as an earlier row's bounds.
The final row has all bounds zero. Lean checks this property of the binary data.
"""

import argparse
import struct
from pathlib import Path

PERIODS = (5, 8, 10, 11, 11, 11, 11, 13, 13)
CLASSES = ((0, 1), (1, 2), (2, 3), (3, 7), (7, 9))
OLDEST = tuple(end - 1 for _, end in CLASSES)
RECORD = struct.Struct("<Q5I")
CERTIFICATE = Path(__file__).resolve().parents[1] / "certificates" / "pinwheel-five.bin"


def successor_sources(start, end):
    """The new age is zero for a fresh occurrence and one plus its source otherwise."""
    sources = list(range(len(PERIODS)))
    sources[start] = None
    for slot in range(start + 1, end):
        sources[slot] = slot - 1
    return sources


def certificate_rows():
    moves = [successor_sources(start, end) for start, end in CLASSES]
    states, destinations = [], []
    # covers[k][a] is a bitset of earlier rows whose kth lower bound is ≤ a.
    covers = [[0] * 15 for _ in PERIODS]
    visiting = set()

    def covered_by(ages):
        candidates = covers[0][ages[0]]
        for slot in range(1, len(ages)):
            candidates &= covers[slot][ages[slot]]
            if not candidates:
                return -1
        return candidates.bit_length() - 1

    def prove_dead(ages):
        known = covered_by(ages)
        if known >= 0:
            return known
        if ages in visiting:
            raise ValueError("A reachable cycle defeats this search")
        visiting.add(ages)
        children = []
        for sources in moves:
            following = tuple(0 if j is None else ages[j] + 1 for j in sources)
            missed = [k for k in OLDEST if following[k] >= PERIODS[k]]
            if not missed:
                prove_dead(following)
            children.append((following, missed))

        # Weaken each age bound as far as these five explanations permit.
        required = [0] * len(ages)
        targets = []
        for sources, (following, missed) in zip(moves, children, strict=True):
            if missed:
                # One missed deadline suffices. Prefer reusing a bound already needed.
                k = min(missed, key=lambda k: max(0, PERIODS[k] - 1 - required[sources[k]]))
                j = sources[k]
                required[j] = max(required[j], PERIODS[k] - 1)
                targets.append(-1)
            else:
                index = covered_by(following)
                assert index >= 0
                targets.append(index)
                for k, j in enumerate(sources):
                    if j is not None:
                        required[j] = max(required[j], states[index][k] - 1)
        visiting.remove(ages)
        bounds = tuple(required)
        assert all(a <= b for a, b in zip(bounds, ages, strict=True))
        known = covered_by(bounds)
        if known >= 0:
            return known
        index = len(states)
        states.append(bounds)
        destinations.append(targets)
        for slot, bound in enumerate(bounds):
            for age in range(bound, len(covers[slot])):
                covers[slot][age] |= 1 << index
        return index

    root = prove_dead((0,) * len(PERIODS))
    # Keep only rows used to derive the final contradiction.
    used = set()
    pending = [root]
    while pending:
        index = pending.pop()
        if index not in used:
            used.add(index)
            pending.extend(j for j in destinations[index] if j >= 0)
    ordered = sorted(used)
    new_index = {old: i for i, old in enumerate(ordered)}
    assert ordered[-1] == root
    for old in ordered:
        packed = sum(age << (4 * k) for k, age in enumerate(states[old]))
        yield packed, [len(ordered) if j < 0 else new_index[j] for j in destinations[old]]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the tracked certificate")
    args = parser.parse_args()
    encoded = bytearray()
    for state, destinations in certificate_rows():
        encoded.extend(RECORD.pack(state, *destinations))
    if args.write:
        CERTIFICATE.write_bytes(encoded)
    elif CERTIFICATE.read_bytes() != encoded:
        raise ValueError("The stored certificate differs from the regenerated certificate")
    print(f"{len(encoded) // RECORD.size:,} rows, {len(encoded):,} certificate bytes")


if __name__ == "__main__":
    main()
