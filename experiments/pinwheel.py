"""Verify a finite covering certificate for six integer pinwheel tasks.

Run with Python 3. Each letter is a distinct task and each word repeats forever.
Checking maximum cyclic gaps gives the least period vector supported by a word.
Clipping deadlines at the greatest of these gaps preserves box membership.
"""
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product

WORDS = (
    "CBADECBADF",
    "ABECFABDCEABFCD",
    "DCABDCEABFDCABE",
    "ECADBEACFDBAECDABF",
    "BDACBFEADBCAE",
    "CEABFCDABECABD",
    "BFAECBDACEBFADCBEACD",
    "AEBCDAEABCDF",
)
TASKS = "ABCDEF"
TARGET = Fraction(13, 15)


def maximum_gaps(word):
    """Compute consecutive occurrence distances, including across the boundary."""
    assert set(word) == set(TASKS)
    gaps = []
    for task in TASKS:
        positions = [i for i, letter in enumerate(word) if letter == task]
        following = positions[1:] + [len(word) + positions[0]]
        gaps.append(max(b - a for a, b in zip(positions, following)))
    return tuple(gaps)


def at_most(left, right):
    return all(a <= b for a, b in zip(left, right, strict=True))


def verify_rounding_obstruction():
    """Test Kawamura's fold-and-round envelope at cutoff 18.

    The upper bound on the modified density is loose enough to include an
    unschedulable instance. The initial all-zero ages optimistically treat
    every task as just having run. A genuine schedule would give a path from
    this state, since its first occurrence of each task meets the deadline.
    """
    periods = (5, 5, 5, 7, 9, 12)
    cutoff = 18
    modified = sum(Fraction(1, a + (a >= cutoff // 2)) for a in periods)
    assert modified < TARGET + Fraction(1, cutoff)
    assert sum(Fraction(1, a) for a in periods) > TARGET
    remaining = {}
    active = set()
    edges = 0

    def longest_path(age):
        nonlocal edges
        if age in remaining:
            return remaining[age]
        assert age not in active, "a reachable cycle would give an infinite schedule"
        active.add(age)
        longest = 0
        for task in range(len(periods)):
            next_age = tuple(0 if i == task else a + 1 for i, a in enumerate(age))
            if any(a >= p for a, p in zip(next_age, periods, strict=True)):
                continue
            edges += 1
            longest = max(longest, 1 + longest_path(next_age))
        active.remove(age)
        remaining[age] = longest
        return longest

    horizon = longest_path((0,) * len(periods))
    print(f"Cutoff {cutoff}: {periods}, modified density {modified}, "
          f"{len(remaining)} reachable states, {edges} transitions, "
          f"maximum legal prefix {horizon} days")


def verify_cutoff_22_obstruction():
    """A, B, C denote the one, three, and six tasks in the three period groups.

    A valid schedule induces a symbol word with at least one A per 5 days,
    at least three B per 11 days, and at least six C per 12 days. An infinite
    such word would give a cycle in the graph of admissible 11-symbol suffixes.
    """
    periods = (5,) + (11,) * 3 + (12,) * 6
    modified = sum(Fraction(1, p + (p >= 11)) for p in periods)
    assert modified < TARGET + Fraction(1, 22)
    assert sum(Fraction(1, p) for p in periods) > TARGET
    suffixes = {"".join(word) for word in product("ABC", repeat=11)
                if word.count("B") >= 3
                and all("A" in word[start:start + 5] for start in range(7))}
    edges = {s: [s[1:] + x for x in "ABC"
                 if s[1:] + x in suffixes and (s + x).count("C") >= 6]
             for s in suffixes}
    active = set()

    @cache
    def longest_path(s):
        assert s not in active, "a cycle defeats the grouped-window obstruction"
        active.add(s)
        distance = max((1 + longest_path(t) for t in edges[s]), default=0)
        active.remove(s)
        return distance

    longest = max(longest_path(s) for s in suffixes)
    print(f"Cutoff 22: {periods}, modified density {modified}, "
          f"{len(suffixes)} suffixes, {sum(map(len, edges.values()))} transitions, "
          f"longest path {longest} edges")


def main():
    boxes = [maximum_gaps(word) for word in WORDS]
    for word, gaps in zip(WORDS, boxes, strict=True):
        print(word, gaps)
    cap = max(max(box) for box in boxes)
    # A clipped entry equal to cap may denote an arbitrarily large integer.
    # Its reciprocal is strictly positive, with greatest universal lower bound 0.
    profiles = [(5, *tail) for tail in
                combinations_with_replacement(range(5, cap + 1), len(TASKS) - 1)]
    maximal_excluded = []
    for profile in reversed(profiles):
        if any(at_most(box, profile) for box in boxes):
            continue
        if any(at_most(profile, larger) for larger in maximal_excluded):
            continue
        maximal_excluded.append(profile)
    print(f"{len(profiles)} clipped profiles; {len(maximal_excluded)} maximal exclusions")
    for profile in maximal_excluded:
        lower = sum(Fraction(1, p) for p in profile if p < cap)
        assert lower > TARGET or (lower == TARGET and cap in profile)
        display = tuple("unbounded" if p == cap else p for p in profile)
        print(display, lower)
    verify_rounding_obstruction()
    verify_cutoff_22_obstruction()


if __name__ == "__main__":
    main()
