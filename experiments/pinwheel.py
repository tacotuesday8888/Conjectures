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


def grouped_window_graph(a_period, b_period, b_count, c_count):
    """One A, b_count Bs, and c_count Cs must occur in their respective windows.

    The C window is one day longer than the B window. A suffix records a full
    B window. Appending a symbol determines all three constraints at its end.
    """
    suffixes = set()
    for letters in product("ABC", repeat=b_period):
        word = "".join(letters)
        if word.count("B") >= b_count and all(
            "A" in word[start:start + a_period] for start in range(b_period - a_period + 1)
        ):
            suffixes.add(word)
    edges = {s: [s[1:] + x for x in "ABC"
                 if s[1:] + x in suffixes and (s + x).count("C") >= c_count]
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
    return len(suffixes), sum(map(len, edges.values())), longest


def verify_cutoff_22_obstruction():
    periods = (5,) + (11,) * 3 + (12,) * 6
    modified = sum(Fraction(1, p + (p >= 11)) for p in periods)
    assert modified < TARGET + Fraction(1, 22)
    assert sum(Fraction(1, p) for p in periods) > TARGET
    states, edges, longest = grouped_window_graph(5, 11, 3, 6)
    print(f"Cutoff 22: {periods}, modified density {modified}, "
          f"{states} suffixes, {edges} transitions, longest path {longest} edges")


def verify_nine_task_obstruction():
    periods = (7, 9, 9) + (10,) * 6
    potential = sum(Fraction(1, p) for p in periods[:-1])
    density = potential + Fraction(1, periods[-1])
    assert potential == Fraction(109, 126) < TARGET < density == Fraction(304, 315)
    states, edges, longest = grouped_window_graph(7, 9, 2, 6)
    assert (states, edges, longest) == (15017, 1020, 27)
    print(f"Nine-task potential: {periods}, first eight {potential}, density {density}, "
          f"{states} suffixes, {edges} transitions, longest path {longest} edges")


def verify_five_minimum_obstruction():
    """A p-day window needs one occurrence of each task of period p.

    Track the ages of the most recent occurrences of each period class, with
    one age per task. Initially every age is zero, so the prefix starts with
    the most permissive history. A feasible schedule yields a path of every
    length by taking the class it executes on each successive day.
    """
    periods = (5, 8, 10, 11, 11, 11, 11, 13, 13)
    classes = ((0, 1), (1, 2), (2, 3), (3, 7), (7, 9))
    oldest = [(end - 1, periods[start]) for start, end in classes]
    potential = sum(Fraction(1, p) for p in periods[:-1])
    density = potential + Fraction(1, periods[-1])
    assert potential == Fraction(4951, 5720) < TARGET < density == Fraction(5391, 5720)
    states = {bytes(len(periods))}
    for day in range(1, 133):
        successors = set()
        for state in states:
            older = bytes(age + 1 for age in state)
            for start, end in classes:
                # Run this class. Keep the newest occurrences, youngest first.
                updated = older[:start] + bytes(1) + older[start:end - 1] + older[end:]
                if all(updated[i] < period for i, period in oldest):
                    successors.add(updated)
        if day == 132:
            assert len(states) == 1000 and not successors
        states = successors
    print(f"Minimum-five potential: {periods}, first eight {potential}, "
          f"density {density}, no reachable state after {day} days")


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
    verify_nine_task_obstruction()
    verify_five_minimum_obstruction()


if __name__ == "__main__":
    main()
