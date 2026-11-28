"""Check the first-release argument exactly, using only the Python standard library."""

from fractions import Fraction
from itertools import combinations


def is_witness(speeds, count, numerator, denominator):
    """The circular distance times the denominator is an integer."""
    residues = [(numerator * v) % denominator for v in speeds]
    return all(count * min(r, denominator - r) >= denominator for r in residues)


def first_releases(speeds, p, w):
    return [
        Fraction(a * w + sign, p * w)
        for a in range(p)
        for sign in (-1, 1)
        if is_witness(speeds, p, a * w + sign, p * w)
    ]


def check_budget(speeds, p):
    multiples = [v for v in speeds if v % p == 0]
    if not multiples:
        return False
    w = min(multiples)
    regular = [v for v in speeds if v % p]
    budget = sum((v + w - 1) // w for v in regular)
    if max(multiples) > (p - 1) * w or budget >= p - 1:
        return False

    anchors = [
        a for a in range(1, p)
        if all(w + v <= (a * v % p) * w for v in regular)
    ]
    assert len(anchors) >= p - 1 - budget
    assert all(is_witness(speeds, p, a * w - 1, p * w) for a in anchors)
    return True


def main():
    for p in (3, 5, 7, 11):
        # All subsets of this bounded window, including the endpoints.
        top = min(2 * p, p + 7)
        instances = accepted = 0
        for speeds in combinations(range(1, top + 1), p - 1):
            instances += 1
            accepted += check_budget(speeds, p)
        print(f"p={p}, speeds up to {top}: {accepted}/{instances} satisfy the criterion")

    # The two speeds above 38 use the extra budget from having three multiples of 19.
    speeds = tuple(range(1, 14)) + (38, 41, 55, 57, 76)
    assert len(speeds) == 18 and check_budget(speeds, 19)
    print("p=19, budget 17/18, witnesses:", first_releases(speeds, 19, 38))

    for p, speeds, witness in [
        (5, (1, 2, 5, 8), Fraction(3, 10)),
        (7, (1, 2, 3, 4, 7, 12), Fraction(3, 14)),
    ]:
        assert not first_releases(speeds, p, p)
        assert is_witness(speeds, p, witness.numerator, witness.denominator)
        print(f"p={p}, speeds={speeds}: no first release works; {witness} works")


if __name__ == "__main__":
    main()
