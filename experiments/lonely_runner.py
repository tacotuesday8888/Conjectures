"""Check the first-release argument exactly, using only the Python standard library."""

from fractions import Fraction
from itertools import combinations
from math import gcd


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


def check_release_obstruction():
    """Check unit and nonunit anchors for prime and composite runner counts."""
    for p in range(5, 500):
        small = tuple(range(1, p - 2))
        speeds = small + (p, 2 * p - 2)
        for a in range(p):
            g = gcd(a, p)
            if g > 1:
                blocker = p // g
            else:
                inverse = pow(a, -1, p)
                blocker = inverse if inverse <= p - 3 else 2 * p - 2
            assert blocker in speeds
            assert not is_witness([blocker], p, a * p - 1, p * p)
            assert not is_witness([blocker], p, (p - a) * p + 1, p * p)
        assert is_witness(speeds, p, 2 * p + 1, 2 * p * (p - 1))
        assert is_witness(speeds, p - 2, 1, p - 2)
    print("Both shifts fail and the optimum is attained for every count from 5 through 499.")


def check_exact_forbidden_pairs():
    """At a left shift, nonmultiples of p fail on at most two nonzero anchors."""
    for p in (2, 3, 5, 7, 11, 13, 17, 19):
        for w in (p, 2 * p, 3 * p):
            for v in range(1, 5 * p * p):
                if v % p == 0:
                    continue
                q = v // w
                excluded = {(r * pow(v, -1, p)) % p for r in (q, q + 1)} - {0}
                direct = {a for a in range(1, p)
                          if not is_witness([v], p, a * w - 1, p * w)}
                assert excluded == direct
    speeds = (*range(1, 15), 19, 20, 21, 38)
    roots = [(r * pow(v, -1, 19)) % 19 for v in speeds if v % 19
             for r in (v // 19, v // 19 + 1) if r % 19]
    assert len(roots) == 18 and sum(roots) % 19 == 5
    assert set(range(1, 19)) - set(roots) == {6, 9, 14, 18}
    print("Exact residue pairs agree with circular distances; the sum detects a surviving anchor at equality.")


def main():
    check_release_obstruction()
    check_exact_forbidden_pairs()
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
