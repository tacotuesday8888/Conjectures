# Lonely runners

Given a nonempty set of `n` distinct positive integer speeds, find a positive time when each position on the unit circle is at distance at least `1/(n+1)` from zero. The original conjecture quantifies over all such sets. Repeated absolute relative speeds, opposite signs and a change of the watched runner do not affect the distance condition. For the reduction from arbitrary real speeds see [Bohman, Holzman and Kleitman, §4](https://doi.org/10.37236/1602) and [Perarnau and Serra, §2](https://arxiv.org/html/2409.20160v2).

## Moving off a rational time

Let the total runner count be a prime p. Choose an integer w > 1. Suppose each speed divisible by p lies between w and (p−1)w inclusive. For each other speed v, charge ⌈v/w⌉ against a budget of p−2. If their total charge fits, a witness exists.

Start with the p−1 times a/p, for 1 ≤ a < p. Shift one of them to the left by 1/(pw). A multiple of p now has displacement v/(pw) from its old integer position, between 1/p and 1−1/p. For a nonmultiple, let r be the least nonnegative residue of av modulo p. The shifted position, up to an integer, is (r−v/w)/p. Discard a whenever r ≤ ⌈v/w⌉. Multiplication by v permutes the nonzero residues, so at most ⌈v/w⌉ choices are lost. A remaining choice satisfies 1 ≤ r−v/w ≤ p−1 simultaneously for all the nonmultiples. This proves the sufficient condition. A related shifting and counting argument appears in [Allikvere, Lemma 4.6](https://arxiv.org/html/2609.02604v2).

For 19 runners choose the 18 speeds 1 through 13, then 38, 41, 55, 57, 76. With w=38 the charge is 13+2+2=17. Taking a=6 gives time 227/722. Both the general criterion and this concrete real-distance certificate appear in the Lean sources.

## What breaks at equality

Let p ≥ 5 be an integer and take the p−1 speeds 1 through p−3, followed by p and 2p−2. Try all times a/p−1/p² modulo one. At a=0 the speed 1 fails. When a is a unit modulo p, take its inverse u between 1 and p−1. If u ≤ p−3, speed u fails since au has residue one. If u=p−2 then a(2p−2) has residue one. If u=p−1 then a(2p−2) has residue two. Both residues fail for the last speed because (2p−2)/p lies strictly between one and two. When a is a nonunit, choose v=p/gcd(a,p). This small speed is at most p/2 and at most p−3 for composite p ≥ 6, and av is divisible by p. Its distance at the shifted time is v/p² < 1/p. Reflection t↦−t deals with the positive shifts. Thus exhausting all first shifts cannot prove the conjecture, for any count in the family.

Instead use time (2p+1)/(2p(p−1)). For every small speed the position stays between 1/p and 1−1/p, as seen by checking the increasing endpoints 1 and p−3. Speed p reaches 1+3/(2(p−1)). Speed 2p−2 reaches 2+1/p. This works for every integer p ≥ 5. For p=5, the even simpler time 3/10 gives the four distances 3/10, 2/5, 1/2, 2/5.

The exact maximum clearance on this family is **1/(p−2)**. Set q=p−2. At t=1/q the small speeds give residues 1 through q−1 and the two extra speeds both give residue 2, so clearance 1/q is achieved. Conversely, among the q circular gaps between 0,t,…,(q−1)t one has length at most 1/q. The corresponding index difference is one of the small speeds. Coincident points give clearance zero for their difference. This upper bound works at every real time. Lean verifies both bounds, both signs of the failed shift, and the number of distinct speeds. These examples also fit into the literature on two modifications of the consecutive-speed set. [Related classification and finite census](https://arxiv.org/html/2608.13599)

## A sharper count and the remaining obstruction

If p divides w and p does not divide v, then v/w is nonintegral. Write q=⌊v/w⌋. The exact forbidden residues of av are q and q+1 modulo p. This follows by testing whether the distance from r−v/w to a multiple of p is strictly less than one. Drop zero because a is nonzero. Multiplying each residue by v⁻¹ gives its forbidden anchor.

For odd p, if the total number of forbidden anchors counted with multiplicities is p−1 but their sum is nonzero modulo p, an anchor survives. Otherwise every nonzero residue would occur exactly once and their sum would be zero. At p=w=19, speeds 1 through 14 followed by 19,20,21,38 give 18 exclusions with sum 5 modulo 19. The remaining anchors are 6,9,14,18. The failure family above shows that the exclusions can also form a perfect cover. The next mathematical obstacle is to classify perfect covers or find a second time scale that handles each one.

The [exact experiment](../experiments/lonely_runner.py) tests the first criterion on all 46,986 sets in four specified finite windows. Exactly 1,032 meet its hypotheses. It checks the two-residue formula separately and tests the failure family for every runner count from 5 through 499. Finite counts measure the scope of the test. The general conjecture remains open.

An independent reviewer compared `Apart` with the published distance to the nearest integer, checked the extra stationary runner in the denominator, and verified the distinct-speed count. The upper bound in `releaseFamily_exact` quantifies over every real time. A separate calculation of the piecewise-linear maximum agreed for every count from 5 through 29.
