# Minimum-period-five pinwheel scheduling

A schedule selects one task on each integer day. A task of period a must appear at least once in every block of a consecutive days. The target is Kawamura's conjecture with the smallest integer period equal to five. Write D for the sum of the reciprocals of all periods. Does D ≤ 13/15 guarantee a schedule for every finite number of tasks? [Original conjecture, §3, p. 356](https://doi.org/10.1007/978-981-96-0668-9_23)

## Six tasks and sharpness

Lean verifies every instance with at most six tasks and no upper bound on the periods. With at most five tasks, repeat them round robin. With six, the following eight cyclic words suffice.

| Repeated word | Largest cyclic gaps for tasks A through F |
| --- | --- |
| CBADECBADF | 5,5,5,5,10,10 |
| ABECFABDCEABFCD | 5,5,5,8,8,8 |
| DCABDCEABFDCABE | 5,5,6,6,8,15 |
| ECADBEACFDBAECDABF | 5,6,6,7,7,9 |
| BDACBFEADBCAE | 5,5,7,7,7,13 |
| CEABFCDABECABD | 5,5,5,7,8,14 |
| BFAECBDACEBFADCBEACD | 5,5,6,7,7,10 |
| AEBCDAEABCDF | 5,6,6,6,7,12 |

A word works whenever each task's deadline is at least the corresponding cyclic gap. To check coverage, cap each sorted deadline at 15 and remember that a capped entry can be arbitrarily large. There are 3,003 possible capped profiles. The nine maximal profiles missed by the eight words all force density above 13/15. The only borderline infimum occurs at (5,6,6,6,6,∞), since the first five reciprocals already sum to 13/15. Any finite sixth period contributes a positive amount. The experiment prints all nine bounds, and Lean proves coverage for arbitrary integer deadlines with rational inequalities. Wu and Peng's Theorems 1–2 already cover six, seven and eight tasks with real periods at density 13/15. The integer six-task case here is an independent short certificate. The earlier Fujiwara et al. schedule pool also covers it. [Wu and Peng](https://doi.org/10.5281/zenodo.24591403) [Published schedule pool](https://github.com/grzegorz-gutowski/pinwheel_scheduling/blob/c133a7159fc26d41612111a412ee3e57c720414d/packing_plans/combined.txt)

Kawamura's sharpness example is (5,6,6,6,6,M). On a day running the last task, look back at the preceding five days for a day t running the first. The six-day block starting at t needs all four period-six tasks, the last task, and two appearances of the period-five task. Seven executions cannot fit. This shows the proposed density cannot be increased. Lean verifies this argument for every finite positive M.

## Arbitrarily many tasks

Reserve every fifth day for the shortest-period task. Compress the other four days into four consecutive slots. A block of a days contains at least ⌊4a/5⌋ such slots. A schedule meeting these compressed periods gives an actual schedule after inserting the reserved days. The tempting step that the compressed density is always at most 5/6 fails for (5,6,6,6,6). The original density is 13/15 and the four compressed periods are all four.

When every other period a is at least 47, the inequality 40a ≤ 51⌊4a/5⌋ holds, by checking 47 through 50 and then using ⌊4a/5⌋ ≥ (4a−4)/5. The compressed density is at most (51/40)(13/15−1/5)=17/20. Theorem 4 of Fujiwara et al. then supplies a schedule. Lean verifies the reduction with that published result as an explicit hypothesis. The six-task and sharpness theorems are unconditional. [Published Theorem 4](https://arxiv.org/html/2611.10624v1)

Two attempted finite reductions gave domains that are too large. At cutoff 18 the modified-density test admits (5,5,5,7,9,12), an unschedulable instance whose true density exceeds 13/15. At cutoff 22 the obstruction is (5,11,11,11,12,12,12,12,12,12), again above the target density. The [experiment](../experiments/pinwheel.py) checks both using finite-state searches. A full proof still needs to handle arbitrarily many tasks with shorter residual periods and the rounding losses they cause.

### A nine-task reduction and its limit

The published folding operation merges the two smallest densities into twice the second-smallest. If there are n ≥ 10 tasks and the sum of all but the smallest density is at most 13/15, the new density is at most 26/(15(n−1)) ≤ 26/135 < 1/5. The sum of all but the smallest density cannot increase. Both folded tasks have density below 1/5, so a task of period exactly five survives each fold. Starting at the original density threshold and iterating gives nine real-period tasks of minimum period **exactly five**. We tested whether these two conditions would suffice to schedule every nine-task profile. [Folding identity, §2](https://arxiv.org/html/2611.10624v1) · [Ordinary density through eight tasks](https://doi.org/10.5281/zenodo.24591403)

Allowing minimum period **at least five** in that proposed certificate fails. Consider periods (7,9,9,10,10,10,10,10,10). The first eight reciprocals sum to 109/126, below 13/15 by 1/630. The true density is 304/315. Label the period-seven task A, the period-nine tasks B, and the six period-ten tasks C. Every ten days include at least six Cs, leaving at most four other days.

Any B and its next two B occurrences span at most ten days, because both B tasks must occur within the nine days following the first B. There cannot be two As inside that span, as three Bs plus two As would need five non-C days. Consequently any two consecutive As have at least two Bs strictly between them. Otherwise the last B before the first A and its second successor would enclose both As. Take ten successive A-to-A gaps, omitting the initial A and including the final A. These gaps span at most 70 days and contain at least ten As and twenty Bs. Seven consecutive ten-day windows contain at most 28 non-Cs. This proves infeasibility.

The experiment gives a second proof. Its vertices are nine-day words over A, B and C satisfying the internal A and B constraints. An edge shifts by one day and requires six Cs in the resulting ten-day window. The 15,017 vertices have 1,020 edges and the longest path has 27 edges. An infinite schedule would yield an infinite path. This first example uses shortest period seven.

Requiring minimum period exactly five still admits (5,8,10,11,11,11,11,13,13). Its first eight reciprocals sum to 4951/5720, below the target by 19/17160, and its true density is 5391/5720. Group equal-period tasks. For a class with multiplicity m and period p, every block of p days must contain at least m executions of the class. Keep the ages of its m most recent executions. A transition advances every age by one, inserts zero for the selected class and discards its oldest age. Reject a state when its oldest age in any class reaches that class's period. Starting all ages at zero gives the most permissive history. The [exact experiment](../experiments/pinwheel.py) finds 1,000 states after 131 days and none after 132. Any perpetual schedule would have survived every step.

A smaller [binary certificate](../certificates/pinwheel-five.bin) gives a proof independent of trusting the exhaustive search. Its 7,422 rows store lower bounds on the nine ages. For each of the five choices, either the next ages miss a deadline or they are componentwise at least as large as the bounds in an earlier row. The final row has all bounds zero. A perpetual schedule would therefore give a strictly decreasing sequence of natural-number row indices. Lean checks every transition and the link from the actual nine labeled tasks to this contradiction. The [generator](../experiments/pinwheel_certificate.py) rebuilds the 207,816-byte certificate from scratch. [Lean soundness proof](../Conjectures/PinwheelFiveObstruction.lean) · [Kernel checks](../Conjectures/PinwheelFiveCheck.lean)

A surviving restriction comes from keeping the identity of the two tasks merged by the final fold. Let s be the new density and D the final total. The predecessor had two smallest densities a and s/2. Its potential, the total less a, is exactly D−s/2. Hence some folded coordinate must satisfy D−s/2 ≤ 13/15. It is strictly smaller than 1/5 and half of it is at most every unaffected density. In the minimum-seven example even s=1/7 gives D−s/2 ≥ 563/630 > 13/15. In the minimum-five example the unique 1/5 is untouched, so s ≤ 1/8 and D−s/2 ≥ 10067/11440 > 13/15. Neither example can arise from a final fold at this budget. The two inequalities, s/2 at most every unaffected density and D−s/2 ≤ 13/15, describe exactly which positive profiles can come from one fold of a predecessor meeting the potential bound: split s into two equal densities s/2. The remaining question is whether the profiles reachable from an original instance admit a schedule. For nine tasks supplied directly, the original total-density bound still applies. [Formal fold identities](../Conjectures/PinwheelFold.lean)

An independent reviewer checked the positive integer domains, the exact minimum of five, and the half-open window on every integer start day. The review recomputed the eight maximum-gap vectors, the coverage of 3,003 capped profiles, and the boundary case in which the last reciprocal can approach zero. Allowing idle days in the original set formulation gives the same feasibility question for these nonempty instances because idle days can be assigned to an existing task.
