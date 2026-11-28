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

A sharper sufficient target is nine real tasks with largest density at most 1/5 and with the first eight densities summing to at most 13/15. For ten or more tasks, the published folding operation merges the two smallest densities into twice the second-smallest. That new density is at most 26/(15(n−1)) ≤ 26/135 < 1/5, and the potential (total density less the smallest density) does not increase. Iterating the fold reaches nine tasks. Wu and Peng cover ordinary total density for up to eight tasks. The nine-task potential certificate remains unproved. [Folding identity in §2](https://arxiv.org/html/2611.10624v1) · [Fixed-count results](https://doi.org/10.5281/zenodo.24591403)

An independent reviewer checked the positive integer domains, the exact minimum of five, and the half-open window on every integer start day. The review recomputed the eight maximum-gap vectors, the coverage of 3,003 capped profiles, and the boundary case in which the last reciprocal can approach zero. Allowing idle days in the original set formulation gives the same feasibility question for these nonempty instances because idle days can be assigned to an existing task.
