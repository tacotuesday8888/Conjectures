# Conjectures

**One of three conjectures resolved.** A connected 30-vertex graph refutes Graffiti.pc 253. Lean proves that its girth is five, its unique modal degree is six, and its total domination number is six. The conjecture requires at least seven.

| Difficulty rank | Original claim | Result and remaining question |
| --- | --- | --- |
| 1 · Lonely Runner | For n distinct positive integer speeds, some time puts every speed at least 1/(n+1) of a lap from zero. | **Open.** A prime-count criterion yields explicit witnesses. For every p ≥ 5 the example with speeds 1,…,p−3,p,2p−2 defeats both proposed shifts and has exact best clearance 1/(p−2). The proof does not cover general speed sets. [Argument](docs/runner.md) |
| 2 · Minimum-five pinwheel scheduling | Every integer scheduling instance with minimum period five and reciprocal density at most 13/15 admits a perpetual schedule. | **Open.** Eight words cover the entire six-task case. Wu and Peng already cover through eight tasks. For any number of tasks we verify a reduction when every remaining period is at least 47, with the published 17/20 theorem as a premise. Two nine-task examples defeat a proposed shortcut. The final fold imposes a stronger restriction, and the general case remains open. [Argument](docs/pinwheel.md) |
| 3 · Graffiti.pc 253 | In every finite simple connected graph of girth at least five, total domination number is at least one plus the smallest modal degree. | **False.** The counterexample has 53 edges. Vertices 0–5 form a minimum total dominating set. [Argument and statement review](docs/graph.md) · [Lean proof](Conjectures/Graffiti253.lean) |

## Reproduce

With [Elan](https://github.com/leanprover/elan) and Python 3.10 or newer, run these commands from a clean checkout. The repository pins Lean 4.36.0, mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and every transitive dependency.

```sh
lake exe cache get $(sed -nE 's/^(public )?import (Mathlib[^ ]*)$/\2/p' Conjectures/*.lean | sort -u)
lake build
lake env lean Audit.lean
python3 experiments/domination.py --rediscover
python3 experiments/lonely_runner.py
python3 experiments/pinwheel.py
python3 experiments/pinwheel_certificate.py
shasum -a 256 -c docs/papers/SHA256SUMS
```

The [axiom audit](Audit.lean) prints theorem dependencies and fails if a checked theorem uses anything beyond `propext`, `Classical.choice`, and `Quot.sound`. Lean checks the graph and schedule certificates directly. The search scripts help reproduce the discovery and its failed alternatives. The [dated bibliography](docs/bibliography.md) records source statements, prior results, and access limitations. The [paper archive](docs/papers) includes licenses and checksums.
