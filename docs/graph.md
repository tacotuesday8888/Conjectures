# A counterexample to Graffiti.pc 253

In 2007 Ermelinda DeLaViña recorded a conjecture connecting a graph's degree frequencies to its total domination number. Let m be the smallest degree that occurs most often. In a finite connected simple graph of girth at least five, the conjecture requires a minimum of m+1 vertices to give every vertex a selected neighbor. Selected vertices themselves must have such a neighbor. The catalog credits Desormeaux and Henning with proving the bound for girth at least seven. [Original catalog, p. 147](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf) · [Live catalog, record 253](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json)

The [53-edge list](../experiments/domination.py) defines a simple graph on 0 through 29. Its degree frequencies are as follows.

| Degree | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Number of vertices | 5 | 5 | 5 | 5 | 4 | 6 |

Thus m=6. Vertices 0 through 5 form a total dominating set. Within that set the edges 01, 23 and 45 give each member a neighbor. Every remaining vertex has a neighbor in the set. The paths 0–6–3 and 0–7–5 join the three pairs, which proves connectedness.

To check girth, intersect the neighbor sets of each pair. Adjacent vertices have zero common neighbors, excluding triangles. Distinct vertices have at most one common neighbor, excluding four-cycles. The cycle 0–1–8–20–12–0 has length five. Together these certify the exact girth. Six selected vertices suffice and the conjecture requires seven.

## How the graph was found

For a total dominating set D in a graph without triangles or squares, choose a neighbor in D for each neighbor of an outside vertex x. Two such choices cannot coincide, as this would give a four-cycle. None of the choices is adjacent to x, as this would give a triangle. Hence the degree of x plus the number of its neighbors in D is at most |D|. In particular every vertex of degree at least |D| lies in D. This led to a search that puts the desired mode on a small dominating set and spreads the remaining vertices over several lower degrees. Run `python3 experiments/domination.py --rediscover` to replay the search.

This also explains why the true minimum is exactly six. A set with at most five members would have to contain every degree-six vertex by the preceding lemma. There are six such vertices. The refutation itself only needs the explicit upper bound of six.

## Statement review

An independent review compared the Lean definitions with the author's girth, mode and total domination definitions. A bound on every total dominating set is equivalent to a bound on the minimum in a finite graph admitting such a set. The witness has a cycle and a unique mode, so both its girth and its smallest mode are unambiguous. A separate Ruby computation reconstructed all 30 adjacency masks, checked distances after deletion of individual edges, and enumerated candidate dominating sets. The Lean proof checks the actual graph; the search program is unnecessary to derive the contradiction.

As of 2026-11-27 the live author catalog marked 253 open. No earlier girth-five refutation was located in the searches recorded in the [bibliography](bibliography.md). This report makes no priority claim.
