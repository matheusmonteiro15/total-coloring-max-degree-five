# Kostochka's Theorem: Total Coloring of Multigraphs with Maximum Degree at Most Five

A complete, sorry-free Lean 4 (`v4.37.1`) / Mathlib formalization of **A. V. Kostochka's theorem** (1996, *Discrete Math.* 162, pp. 199–214), proving that every loopless finite multigraph of maximum degree at most $5$ is totally $7$-colorable, together with the supporting theorems of **Rosenfeld (1971) / Vijayaditya (1971)** ($\Delta \le 3$) and **Borodin (1976) / Kronk–Mitchem (1975)** (vertex arboricity $\le 2$ for connected graphs with $\Delta \le 4, G \not\cong K_5$).

In particular, this repository proves verbatim the `research solved` target `TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/f1a3c195f344443d9086d175f44f3ae9a57587d2/FormalConjectures/Wikipedia/TotalColoringConjecture.lean):

> For every finite simple graph $G$ with $\Delta(G) \le 5$, its total chromatic number satisfies $\chi''(G) \le \Delta(G) + 2$.

## Formalized Main Results (`Challenge.lean` / `Solution.lean`)

1. **`TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five`** — Verbatim `formal-conjectures` statement: every finite simple graph $G$ with $\Delta(G) \le 5$ satisfies $\chi''(G) \le \Delta(G) + 2$.
2. **`TotalColoringConjecture.kostochka_multigraph_maxDegree_le_five`** — **Kostochka (1996), Theorem 3:** every loopless finite multigraph with maximum degree at most $5$ is totally $7$-colorable.
3. **`TotalColoringConjecture.kostochka_five_regular_perfect_matching`** — **Kostochka (1996), Theorem 2:** every loopless $5$-regular finite multigraph with a perfect matching is totally $7$-colorable.
4. **`TotalColoringConjecture.kostochka_multigraph_maxDegree_le_four`** — **Kostochka (1996), Theorem 1:** every loopless finite multigraph with maximum degree at most $4$ is totally $6$-colorable.
5. **`TotalColoringConjecture.rosenfeld_vijayaditya_maxDegree_le_three`** — **Rosenfeld (1971) / Vijayaditya (1971):** every finite simple graph with $\Delta(G) \le 3$ is totally $5$-colorable.
6. **`TotalColoringConjecture.borodin_kronk_mitchem_vertex_arboricity`** — **Borodin (1976) / Kronk–Mitchem (1975):** every connected finite simple graph with $\Delta(G) \le 4$ and $G \not\cong K_5$ partitions its vertices into two induced forests (vertex arboricity $\le 2$).

## Proof Structure (~25,000 lines across 9 modules)

- `Challenge.lean`: self-contained Mathlib-only specification of the verbatim `SimpleGraph` total-coloring definitions, `Multigraph` definitions, and all six target theorems.
- `TotalColoring/Defs.lean` (588 lines): core definitions for `SimpleGraph` and `Multigraph` total colorings, degrees, cuts, induced/restricted sub-multigraphs, handshaking lemmas, and component reduction.
- `TotalColoring/SmallDegree.lean` (2,028 lines): complete proof of $\chi''(G) \le \Delta(G) + 2$ for $\Delta(G) \le 3$ via maximal independent sets and $\Delta \le 3$ edge-coloring (Rosenfeld 1971 / Vijayaditya 1971).
- `TotalColoring/BrooksArboricity.lean` (1,565 lines): self-contained proofs of Brooks' theorem for $\Delta \le 3$ (used in Stage 2 of Kostochka's Theorem 2) and the Borodin (1976) / Kronk–Mitchem (1975) vertex-arboricity theorem for $\Delta \le 4$ (used in Kostochka's Theorem 1).
- `TotalColoring/Eulerian.lean` (694 lines): balanced Eulerian edge-partitioning lemma (splitting a finite loopless multigraph into two edge-disjoint subgraphs with vertex degrees balanced within $\pm 1$).
- `TotalColoring/GoodColoring.lean` (1,548 lines): Kostochka's Lemma 3 (*good* edge-colorings with $3$ colors avoiding monochromatic paths of length $3$ / Kempe-chain recoloring).
- `TotalColoring/DegreeFour.lean` (2,381 lines): Kostochka's Theorem 1 (Lemmas 1–2, minimal counterexample analysis, Borodin's arboricity partition, and Lemma 3 good edge-coloring) proving every loopless multigraph with $\Delta \le 4$ is totally $6$-colorable.
- `TotalColoring/FiveRegularDecomp.lean` (8,022 lines): Kostochka's Lemma 5 (extremal decomposition of a loopless $5$-regular multigraph with a perfect matching into $(\pi, V_1, V_2, F_1, F_2, F_3)$ optimizing $|F_3|$ and auxiliary structural invariants).
- `TotalColoring/FiveRegularColoring.lean` (5,194 lines): Kostochka's Theorem 2 (6-stage total $7$-coloring of a loopless $5$-regular multigraph with a perfect matching from the Lemma 5 decomposition, using Brooks' theorem for $\Delta \le 3$ and Kempe-chain recolorings across Stages 1–6).
- `TotalColoring/DegreeFive.lean` (2,962 lines): Kostochka's Lemmas 6–8, Tutte's matching theorem / $3$-edge-cut reduction, Theorem 3 (every loopless multigraph with $\Delta \le 5$ is totally $7$-colorable), and the final `SimpleGraph` theorem $\chi''(G) \le \Delta(G) + 2$ for $\Delta(G) \le 5$.
- `TotalColoring.lean` & `Solution.lean`: root library export and sorry-free proofs matching `Challenge.lean`.

## Verification

```bash
lake --wfail build TotalColoring Solution
python3 scripts/check-lean-sources.py
ruby test/validate_formalization_test.rb
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Packaged for submission to the [Palomar Registry](https://submit.palomar-registry.org/) (`version: "v0.4"`).
