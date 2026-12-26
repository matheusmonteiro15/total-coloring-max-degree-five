module

public import TotalColoring.Defs
public import TotalColoring.SmallDegree
public import TotalColoring.BrooksArboricity
public import TotalColoring.Eulerian
public import TotalColoring.GoodColoring
public import TotalColoring.DegreeFour
public import TotalColoring.FiveRegularDecomp
public import TotalColoring.FiveRegularColoring
public import TotalColoring.DegreeFive

/-!
# Total Coloring Conjecture for Maximum Degree at Most 5 (Kostochka 1996)

Root module exporting the complete sorry-free Lean 4 / Mathlib formalization of:
- Kostochka (1996), Theorems 1, 2, and 3:
  every loopless finite multigraph with maximum degree $\le 4$ is totally $6$-colorable,
  every loopless $5$-regular finite multigraph with a perfect matching is totally $7$-colorable,
  and every loopless finite multigraph with maximum degree $\le 5$ is totally $7$-colorable.
- Rosenfeld (1971) and Vijayaditya (1971):
  every finite simple graph with $\Delta(G) \le 3$ is totally $5$-colorable (and satisfies
  $\chi''(G) \le \Delta(G) + 2$).
- Borodin (1976) and Kronk–Mitchem (1975):
  every connected finite simple graph with $\Delta(G) \le 4$ and $G \not\cong K_5$ has
  vertex arboricity at most $2$.
- Verbatim `formal-conjectures` target `TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five`.
-/
