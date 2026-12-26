module

public import TotalColoring
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Proved Solution for Total Coloring with Maximum Degree at Most 5 (Kostochka 1996)

Connects all six theorems declared in `Challenge.lean` to the complete, sorry-free proofs in
`TotalColoring`.
-/

@[expose] public section

open SimpleGraph

namespace TotalColoringConjecture

/--
**Maximum degree at most `5` (Rosenfeld and Vijayaditya for $\Delta \le 3$; Kostochka for
$\Delta = 4, 5$).**

The conjecture holds for every graph of maximum degree at most $5$.
-/
theorem total_coloring_conjecture.variants.maxDegree_le_five
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : G.maxDegree ≤ 5) :
    G.totalChromaticNumber ≤ G.maxDegree + 2 :=
  TotalColoring.kostochka_simpleGraph_maxDegree_le_five G hΔ

/--
**Kostochka (1996), Theorem 3.**

Every loopless finite multigraph of maximum degree at most $5$ is totally $7$-colorable.
-/
theorem kostochka_multigraph_maxDegree_le_five
    {V E : Type*} [Fintype V] [Fintype E]
    (G : Multigraph V E) (hloop : G.IsLoopless) (hdeg : G.MaxDegreeLE 5) :
    G.TotalColorable 7 := by
  classical
  exact G.kostochka_multigraph_maxDegree_le_five hloop hdeg

/--
**Kostochka (1996), Theorem 2.**

Every loopless $5$-regular finite multigraph possessing a perfect matching is totally
$7$-colorable.
-/
theorem kostochka_five_regular_perfect_matching
    {V E : Type*} [Fintype V] [Fintype E]
    (G : Multigraph V E) (hloop : G.IsLoopless) (hreg : G.IsRegularOfDegree 5)
    (π₀ : Finset E) (hπ₀ : G.IsPerfectMatching π₀) :
    G.TotalColorable 7 := by
  classical
  exact G.kostochka_five_regular_perfect_matching hloop hreg π₀ hπ₀

/--
**Kostochka (1996), Theorem 1.**

Every loopless finite multigraph of maximum degree at most $4$ is totally $6$-colorable.
-/
theorem kostochka_multigraph_maxDegree_le_four
    {V E : Type*} [Fintype V] [Fintype E]
    (G : Multigraph V E) (hloop : G.IsLoopless) (hΔ : G.MaxDegreeLE 4) :
    G.TotalColorable 6 := by
  classical
  exact G.kostochka_multigraph_maxDegree_le_four hloop hΔ

/--
**Rosenfeld (1971) and Vijayaditya (1971).**

Every finite simple graph of maximum degree at most $3$ is totally $5$-colorable.
-/
theorem rosenfeld_vijayaditya_maxDegree_le_three
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : G.maxDegree ≤ 3) :
    G.TotalColorable 5 := by
  classical
  exact TotalColoring.rosenfeld_vijayaditya_maxDegree_le_three G hΔ

/--
**Borodin (1976) and Kronk–Mitchem (1975).**

Every connected finite simple graph with maximum degree at most $4$ that is not isomorphic to
$K_5$ has vertex arboricity at most $2$, i.e. its vertex set partitions into two sets each
inducing an acyclic subgraph.
-/
theorem borodin_kronk_mitchem_vertex_arboricity
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ 4)
    (hnotK5 : ¬ (G = ⊤ ∧ Fintype.card V = 5)) :
    ∃ S : Set V, (G.induce S).IsAcyclic ∧ (G.induce Sᶜ).IsAcyclic := by
  classical
  exact TotalColoring.borodin_kronk_mitchem_vertex_arboricity G hconn hdeg hnotK5

end TotalColoringConjecture
