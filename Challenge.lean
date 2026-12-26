module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Finset.Card

/-!
# Challenge: Total Coloring Conjecture for Maximum Degree at Most 5 (Kostochka 1996)

This module states six theorems on total colorings of finite simple graphs and loopless finite
multigraphs, together with the verbatim definitions from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/TotalColouring.lean` and the verbatim target
statement from `FormalConjectures/Wikipedia/TotalColoringConjecture.lean` in
`google-deepmind/formal-conjectures` (commit `f1a3c195f344443d9086d175f44f3ae9a57587d2`):

1. `TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five` — Verbatim
   statement of the Total Coloring Conjecture for finite simple graphs with $\Delta(G) \le 5$:
   $\chi''(G) \le \Delta(G) + 2$.
2. `TotalColoringConjecture.kostochka_multigraph_maxDegree_le_five` — Kostochka (1996), Theorem 3:
   every loopless finite multigraph with maximum degree at most $5$ is totally $7$-colorable.
3. `TotalColoringConjecture.kostochka_five_regular_perfect_matching` — Kostochka (1996), Theorem 2:
   every loopless $5$-regular finite multigraph admitting a perfect matching is totally
   $7$-colorable.
4. `TotalColoringConjecture.kostochka_multigraph_maxDegree_le_four` — Kostochka (1996), Theorem 1:
   every loopless finite multigraph with maximum degree at most $4$ is totally $6$-colorable.
5. `TotalColoringConjecture.rosenfeld_vijayaditya_maxDegree_le_three` — Rosenfeld (1971) /
   Vijayaditya (1971): every finite simple graph with $\Delta(G) \le 3$ is totally $5$-colorable.
6. `TotalColoringConjecture.borodin_kronk_mitchem_vertex_arboricity` — Borodin (1976) /
   Kronk–Mitchem (1975): every connected finite simple graph with $\Delta(G) \le 4$ and
   $G \not\cong K_5$ partitions its vertex set into two induced forests (vertex arboricity $\le 2$).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- A function `c` on the vertices and edges of `G` (an element of `V ⊕ G.edgeSet`) is a
**total colouring** if adjacent vertices, incident (distinct) edges, and each vertex together
with its incident edges receive different colours. -/
def IsTotalColoring {ι : Type*} (c : V ⊕ G.edgeSet → ι) : Prop :=
  (∀ u v, G.Adj u v → c (Sum.inl u) ≠ c (Sum.inl v)) ∧
  (∀ e f : G.edgeSet, e ≠ f → (∃ v, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) →
    c (Sum.inr e) ≠ c (Sum.inr f)) ∧
  (∀ (v : V) (e : G.edgeSet), v ∈ (e : Sym2 V) → c (Sum.inl v) ≠ c (Sum.inr e))

/-- `G` is **totally `n`-colourable** if it has a total colouring with `n` colours. -/
def TotalColorable (n : ℕ) : Prop :=
  ∃ c : V ⊕ G.edgeSet → Fin n, G.IsTotalColoring c

/-- The **total chromatic number** `χ''(G)`: the least number of colours in a total colouring. -/
noncomputable def totalChromaticNumber : ℕ :=
  sInf {n | G.TotalColorable n}

end SimpleGraph

/-- A finite multigraph with vertex type `V` and edge type `E`, given by its incidence map
assigning each edge its unordered pair of endpoints in `Sym2 V`. -/
structure Multigraph (V E : Type*) where
  ends : E → Sym2 V

namespace Multigraph

section Basic

variable {V E : Type*} (G : Multigraph V E)

/-- A multigraph is loopless if no edge has both endpoints equal. -/
def IsLoopless : Prop :=
  ∀ e : E, ¬ (G.ends e).IsDiag

/-- A proper total coloring of a loopless multigraph `G` with colors in `ι`. -/
def IsTotalColoring {ι : Type*} (fv : V → ι) (fe : E → ι) : Prop :=
  (∀ e : E, ∀ u v : V, G.ends e = s(u, v) → fv u ≠ fv v) ∧
  (∀ e₁ e₂ : E, e₁ ≠ e₂ → (∃ v : V, v ∈ G.ends e₁ ∧ v ∈ G.ends e₂) → fe e₁ ≠ fe e₂) ∧
  (∀ (v : V) (e : E), v ∈ G.ends e → fv v ≠ fe e)

/-- `G` is totally `k`-colorable if it admits a proper total coloring with `k` colors. -/
def TotalColorable (k : ℕ) : Prop :=
  ∃ (fv : V → Fin k) (fe : E → Fin k), G.IsTotalColoring fv fe

end Basic

section Finite

variable {V E : Type*} [Fintype E] (G : Multigraph V E)

/-- The degree of a vertex `v` in a loopless finite multigraph: the number of edges incident to `v`. -/
noncomputable def degree (v : V) : ℕ :=
  by classical exact (Finset.univ.filter fun e : E => v ∈ G.ends e).card

/-- A multigraph has maximum degree at most `d` if every vertex has degree at most `d`. -/
def MaxDegreeLE (d : ℕ) : Prop :=
  ∀ v : V, G.degree v ≤ d

/-- A multigraph is `d`-regular if every vertex has degree `d`. -/
def IsRegularOfDegree (d : ℕ) : Prop :=
  ∀ v : V, G.degree v = d

/-- A perfect matching of `G` is a subset of edges `π` such that every vertex is incident
to a unique edge in `π`. -/
def IsPerfectMatching (π : Finset E) : Prop :=
  by classical exact ∀ v : V, (π.filter fun e => v ∈ G.ends e).card = 1

end Finite

end Multigraph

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
    G.totalChromaticNumber ≤ G.maxDegree + 2 := by
  sorry

/--
**Kostochka (1996), Theorem 3.**

Every loopless finite multigraph of maximum degree at most $5$ is totally $7$-colorable.
-/
theorem kostochka_multigraph_maxDegree_le_five
    {V E : Type*} [Fintype V] [Fintype E]
    (G : Multigraph V E) (hloop : G.IsLoopless) (hdeg : G.MaxDegreeLE 5) :
    G.TotalColorable 7 := by
  sorry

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
  sorry

/--
**Kostochka (1996), Theorem 1.**

Every loopless finite multigraph of maximum degree at most $4$ is totally $6$-colorable.
-/
theorem kostochka_multigraph_maxDegree_le_four
    {V E : Type*} [Fintype V] [Fintype E]
    (G : Multigraph V E) (hloop : G.IsLoopless) (hΔ : G.MaxDegreeLE 4) :
    G.TotalColorable 6 := by
  sorry

/--
**Rosenfeld (1971) and Vijayaditya (1971).**

Every finite simple graph of maximum degree at most $3$ is totally $5$-colorable.
-/
theorem rosenfeld_vijayaditya_maxDegree_le_three
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : G.maxDegree ≤ 3) :
    G.TotalColorable 5 := by
  sorry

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
  sorry

end TotalColoringConjecture
