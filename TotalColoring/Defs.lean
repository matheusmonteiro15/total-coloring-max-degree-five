module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Core Definitions for Multigraph and Simple-Graph Total Coloring

Provides:
1. The verbatim `SimpleGraph.IsTotalColoring`, `SimpleGraph.TotalColorable`, and
   `SimpleGraph.totalChromaticNumber` definitions from `FormalConjecturesForMathlib`.
2. Finite multigraphs `Multigraph V E`, degrees, cuts, matchings, total colorings,
   handshaking lemma, underlying simple graph, and induced/restricted sub-multigraph helpers.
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

theorem totalChromaticNumber_le_of_totalColorable {n : ℕ} (h : G.TotalColorable n) :
    G.totalChromaticNumber ≤ n :=
  Nat.sInf_le h

theorem TotalColorable.mono {m n : ℕ} (h : G.TotalColorable m) (hmn : m ≤ n) :
    G.TotalColorable n := by
  obtain ⟨c, h1, h2, h3⟩ := h
  refine ⟨fun x => Fin.castLE hmn (c x), ?_, ?_, ?_⟩
  · intro u v huv hc
    exact h1 u v huv (Fin.castLE_injective hmn hc)
  · intro e f hef hinc hc
    exact h2 e f hef hinc (Fin.castLE_injective hmn hc)
  · intro v e hv hc
    exact h3 v e hv (Fin.castLE_injective hmn hc)

end SimpleGraph

/-- Lift an element of `Sym2 V` whose members satisfy `P` into `Sym2 (Subtype P)`. -/
noncomputable def sym2Subtype {V : Type*} {P : V → Prop} (s : Sym2 V)
    (h : ∀ x ∈ s, P x) : Sym2 (Subtype P) :=
  let a := s.out.1
  let b := s.out.2
  have hs : s(a, b) = s := Quot.out_eq s
  s(⟨a, h a (hs ▸ Sym2.mem_mk_left a b)⟩, ⟨b, h b (hs ▸ Sym2.mem_mk_right a b)⟩)

theorem sym2Subtype_map_val {V : Type*} {P : V → Prop} (s : Sym2 V) (h : ∀ x ∈ s, P x) :
    (sym2Subtype s h).map Subtype.val = s := by
  unfold sym2Subtype
  exact Quot.out_eq s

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

/-- Two vertices `u` and `v` are adjacent if some edge connects them. -/
def Adj (u v : V) : Prop :=
  ∃ e : E, G.ends e = s(u, v)

/-- A proper total coloring of a loopless multigraph `G` with colors in `ι`. -/
def IsTotalColoring {ι : Type*} (fv : V → ι) (fe : E → ι) : Prop :=
  (∀ e : E, ∀ u v : V, G.ends e = s(u, v) → fv u ≠ fv v) ∧
  (∀ e₁ e₂ : E, e₁ ≠ e₂ → (∃ v : V, v ∈ G.ends e₁ ∧ v ∈ G.ends e₂) → fe e₁ ≠ fe e₂) ∧
  (∀ (v : V) (e : E), v ∈ G.ends e → fv v ≠ fe e)

/-- `G` is totally `k`-colorable if it admits a proper total coloring with `k` colors. -/
def TotalColorable (k : ℕ) : Prop :=
  ∃ (fv : V → Fin k) (fe : E → Fin k), G.IsTotalColoring fv fe

theorem TotalColorable.mono {m n : ℕ} (h : G.TotalColorable m) (hmn : m ≤ n) :
    G.TotalColorable n := by
  obtain ⟨fv, fe, h1, h2, h3⟩ := h
  refine ⟨fun v => Fin.castLE hmn (fv v), fun e => Fin.castLE hmn (fe e), ?_, ?_, ?_⟩
  · intro e u v he hc
    exact h1 e u v he (Fin.castLE_injective hmn hc)
  · intro e₁ e₂ hne hinc hc
    exact h2 e₁ e₂ hne hinc (Fin.castLE_injective hmn hc)
  · intro v e hv hc
    exact h3 v e hv (Fin.castLE_injective hmn hc)

theorem IsTotalColoring.comp_equiv {ι ι' : Type*} {fv : V → ι} {fe : E → ι}
    (h : G.IsTotalColoring fv fe) (σ : ι ≃ ι') :
    G.IsTotalColoring (σ ∘ fv) (σ ∘ fe) :=
  ⟨fun e u v he => σ.injective.ne (h.1 e u v he),
   fun e₁ e₂ hne hinc => σ.injective.ne (h.2.1 e₁ e₂ hne hinc),
   fun v e hv => σ.injective.ne (h.2.2 v e hv)⟩

theorem IsLoopless.ne_of_ends {G : Multigraph V E} (hL : G.IsLoopless) {e : E} {u v : V}
    (he : G.ends e = s(u, v)) : u ≠ v := by
  intro huv
  subst huv
  exact hL e (he ▸ Sym2.mk_isDiag_iff.mpr rfl)

/-- For a loopless multigraph, given an edge `e` and an endpoint `v ∈ G.ends e`, extract the
unique other endpoint `w`. -/
noncomputable def otherEnd (G : Multigraph V E) [DecidableEq V] (e : E) (v : V)
    (hv : v ∈ G.ends e) : V :=
  Sym2.Mem.other hv

theorem ends_eq_otherEnd [DecidableEq V] {G : Multigraph V E} {e : E} {v : V}
    (hv : v ∈ G.ends e) : G.ends e = s(v, G.otherEnd e v hv) :=
  (Sym2.other_spec hv).symm

theorem otherEnd_ne [DecidableEq V] {G : Multigraph V E} (hL : G.IsLoopless) {e : E} {v : V}
    (hv : v ∈ G.ends e) : G.otherEnd e v hv ≠ v :=
  (hL.ne_of_ends (ends_eq_otherEnd hv)).symm

theorem otherEnd_mem [DecidableEq V] {G : Multigraph V E} {e : E} {v : V}
    (hv : v ∈ G.ends e) : G.otherEnd e v hv ∈ G.ends e := by
  rw [ends_eq_otherEnd hv]
  exact Sym2.mem_mk_right v _

theorem otherEnd_eq_of_ends [DecidableEq V] {G : Multigraph V E} {e : E} {u v : V}
    (he : G.ends e = s(u, v)) (hu : u ∈ G.ends e) : G.otherEnd e u hu = v := by
  have h1 := ends_eq_otherEnd hu
  rw [he] at h1
  rcases Sym2.eq_iff.mp h1 with ⟨_, h⟩ | ⟨h1', h2'⟩
  · exact h.symm
  · exact h1'.symm.trans h2'.symm

/-- Underlying simple graph of a loopless multigraph. -/
def toSimpleGraph (G : Multigraph V E) (hL : G.IsLoopless) : SimpleGraph V where
  Adj u v := G.Adj u v
  symm := ⟨by
    rintro u v ⟨e, he⟩
    exact ⟨e, by rw [he, Sym2.eq_swap]⟩⟩
  loopless := ⟨by
    rintro v ⟨e, he⟩
    exact hL.ne_of_ends he rfl⟩

/-- Degree of `v` restricted to an edge subset `F : Finset E`. -/
noncomputable def subDegree (F : Finset E) (v : V) : ℕ :=
  by classical exact (F.filter fun e => v ∈ G.ends e).card

theorem subDegree_eq_card_filter [DecidableEq V] (F : Finset E) (v : V) :
    G.subDegree F v = (F.filter fun e => v ∈ G.ends e).card := by
  classical
  unfold subDegree
  congr 1
  ext e
  simp

theorem subDegree_mono {F₁ F₂ : Finset E} (h : F₁ ⊆ F₂) (v : V) :
    G.subDegree F₁ v ≤ G.subDegree F₂ v := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem subDegree_union_of_disjoint [DecidableEq E] {F₁ F₂ : Finset E}
    (hd : Disjoint F₁ F₂) (v : V) :
    G.subDegree (F₁ ∪ F₂) v = G.subDegree F₁ v + G.subDegree F₂ v := by
  classical
  unfold subDegree
  rw [Finset.filter_union]
  exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)

theorem subDegree_sdiff_of_subset [DecidableEq E] {F₁ F₂ : Finset E}
    (h : F₂ ⊆ F₁) (v : V) :
    G.subDegree (F₁ \ F₂) v + G.subDegree F₂ v = G.subDegree F₁ v := by
  rw [← G.subDegree_union_of_disjoint disjoint_sdiff_self_left, Finset.sdiff_union_of_subset h]

/-- Edges of `G` in `F` crossing the cut `[S, Sᶜ]`. -/
noncomputable def cutEdgesIn (F : Finset E) (S : Finset V) : Finset E :=
  by classical exact F.filter fun e => ∃ u v, G.ends e = s(u, v) ∧ u ∈ S ∧ v ∉ S

/-- Edges of `G` in `F` with both endpoints in `S`. -/
noncomputable def inducedEdgesIn (F : Finset E) (S : Finset V) : Finset E :=
  by classical exact F.filter fun e => ∀ v ∈ G.ends e, v ∈ S

/-- Handshaking lemma for any edge subset `F` in a loopless finite multigraph. -/
theorem sum_subDegree [Fintype V] (hL : G.IsLoopless) (F : Finset E) :
    ∑ v : V, G.subDegree F v = 2 * F.card := by
  classical
  conv_lhs => simp only [subDegree, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hterm : ∀ e ∈ F, ∑ v : V, (if v ∈ G.ends e then (1 : ℕ) else 0) = 2 := by
    intro e _
    induction he : G.ends e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := hL.ne_of_ends he
      have hset : (Finset.univ.filter fun x : V => x ∈ s(u, v)) = {u, v} := by
        ext x; simp [Sym2.mem_iff]
      rw [← Finset.sum_filter, hset, Finset.sum_pair huv]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Handshaking lemma inside a vertex subset `S`:
`∑ v ∈ S, deg_F(v) = 2 * |E_F(S)| + |cut_F(S)|`. -/
theorem sum_subDegree_subset [Fintype V] (hL : G.IsLoopless) (F : Finset E) (S : Finset V) :
    ∑ v ∈ S, G.subDegree F v = 2 * (G.inducedEdgesIn F S).card + (G.cutEdgesIn F S).card := by
  classical
  conv_lhs => simp only [subDegree, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hpart : ∀ e ∈ F,
      (∑ v ∈ S, if v ∈ G.ends e then (1 : ℕ) else 0) =
        (if e ∈ G.inducedEdgesIn F S then 2 else 0) + (if e ∈ G.cutEdgesIn F S then 1 else 0) := by
    intro e heF
    induction he : G.ends e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := hL.ne_of_ends he
      have hsum : (∑ x ∈ S, if x ∈ s(u, v) then (1 : ℕ) else 0) =
          (if u ∈ S then 1 else 0) + (if v ∈ S then 1 else 0) := by
        rw [← Finset.sum_filter]
        have hflt : S.filter (fun x => x ∈ s(u, v)) =
            (if u ∈ S then {u} else ∅) ∪ (if v ∈ S then {v} else ∅) := by
          ext x
          by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
          · simp only [Finset.mem_filter, Sym2.mem_iff, hu, hv, ↓reduceIte, Finset.mem_union,
              Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
          · simp only [Finset.mem_filter, Sym2.mem_iff, hu, hv, ↓reduceIte, Finset.union_empty,
              Finset.mem_singleton]
            exact ⟨fun h => by rcases h.2 with rfl | rfl; rfl; exact absurd h.1 hv,
              fun h => ⟨h ▸ hu, Or.inl h⟩⟩
          · simp only [Finset.mem_filter, Sym2.mem_iff, hu, hv, ↓reduceIte, Finset.empty_union,
              Finset.mem_singleton]
            exact ⟨fun h => by rcases h.2 with rfl | rfl; exact absurd h.1 hu; rfl,
              fun h => ⟨h ▸ hv, Or.inr h⟩⟩
          · simp only [Finset.mem_filter, Sym2.mem_iff, hu, hv, ↓reduceIte, Finset.union_empty,
              Finset.notMem_empty, iff_false, not_and]
            rintro hx (rfl | rfl)
            · exact hu hx
            · exact hv hx
        rw [hflt]
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv, huv]
      have hind : e ∈ G.inducedEdgesIn F S ↔ u ∈ S ∧ v ∈ S := by
        simp [inducedEdgesIn, heF, he, Sym2.mem_iff]
      have hcut : e ∈ G.cutEdgesIn F S ↔ (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) := by
        simp only [cutEdgesIn, Finset.mem_filter, heF, true_and, he, Sym2.eq_iff]
        constructor
        · rintro ⟨a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ha, hb⟩
          · exact Or.inl ⟨ha, hb⟩
          · exact Or.inr ⟨ha, hb⟩
        · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
          · exact ⟨u, v, Or.inl ⟨rfl, rfl⟩, ha, hb⟩
          · exact ⟨v, u, Or.inr ⟨rfl, rfl⟩, ha, hb⟩
      rw [hsum]
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv, hind, hcut]
  rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib]
  simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_zero, add_zero]
  have h1 : F.filter (fun e => e ∈ G.inducedEdgesIn F S) = G.inducedEdgesIn F S := by
    ext e; simp [inducedEdgesIn]
  have h2 : F.filter (fun e => e ∈ G.cutEdgesIn F S) = G.cutEdgesIn F S := by
    ext e; simp [cutEdgesIn]
  rw [h1, h2]
  omega

/-- Total colorability pulls back along a graph homomorphism that is injective on edges. -/
theorem totalColorable_pullback {V' E' : Type*} {G' : Multigraph V' E'} {k : ℕ}
    (fV : V → V') (fE : E → E') (hfE : Function.Injective fE)
    (hmap : ∀ e, G'.ends (fE e) = (G.ends e).map fV) (hcol : G'.TotalColorable k) :
    G.TotalColorable k := by
  obtain ⟨fv, fe, h1, h2, h3⟩ := hcol
  refine ⟨fv ∘ fV, fe ∘ fE, ?_, ?_, ?_⟩
  · intro e u v he
    have he' : G'.ends (fE e) = s(fV u, fV v) := by rw [hmap, he]; rfl
    exact h1 (fE e) (fV u) (fV v) he'
  · intro e₁ e₂ hne ⟨v, hv₁, hv₂⟩
    have hv₁' : fV v ∈ G'.ends (fE e₁) := by rw [hmap]; exact Sym2.mem_map.mpr ⟨v, hv₁, rfl⟩
    have hv₂' : fV v ∈ G'.ends (fE e₂) := by rw [hmap]; exact Sym2.mem_map.mpr ⟨v, hv₂, rfl⟩
    exact h2 (fE e₁) (fE e₂) (hfE.ne hne) ⟨fV v, hv₁', hv₂'⟩
  · intro v e hv
    have hv' : fV v ∈ G'.ends (fE e) := by rw [hmap]; exact Sym2.mem_map.mpr ⟨v, hv, rfl⟩
    exact h3 (fV v) (fE e) hv'

/-- Deleting edges preserves total colorability. -/
def deleteEdges (F : Finset E) : Multigraph V {e : E // e ∉ F} where
  ends e := G.ends e.1

/-- Restriction to an edge subset `F : Finset E`. -/
def restrictEdges (F : Finset E) : Multigraph V F where
  ends e := G.ends e.1

end Basic

section Finite

variable {V E : Type*} [Fintype E] (G : Multigraph V E)

/-- The degree of a vertex `v` in a loopless finite multigraph: the number of edges incident to `v`. -/
noncomputable def degree (v : V) : ℕ :=
  by classical exact (Finset.univ.filter fun e : E => v ∈ G.ends e).card

theorem degree_eq_card_filter [DecidableEq V] (v : V) :
    G.degree v = (Finset.univ.filter fun e : E => v ∈ G.ends e).card := by
  classical
  unfold degree
  congr 1
  ext e
  simp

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

/-- Edges of `G` incident to `v`. -/
noncomputable def incEdges (v : V) : Finset E :=
  by classical exact Finset.univ.filter fun e : E => v ∈ G.ends e

theorem card_incEdges (v : V) : (G.incEdges v).card = G.degree v := rfl

theorem subDegree_univ (v : V) : G.subDegree Finset.univ v = G.degree v := rfl

/-- Edges of `G` crossing the cut `[S, Sᶜ]`. -/
noncomputable def cutEdges (S : Finset V) : Finset E :=
  G.cutEdgesIn Finset.univ S

/-- Edges of `G` with both endpoints in `S`. -/
noncomputable def inducedEdges (S : Finset V) : Finset E :=
  G.inducedEdgesIn Finset.univ S

theorem sum_degree [Fintype V] (hL : G.IsLoopless) :
    ∑ v : V, G.degree v = 2 * Fintype.card E := by
  simpa [subDegree_univ] using G.sum_subDegree hL Finset.univ

theorem mem_inducedEdges_iff (S : Finset V) (e : E) :
    e ∈ G.inducedEdges S ↔ ∀ x ∈ G.ends e, x ∈ S := by
  classical
  simp [inducedEdges, inducedEdgesIn]

/-- Induced sub-multigraph on a vertex subset `S : Finset V`. -/
noncomputable def induce (S : Finset V) : Multigraph S (G.inducedEdges S) where
  ends e := sym2Subtype (G.ends e.1) ((G.mem_inducedEdges_iff S e.1).mp e.2)

theorem induce_ends_map (S : Finset V) (e : G.inducedEdges S) :
    ((G.induce S).ends e).map Subtype.val = G.ends e.1 :=
  sym2Subtype_map_val (G.ends e.1) ((G.mem_inducedEdges_iff S e.1).mp e.2)

theorem induce_isLoopless (hL : G.IsLoopless) (S : Finset V) :
    (G.induce S).IsLoopless := by
  intro e hdiag
  have hm := G.induce_ends_map S e
  have hdiag' : (G.ends e.1).IsDiag := by
    rw [← hm]
    exact hdiag.map
  exact hL e.1 hdiag'

theorem induce_degree_le (S : Finset V) (v : S) :
    (G.induce S).degree v ≤ G.degree v.1 := by
  classical
  unfold degree
  refine Finset.card_le_card_of_injOn (fun e : G.inducedEdges S => e.1) ?_ ?_
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rw [← G.induce_ends_map S e]
    exact Sym2.mem_map.mpr ⟨v, he, rfl⟩
  · intro a _ b _ hab
    exact Subtype.ext hab

theorem toSimpleGraph_degree_le [Fintype V] [DecidableEq V] (hL : G.IsLoopless)
    [DecidableRel (G.toSimpleGraph hL).Adj] (v : V) :
    (G.toSimpleGraph hL).degree v ≤ G.degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hne : ((G.toSimpleGraph hL).neighborFinset v).Nonempty
  · obtain ⟨w0, hw0⟩ := hne
    obtain ⟨e0, _⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hw0
    rw [G.degree_eq_card_filter]
    have hchoose : ∀ w : V, w ∈ (G.toSimpleGraph hL).neighborFinset v →
        ∃ e : E, G.ends e = s(v, w) := fun w hw =>
      (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    choose f hf using hchoose
    let g : V → E := fun w => if hw : w ∈ (G.toSimpleGraph hL).neighborFinset v then f w hw else e0
    have hg_eq : ∀ (w : V) (hw : w ∈ (G.toSimpleGraph hL).neighborFinset v), g w = f w hw := by
      intro w hw
      dsimp only [g]
      exact dite_eq_left_of_eq_true (eq_true hw)
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro w hw
      have hw' : w ∈ (G.toSimpleGraph hL).neighborFinset v := hw
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hg_eq w hw']
      rw [hf w hw']
      exact Sym2.mem_mk_left v w
    · intro w₁ hw₁ w₂ hw₂ heq
      have hw₁' : w₁ ∈ (G.toSimpleGraph hL).neighborFinset v := hw₁
      have hw₂' : w₂ ∈ (G.toSimpleGraph hL).neighborFinset v := hw₂
      rw [hg_eq w₁ hw₁', hg_eq w₂ hw₂'] at heq
      have h1 := hf w₁ hw₁'
      have h2 := hf w₂ hw₂'
      rw [heq] at h1
      have hsym := h1.symm.trans h2
      rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨h', _⟩
      · exact h
      · exact absurd h' (hL.ne_of_ends h2)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- If every connected component of `G.toSimpleGraph hL` induces a totally `k`-colorable
sub-multigraph, then `G` is totally `k`-colorable. -/
theorem totalColorable_of_components [Fintype V] (hL : G.IsLoopless) {k : ℕ}
    (hcomp : ∀ S : Finset V, S.Nonempty → (∀ e : E, ∀ u v, G.ends e = s(u, v) → (u ∈ S ↔ v ∈ S)) →
      (G.induce S).TotalColorable k) :
    G.TotalColorable k := by
  classical
  let H := G.toSimpleGraph hL
  let compFin (c : H.ConnectedComponent) : Finset V :=
    Finset.univ.filter fun v => H.connectedComponentMk v = c
  have hcomp_ne : ∀ c : H.ConnectedComponent, (compFin c).Nonempty := by
    intro c
    obtain ⟨v, rfl⟩ := c.exists_rep
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
  have hcomp_closed : ∀ c : H.ConnectedComponent,
      ∀ e : E, ∀ u v, G.ends e = s(u, v) → (u ∈ compFin c ↔ v ∈ compFin c) := by
    intro c e u v he
    have hadj : H.Adj u v := ⟨e, he⟩
    have heq : H.connectedComponentMk u = H.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    simp [compFin, heq]
  choose fvC feC hcolC using fun c => hcomp (compFin c) (hcomp_ne c) (hcomp_closed c)
  have hfvC_congr : ∀ {c₁ c₂ : H.ConnectedComponent} (_ : c₁ = c₂) (v : V)
      (hv₁ : v ∈ compFin c₁) (hv₂ : v ∈ compFin c₂), fvC c₁ ⟨v, hv₁⟩ = fvC c₂ ⟨v, hv₂⟩ := by
    rintro c _ rfl v _ _; rfl
  have hfeC_congr : ∀ {c₁ c₂ : H.ConnectedComponent} (_ : c₁ = c₂) (e : E)
      (he₁ : e ∈ G.inducedEdges (compFin c₁)) (he₂ : e ∈ G.inducedEdges (compFin c₂)),
      feC c₁ ⟨e, he₁⟩ = feC c₂ ⟨e, he₂⟩ := by
    rintro c _ rfl e _ _; rfl
  have hmem : ∀ v : V, v ∈ compFin (H.connectedComponentMk v) := fun v =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩
  have hedge_mem : ∀ e : E, ∀ v ∈ G.ends e, e ∈ G.inducedEdges (compFin (H.connectedComponentMk v)) := by
    intro e v hv
    rw [G.mem_inducedEdges_iff]
    intro w hw
    induction he : G.ends e using Sym2.ind with
    | _ a b =>
      rw [he, Sym2.mem_iff] at hv hw
      rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
      · exact hmem _
      · exact (hcomp_closed _ e _ _ he).mp (hmem _)
      · exact (hcomp_closed _ e _ _ he).mpr (hmem _)
      · exact hmem _
  let fv : V → Fin k := fun v => fvC (H.connectedComponentMk v) ⟨v, hmem v⟩
  let edgeComp (e : E) : H.ConnectedComponent := H.connectedComponentMk (G.ends e).out.1
  have hedge_in : ∀ e : E, e ∈ G.inducedEdges (compFin (edgeComp e)) := by
    intro e
    have h1 : (G.ends e).out.1 ∈ G.ends e := by
      set a := (G.ends e).out.1
      set b := (G.ends e).out.2
      have hq : s(a, b) = G.ends e := Quot.out_eq (G.ends e)
      rw [← hq]
      exact Sym2.mem_mk_left a b
    exact hedge_mem e _ h1
  have hedgeComp_eq : ∀ e : E, ∀ v ∈ G.ends e, edgeComp e = H.connectedComponentMk v := by
    intro e v hv
    have hv' : v ∈ compFin (edgeComp e) := (G.mem_inducedEdges_iff _ _).mp (hedge_in e) v hv
    exact (Finset.mem_filter.mp hv').2.symm
  let fe : E → Fin k := fun e => feC (edgeComp e) ⟨e, hedge_in e⟩
  have hlift_mem : ∀ (c : H.ConnectedComponent) (e : G.inducedEdges (compFin c))
      (v : V) (hv' : v ∈ compFin c), v ∈ G.ends e.1 → ⟨v, hv'⟩ ∈ (G.induce (compFin c)).ends e := by
    intro c e v hv' hv
    have hm := G.induce_ends_map (compFin c) e
    rw [← hm, Sym2.mem_map] at hv
    obtain ⟨x, hx, hxv⟩ := hv
    have hx_eq : x = ⟨v, hv'⟩ := Subtype.ext hxv
    exact hx_eq ▸ hx
  refine ⟨fv, fe, ?_, ?_, ?_⟩
  · intro e u v he
    have hc : H.connectedComponentMk u = H.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable ⟨e, he⟩)
    have hce : edgeComp e = H.connectedComponentMk u :=
      hedgeComp_eq e u (he ▸ Sym2.mem_mk_left u v)
    have hcev : edgeComp e = H.connectedComponentMk v := hce.trans hc
    have hm : ((G.induce (compFin (edgeComp e))).ends ⟨e, hedge_in e⟩).map Subtype.val = s(u, v) := by
      rw [G.induce_ends_map, he]
    set e' : G.inducedEdges (compFin (edgeComp e)) := ⟨e, hedge_in e⟩
    have hu' : u ∈ compFin (edgeComp e) := hce ▸ hmem u
    have hv' : v ∈ compFin (edgeComp e) := hcev ▸ hmem v
    have he' : (G.induce (compFin (edgeComp e))).ends e' = s(⟨u, hu'⟩, ⟨v, hv'⟩) := by
      apply Sym2.map.injective Subtype.val_injective
      simpa using hm
    have hne := (hcolC (edgeComp e)).1 e' ⟨u, hu'⟩ ⟨v, hv'⟩ he'
    rw [show fv u = fvC (edgeComp e) ⟨u, hu'⟩ from hfvC_congr hce.symm u (hmem u) hu',
        show fv v = fvC (edgeComp e) ⟨v, hv'⟩ from hfvC_congr hcev.symm v (hmem v) hv']
    exact hne
  · intro e₁ e₂ hne ⟨v, hv₁, hv₂⟩
    have hc₁ : edgeComp e₁ = H.connectedComponentMk v := hedgeComp_eq e₁ v hv₁
    have hc₂ : edgeComp e₂ = H.connectedComponentMk v := hedgeComp_eq e₂ v hv₂
    have hc : edgeComp e₁ = edgeComp e₂ := hc₁.trans hc₂.symm
    let e₁' : G.inducedEdges (compFin (edgeComp e₁)) := ⟨e₁, hedge_in e₁⟩
    let e₂' : G.inducedEdges (compFin (edgeComp e₁)) := ⟨e₂, hc ▸ hedge_in e₂⟩
    have hne' : e₁' ≠ e₂' := fun h => hne (congrArg Subtype.val h)
    have hv' : v ∈ compFin (edgeComp e₁) := hc₁ ▸ hmem v
    have hne_col := (hcolC (edgeComp e₁)).2.1 e₁' e₂' hne'
      ⟨⟨v, hv'⟩, hlift_mem _ e₁' v hv' hv₁, hlift_mem _ e₂' v hv' hv₂⟩
    rw [show fe e₂ = feC (edgeComp e₁) e₂' from hfeC_congr hc.symm e₂ (hedge_in e₂) (hc ▸ hedge_in e₂)]
    exact hne_col
  · intro v e hv
    have hc : edgeComp e = H.connectedComponentMk v := hedgeComp_eq e v hv
    let e' : G.inducedEdges (compFin (edgeComp e)) := ⟨e, hedge_in e⟩
    have hv' : v ∈ compFin (edgeComp e) := hc ▸ hmem v
    have hne_col := (hcolC (edgeComp e)).2.2 ⟨v, hv'⟩ e' (hlift_mem _ e' v hv' hv)
    rw [show fv v = fvC (edgeComp e) ⟨v, hv'⟩ from hfvC_congr hc.symm v (hmem v) hv']
    exact hne_col

end Finite

end Multigraph

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- View a simple graph `G` as a loopless multigraph with edge type `G.edgeSet`. -/
def toMultigraph : Multigraph V G.edgeSet where
  ends e := e.1

theorem toMultigraph_isLoopless : G.toMultigraph.IsLoopless := by
  intro e
  exact G.not_isDiag_of_mem_edgeSet e.2

theorem toMultigraph_degree_eq [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (v : V) :
    G.toMultigraph.degree v = G.degree v := by
  rw [G.toMultigraph.degree_eq_card_filter v, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (e : G.edgeSet) he =>
    G.toMultigraph.otherEnd e v (Finset.mem_filter.mp he).2) ?_ ?_ ?_
  · intro e he
    have hv : v ∈ G.toMultigraph.ends e := (Finset.mem_filter.mp he).2
    have hend := Multigraph.ends_eq_otherEnd hv
    rw [SimpleGraph.mem_neighborFinset]
    have hmem : s(v, G.toMultigraph.otherEnd e v hv) ∈ G.edgeSet := hend ▸ e.2
    exact G.mem_edgeSet.mp hmem
  · intro e₁ he₁ e₂ he₂ heq
    have hv₁ := (Finset.mem_filter.mp he₁).2
    have hv₂ := (Finset.mem_filter.mp he₂).2
    apply Subtype.ext
    change G.toMultigraph.ends e₁ = G.toMultigraph.ends e₂
    rw [Multigraph.ends_eq_otherEnd hv₁, Multigraph.ends_eq_otherEnd hv₂, heq]
  · intro w hw
    have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    refine ⟨⟨s(v, w), G.mem_edgeSet.mpr hadj⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left v w⟩
    · exact Multigraph.otherEnd_eq_of_ends rfl (Sym2.mem_mk_left v w)

theorem toMultigraph_maxDegreeLE [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {d : ℕ}
    (hΔ : G.maxDegree ≤ d) : G.toMultigraph.MaxDegreeLE d := by
  intro v
  rw [G.toMultigraph_degree_eq v]
  exact (G.degree_le_maxDegree v).trans hΔ

theorem totalColorable_of_toMultigraph {k : ℕ} (h : G.toMultigraph.TotalColorable k) :
    G.TotalColorable k := by
  obtain ⟨fv, fe, h1, h2, h3⟩ := h
  refine ⟨Sum.elim fv fe, ?_, ?_, ?_⟩
  · intro u v huv
    exact h1 ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ u v rfl
  · intro e f hef hinc
    exact h2 e f hef hinc
  · intro v e hv
    exact h3 v e hv

end SimpleGraph
