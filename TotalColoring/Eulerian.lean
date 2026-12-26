module

public import TotalColoring.Defs
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Eulerian Closed Trails and Petersen's Balanced Edge Partition

We prove Hierholzer's Eulerian trail theorem for finite multigraphs (allowing loops) and
Petersen's balanced edge-partition lemma:

- `Multigraph.exists_eulerian_closed_trail`: Every finite nonempty multigraph (possibly with
  loops) in which every vertex has even loop-degree and all edges lie in a single connected
  component admits a closed Eulerian trail traversing every edge exactly once.
- `Multigraph.exists_balanced_edge_partition`: If moreover the total number of edges is even,
  then `E` can be partitioned into two disjoint subsets `F₁ ⊔ F₂ = univ` such that every vertex
  has equal loop-degree in `F₁` and `F₂` (`subLoopDegree F₁ v = subLoopDegree F₂ v`).

This single black-box partition theorem powers both Lemma 2 (Theorem 1, `Δ ≤ 4`) and
Procedures 1 & 2 / Lemma 5 (Theorem 2, `5`-regular multigraphs with a perfect matching).
-/

@[expose] public section

namespace Multigraph

section LoopDegree

variable {V E : Type*} [DecidableEq V] (G : Multigraph V E)

/-- Incidence multiplicity of vertex `v` on edge `e`: `2` for a loop at `v`, `1` if `v` is one
of two distinct endpoints of `e`, and `0` otherwise. -/
def incCount (v : V) (e : E) : ℕ :=
  if G.ends e = s(v, v) then 2 else if v ∈ G.ends e then 1 else 0

lemma incCount_eq_ends (v u w : V) (e : E) (he : G.ends e = s(u, w)) :
    G.incCount v e = (if u = v then 1 else 0) + (if w = v then 1 else 0) := by
  unfold incCount
  rw [he]
  by_cases hu : u = v <;> by_cases hw : w = v
  · subst hu; subst hw; simp
  · subst hu
    have hne : s(u, w) ≠ s(u, u) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact hw h2
    simp [hne, hw]
  · subst hw
    have hne : s(u, w) ≠ s(w, w) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hu h1
    simp [hne, hu]
  · have hnot : v ∉ s(u, w) := by
      rw [Sym2.mem_iff]; push Not; exact ⟨Ne.symm hu, Ne.symm hw⟩
    have hne : s(u, w) ≠ s(v, v) := fun h => hnot (h ▸ Sym2.mem_mk_left v v)
    simp [hne, hnot, hu, hw]

lemma incCount_eq_of_isLoopless (hloop : G.IsLoopless) (v : V) (e : E) :
    G.incCount v e = if v ∈ G.ends e then 1 else 0 := by
  unfold incCount
  have hne : G.ends e ≠ s(v, v) := fun h => hloop e (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
  simp [hne]

/-- Loop-aware degree of `v` restricted to an edge subset `F : Finset E`. -/
def subLoopDegree (F : Finset E) (v : V) : ℕ :=
  ∑ e ∈ F, G.incCount v e

/-- Total loop-aware degree of `v` in `G`. -/
def loopDegree [Fintype E] (v : V) : ℕ :=
  G.subLoopDegree Finset.univ v

lemma subLoopDegree_eq_subDegree_of_isLoopless [DecidableEq E] (hloop : G.IsLoopless)
    (F : Finset E) (v : V) :
    G.subLoopDegree F v = G.subDegree F v := by
  unfold subLoopDegree subDegree
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [G.incCount_eq_of_isLoopless hloop v e]
  split_ifs <;> rfl

lemma loopDegree_eq_degree_of_isLoopless [Fintype E] [DecidableEq E] (hloop : G.IsLoopless)
    (v : V) : G.loopDegree v = G.degree v := by
  rw [loopDegree, G.subLoopDegree_eq_subDegree_of_isLoopless hloop Finset.univ v]
  exact (G.subDegree_univ v)

lemma subLoopDegree_union [DecidableEq E] {F₁ F₂ : Finset E} (hdisj : Disjoint F₁ F₂) (v : V) :
    G.subLoopDegree (F₁ ∪ F₂) v = G.subLoopDegree F₁ v + G.subLoopDegree F₂ v :=
  Finset.sum_union hdisj

lemma subLoopDegree_sdiff [DecidableEq E] {F₁ F₂ : Finset E} (hsub : F₂ ⊆ F₁) (v : V) :
    G.subLoopDegree (F₁ \ F₂) v + G.subLoopDegree F₂ v = G.subLoopDegree F₁ v := by
  rw [← G.subLoopDegree_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hsub]

lemma exists_edge_of_subLoopDegree_pos {F : Finset E} {v : V} (hpos : 0 < G.subLoopDegree F v) :
    ∃ e ∈ F, v ∈ G.ends e := by
  by_contra h
  push Not at h
  have hzero : G.subLoopDegree F v = 0 := by
    unfold subLoopDegree
    refine Finset.sum_eq_zero fun e he => ?_
    unfold incCount
    have hnot := h e he
    have hne : G.ends e ≠ s(v, v) := fun heq => hnot (heq ▸ Sym2.mem_mk_left v v)
    simp [hne, hnot]
  omega

omit [DecidableEq V] in
lemma ends_eq_otherEnd_any {e : E} {v : V} (hv : v ∈ G.ends e) :
    ∃ w : V, G.ends e = s(v, w) := by
  induction he : G.ends e using Sym2.ind with
  | _ a b =>
    rw [he, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact ⟨b, rfl⟩
    · exact ⟨a, Sym2.eq_swap⟩

/-- Underlying simple graph of a multigraph (ignoring self-loops). -/
def underlyingSimpleGraph {V E : Type*} (G : Multigraph V E) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e : E, G.ends e = s(u, v)
  symm := ⟨fun _ _ ⟨hne, e, he⟩ => ⟨hne.symm, e, he.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

end LoopDegree

section Trails

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (G : Multigraph V E)

/-- A valid open trail of directed steps `(u, e, w)` using edges in `F : Finset E`. -/
structure IsOpenTrail (F : Finset E) (L : List (V × E × V)) : Prop where
  nonempty : L ≠ []
  edges_mem : ∀ s ∈ L, s.2.1 ∈ F
  edges_nodup : (L.map (fun s => s.2.1)).Nodup
  ends_ok : ∀ s ∈ L, G.ends s.2.1 = s(s.1, s.2.2)
  chain : ∀ (i : ℕ) (hi : i + 1 < L.length), L[i].2.2 = L[i + 1].1

/-- A valid closed trail of directed steps using edges in `F : Finset E`. -/
structure IsClosedTrail (F : Finset E) (L : List (V × E × V)) : Prop extends G.IsOpenTrail F L where
  closed : (L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil nonempty) Nat.one_pos)).2.2 =
    (L[0]'(List.length_pos_of_ne_nil nonempty)).1

/-- Edge set traversed by a trail `L`. -/
def trailEdges (L : List (V × E × V)) : Finset E :=
  (L.map (fun s => s.2.1)).toFinset

omit [DecidableEq V] in
lemma mem_trailEdges {L : List (V × E × V)} {e : E} :
    e ∈ trailEdges L ↔ ∃ s ∈ L, s.2.1 = e := by
  simp [trailEdges]

omit [DecidableEq V] in
lemma trailEdges_subset {F : Finset E} {L : List (V × E × V)} (hL : G.IsOpenTrail F L) :
    trailEdges L ⊆ F := by
  intro e he
  obtain ⟨s, hs, rfl⟩ := mem_trailEdges.mp he
  exact hL.edges_mem s hs

omit [DecidableEq V] in
lemma card_trailEdges {F : Finset E} {L : List (V × E × V)} (hL : G.IsOpenTrail F L) :
    (trailEdges L).card = L.length := by
  unfold trailEdges
  rw [List.toFinset_card_of_nodup hL.edges_nodup, List.length_map]

omit [DecidableEq V] in
lemma length_le_card_of_openTrail {F : Finset E} {L : List (V × E × V)} (hL : G.IsOpenTrail F L) :
    L.length ≤ F.card := by
  rw [← G.card_trailEdges hL]
  exact Finset.card_le_card (G.trailEdges_subset hL)

lemma subLoopDegree_trailEdges {F : Finset E} {L : List (V × E × V)} (hL : G.IsOpenTrail F L)
    (v : V) :
    G.subLoopDegree (trailEdges L) v =
      (L.map (fun s => (if s.1 = v then 1 else 0) + (if s.2.2 = v then 1 else 0))).sum := by
  unfold subLoopDegree trailEdges
  rw [List.sum_toFinset _ hL.edges_nodup, List.map_map]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  exact G.incCount_eq_ends v s.1 s.2.2 s.2.1 (hL.ends_ok s hs)

private lemma list_sum_add {α : Type*} (L : List α) (f g : α → ℕ) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a tl ih => simp [ih]; omega

private lemma list_sum_map_fin {α : Type*} (L : List α) (f : α → ℕ) :
    (L.map f).sum = ∑ i : Fin L.length, f L[i] := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Fin.sum_univ_succ]
    rfl

private lemma openTrail_degree_parity {F : Finset E} {L : List (V × E × V)}
    (hL : G.IsOpenTrail F L) (v : V) :
    let hpos : 0 < L.length := List.length_pos_of_ne_nil hL.nonempty
    let u₀ := L[0].1
    let w := L[L.length - 1].2.2
    G.subLoopDegree (trailEdges L) v =
      2 * (∑ i : Fin (L.length - 1), if (L[i.val + 1]'(by omega)).1 = v then 1 else 0) +
      (if u₀ = v then 1 else 0) + (if w = v then 1 else 0) := by
  intro hpos u₀ w
  rw [G.subLoopDegree_trailEdges hL v, list_sum_add, list_sum_map_fin, list_sum_map_fin]
  have hlen : L.length = (L.length - 1) + 1 := by omega
  have h1 : (∑ i : Fin L.length, if L[i].1 = v then 1 else 0) =
      (if u₀ = v then 1 else 0) +
      ∑ i : Fin (L.length - 1), if (L[i.val + 1]'(by omega)).1 = v then 1 else 0 := by
    let e : Fin ((L.length - 1) + 1) ≃ Fin L.length := finCongr hlen.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
    rfl
  have h2 : (∑ i : Fin L.length, if L[i].2.2 = v then 1 else 0) =
      (∑ i : Fin (L.length - 1), if (L[i.val]'(by omega)).2.2 = v then 1 else 0) +
      (if w = v then 1 else 0) := by
    let e : Fin ((L.length - 1) + 1) ≃ Fin L.length := finCongr hlen.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
    rfl
  have hchain_sum :
      (∑ i : Fin (L.length - 1), if (L[i.val]'(by omega)).2.2 = v then 1 else 0) =
      (∑ i : Fin (L.length - 1), if (L[i.val + 1]'(by omega)).1 = v then 1 else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hL.chain i.val (by omega)]
  rw [h1, h2, hchain_sum]
  omega

lemma closedTrail_even_degree {F : Finset E} {L : List (V × E × V)} (hL : G.IsClosedTrail F L)
    (v : V) : Even (G.subLoopDegree (trailEdges L) v) := by
  have h := G.openTrail_degree_parity hL.toIsOpenTrail v
  dsimp only at h
  rw [hL.closed] at h
  rw [h]
  refine ⟨(∑ i : Fin (L.length - 1), if (L[i.val + 1]'(by omega)).1 = v then 1 else 0) +
    (if (L[0]'(List.length_pos_of_ne_nil hL.nonempty)).1 = v then 1 else 0), ?_⟩
  omega

/-- Every edge in an even-degree edge subset `F` extends to a nonempty closed trail in `F`
starting at either of its endpoints. -/
private lemma exists_closedTrail_from_edge {F : Finset E}
    (heven : ∀ v : V, Even (G.subLoopDegree F v))
    {e₀ : E} (he₀ : e₀ ∈ F) {u₀ v₀ : V} (hends : G.ends e₀ = s(u₀, v₀)) :
    ∃ (L : List (V × E × V)) (hL : G.IsClosedTrail F L),
      (L[0]'(List.length_pos_of_ne_nil hL.nonempty)).1 = u₀ ∧ e₀ ∈ trailEdges L := by
  classical
  let GoodLen (l : ℕ) : Prop :=
    ∃ (L : List (V × E × V)) (hL : G.IsOpenTrail F L),
      L.length = l ∧ (L[0]'(List.length_pos_of_ne_nil hL.nonempty)).1 = u₀ ∧ e₀ ∈ trailEdges L
  let S : Finset ℕ := (Finset.range (F.card + 1)).filter GoodLen
  have hS_ne : S.Nonempty := by
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩⟩
    · have : 1 ≤ F.card := Finset.card_pos.mpr ⟨e₀, he₀⟩
      omega
    · refine ⟨[(u₀, e₀, v₀)], ⟨by simp, by simp [he₀], by simp, by simp [hends], fun i hi => by
        simp at hi⟩, rfl, rfl, mem_trailEdges.mpr ⟨(u₀, e₀, v₀), by simp, rfl⟩⟩
  let m := S.max' hS_ne
  obtain ⟨L, hL, hLlen, hu₀, he₀_mem⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hL.nonempty
  set w := L[L.length - 1].2.2
  have hclosed : w = u₀ := by
    by_contra hne
    have hpar := G.openTrail_degree_parity hL w
    dsimp only at hpar
    have hodd_T : Odd (G.subLoopDegree (trailEdges L) w) := by
      rw [hpar]
      have h0 : (if L[0].1 = w then 1 else 0) = 0 := by rw [hu₀]; simp [Ne.symm hne]
      have h1 : (if w = w then 1 else 0) = 1 := by simp
      rw [h0, h1]
      exact ⟨∑ i : Fin (L.length - 1), if (L[i.val + 1]'(by omega)).1 = w then 1 else 0, by omega⟩
    have hsum := G.subLoopDegree_sdiff (G.trailEdges_subset hL) w
    have hpos_rem : 0 < G.subLoopDegree (F \ trailEdges L) w := by
      obtain ⟨a, ha⟩ := heven w
      obtain ⟨b, hb⟩ := hodd_T
      omega
    obtain ⟨e_new, he_new_mem, hw_in⟩ := G.exists_edge_of_subLoopDegree_pos hpos_rem
    have he_new_F : e_new ∈ F := (Finset.mem_sdiff.mp he_new_mem).1
    have he_new_not : e_new ∉ trailEdges L := (Finset.mem_sdiff.mp he_new_mem).2
    obtain ⟨z, hz_ends⟩ := G.ends_eq_otherEnd_any hw_in
    let L' := L ++ [(w, e_new, z)]
    have hL' : G.IsOpenTrail F L' := by
      refine ⟨by simp [L'], ?_, ?_, ?_, ?_⟩
      · intro s hs
        rcases List.mem_append.mp hs with hs | hs
        · exact hL.edges_mem s hs
        · rw [List.mem_singleton.mp hs]; exact he_new_F
      · rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hL.edges_nodup, List.nodup_singleton _, fun a ha b hb => ?_⟩
        rw [List.mem_singleton.mp hb]
        intro heq; subst heq
        exact he_new_not (List.mem_toFinset.mpr ha)
      · intro s hs
        rcases List.mem_append.mp hs with hs | hs
        · exact hL.ends_ok s hs
        · rw [List.mem_singleton.mp hs]; exact hz_ends
      · intro i hi
        simp only [L', List.length_append, List.length_singleton] at hi
        by_cases hlt : i + 1 < L.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
          exact hL.chain i hlt
        · have hi_eq : i = L.length - 1 := by omega
          rw [List.getElem_append_left (by omega)]
          have hright : L'[i + 1]'(by simp [L']; omega) = (w, e_new, z) := by
            have : i + 1 = L.length := by omega
            simp [L', this]
          rw [hright]
          simp [w, hi_eq]
    have hlen' : L'.length = m + 1 := by simp only [L', List.length_append, List.length_singleton, hLlen]; rfl
    have hle_card : m + 1 ≤ F.card := hlen' ▸ G.length_le_card_of_openTrail hL'
    have hmem_S : m + 1 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), L', hL', hlen', ?_, ?_⟩
      · simp [L', List.getElem_append_left hpos, hu₀]
      · obtain ⟨s, hs, rfl⟩ := mem_trailEdges.mp he₀_mem
        exact mem_trailEdges.mpr ⟨s, List.mem_append_left _ hs, rfl⟩
    have hmax := Finset.le_max' S (m + 1) hmem_S
    omega
  exact ⟨L, ⟨hL, hclosed.trans hu₀.symm⟩, hu₀, he₀_mem⟩

omit [DecidableEq V] in
/-- Rotate a closed trail so that index `k` becomes index `0`. -/
private lemma rotate_closedTrail {F : Finset E} {L : List (V × E × V)} (hL : G.IsClosedTrail F L)
    (k : ℕ) (hk : k < L.length) :
    let L' := L.drop k ++ L.take k
    G.IsClosedTrail F L' ∧ L'.length = L.length ∧ trailEdges L' = trailEdges L ∧
      L'[0]'(by simp [L']; omega) = L[k] := by
  intro L'
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hL.nonempty
  have hlen : L'.length = L.length := by simp [L']; omega
  have hget : ∀ (i : ℕ) (hi : i < L.length),
      L'[i]'(hlen ▸ hi) = L[(k + i) % L.length]'(Nat.mod_lt _ hpos) := by
    intro i hi
    by_cases hlt : i < L.length - k
    · have h1 : i < (L.drop k).length := by simp; omega
      rw [List.getElem_append_left h1, List.getElem_drop]
      congr 1
      exact (Nat.mod_eq_of_lt (by omega)).symm
    · have h1 : ¬ i < (L.drop k).length := by simp; omega
      rw [List.getElem_append_right (by omega), List.getElem_take]
      congr 1
      have hidx : k + i = (i - (L.drop k).length) + L.length := by simp; omega
      rw [hidx, Nat.add_mod_right, Nat.mod_eq_of_lt (by simp; omega)]
  have hstep_mod : ∀ (j : ℕ) (hj : j < L.length),
      L[j].2.2 = (L[(j + 1) % L.length]'(Nat.mod_lt _ hpos)).1 := by
    intro j hj
    by_cases hlt : j + 1 < L.length
    · have hmod : (j + 1) % L.length = j + 1 := Nat.mod_eq_of_lt hlt
      simp only [hmod]
      exact hL.chain j hlt
    · have hj_eq : j = L.length - 1 := by omega
      have hmod : (j + 1) % L.length = 0 := by
        have hadd : j + 1 = L.length := by omega
        rw [hadd, Nat.mod_self]
      have h1 : (L[(j + 1) % L.length]'(Nat.mod_lt _ hpos)).1 = (L[0]'hpos).1 := by
        simp only [hmod]
      rw [h1]
      simp only [hj_eq]
      exact hL.closed
  have hperm : L'.Perm L := by
    simpa [L'] using List.perm_append_comm.trans (by rw [List.take_append_drop])
  have hL'_closed : G.IsClosedTrail F L' := by
    have hL'_ne : L' ≠ [] := by
      intro h
      have h0 : L'.length = 0 := by rw [h]; rfl
      omega
    refine ⟨⟨hL'_ne,
      fun s hs => hL.edges_mem s (hperm.subset hs),
      (hperm.map _).nodup_iff.mpr hL.edges_nodup,
      fun s hs => hL.ends_ok s (hperm.subset hs),
      fun i hi => ?_⟩, ?_⟩
    · rw [hget i (by omega), hget (i + 1) (by omega)]
      have hm := hstep_mod ((k + i) % L.length) (Nat.mod_lt _ hpos)
      have hmod : ((k + i) % L.length + 1) % L.length = (k + (i + 1)) % L.length := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      simpa [hmod] using hm
    · rw [hget (L'.length - 1) (by omega), hget 0 hpos]
      have hm := hstep_mod ((k + (L'.length - 1)) % L.length) (Nat.mod_lt _ hpos)
      have hmod : ((k + (L'.length - 1)) % L.length + 1) % L.length = (k + 0) % L.length := by
        rw [Nat.mod_add_mod]
        have : k + (L'.length - 1) + 1 = k + L.length := by omega
        rw [this, Nat.add_mod_right, add_zero]
      simpa [hmod] using hm
  have htr : trailEdges L' = trailEdges L := by
    ext e
    simp only [mem_trailEdges]
    exact ⟨fun ⟨s, hs, he⟩ => ⟨s, hperm.subset hs, he⟩,
           fun ⟨s, hs, he⟩ => ⟨s, hperm.symm.subset hs, he⟩⟩
  have h0 : L'[0]'(by omega) = L[k] := by
    rw [hget 0 hpos]
    congr 1
    simp [Nat.mod_eq_of_lt hk]
  exact ⟨hL'_closed, hlen, htr, h0⟩

omit [DecidableEq V] in
/-- Concatenate two edge-disjoint closed trails starting at the same vertex. -/
private lemma append_closedTrail {F : Finset E} {L₁ L₂ : List (V × E × V)}
    (h₁ : G.IsClosedTrail F L₁) (h₂ : G.IsClosedTrail F L₂)
    (hdisj : Disjoint (trailEdges L₁) (trailEdges L₂))
    (hsame : (L₁[0]'(List.length_pos_of_ne_nil h₁.nonempty)).1 =
      (L₂[0]'(List.length_pos_of_ne_nil h₂.nonempty)).1) :
    G.IsClosedTrail F (L₁ ++ L₂) := by
  have hpos₁ : 0 < L₁.length := List.length_pos_of_ne_nil h₁.nonempty
  have hpos₂ : 0 < L₂.length := List.length_pos_of_ne_nil h₂.nonempty
  refine ⟨⟨by simp [h₁.nonempty], ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact h₁.edges_mem s hs
    · exact h₂.edges_mem s hs
  · rw [List.map_append, List.nodup_append]
    refine ⟨h₁.edges_nodup, h₂.edges_nodup, fun a ha b hb heq => ?_⟩
    subst heq
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
  · intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact h₁.ends_ok s hs
    · exact h₂.ends_ok s hs
  · intro i hi
    simp only [List.length_append] at hi
    by_cases h1 : i + 1 < L₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
      exact h₁.chain i h1
    · by_cases h2 : i < L₁.length
      · have hi_eq : i = L₁.length - 1 := by omega
        rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
        have hidx : i + 1 - L₁.length = 0 := by omega
        have hr : (L₂[i + 1 - L₁.length]'(by omega)).1 = (L₂[0]'hpos₂).1 := by simp only [hidx]
        rw [hr]
        simp only [hi_eq]
        exact h₁.closed.trans hsame
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hstep : i + 1 - L₁.length = (i - L₁.length) + 1 := by omega
        simp only [hstep]
        exact h₂.chain (i - L₁.length) (by omega)
  · rw [List.getElem_append_right (by simp; omega), List.getElem_append_left hpos₁]
    have hidx : (L₁ ++ L₂).length - 1 - L₁.length = L₂.length - 1 := by simp; omega
    simp only [hidx]
    exact h₂.closed.trans hsame.symm

/-- **Hierholzer's Theorem (Multigraphs with Optional Loops):**
If `E` is nonempty, every vertex has even loop-degree, and all edges lie in a single connected
component, then `G` admits a closed Eulerian trail traversing every edge of `E` exactly once. -/
theorem exists_eulerian_closed_trail [Fintype E] [Nonempty E]
    (heven : ∀ v : V, Even (G.loopDegree v))
    (hconn : ∀ e₁ e₂ : E, ∀ u ∈ G.ends e₁, ∀ v ∈ G.ends e₂,
      G.underlyingSimpleGraph.Reachable u v) :
    ∃ L : List (V × E × V), G.IsClosedTrail Finset.univ L ∧ L.length = Fintype.card E := by
  classical
  let GoodLen (l : ℕ) : Prop :=
    ∃ L : List (V × E × V), G.IsClosedTrail Finset.univ L ∧ L.length = l
  let S : Finset ℕ := (Finset.range (Fintype.card E + 1)).filter GoodLen
  have hS_ne : S.Nonempty := by
    obtain ⟨e₀⟩ := ‹Nonempty E›
    induction hends : G.ends e₀ using Sym2.ind with
    | _ u₀ v₀ =>
      obtain ⟨L, hL, _, _⟩ := G.exists_closedTrail_from_edge heven (Finset.mem_univ e₀) hends
      have hle := G.length_le_card_of_openTrail hL.toIsOpenTrail
      rw [Finset.card_univ] at hle
      exact ⟨L.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), L, hL, rfl⟩⟩
  let m := S.max' hS_ne
  obtain ⟨L, hL, hLlen⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  suffices hfull : m = Fintype.card E from ⟨L, hL, hLlen.trans hfull⟩
  by_contra hne
  have hle : m ≤ Fintype.card E := by
    have := G.length_le_card_of_openTrail hL.toIsOpenTrail
    rw [Finset.card_univ] at this
    omega
  have hlt : (trailEdges L).card < (Finset.univ : Finset E).card := by
    rw [G.card_trailEdges hL.toIsOpenTrail, Finset.card_univ, hLlen]
    omega
  obtain ⟨e_miss, _, he_miss_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  -- Find an unused edge incident to some vertex visited by `L`.
  let A : Set V := {u | ∃ k : Fin L.length, L[k].1 = u}
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hL.nonempty
  have hstep0 : L[0] ∈ L := List.getElem_mem hpos
  have hu₀_mem : L[0].1 ∈ G.ends L[0].2.1 := by
    rw [hL.ends_ok L[0] hstep0]; exact Sym2.mem_mk_left _ _
  have hu₀_A : L[0].1 ∈ A := ⟨⟨0, hpos⟩, rfl⟩
  have hex_inc : ∃ (k : Fin L.length) (e₁ : E), e₁ ∉ trailEdges L ∧ L[k].1 ∈ G.ends e₁ := by
    induction hm_eq : G.ends e_miss using Sym2.ind with
    | _ vm₁ vm₂ =>
      have hvm₁ : vm₁ ∈ G.ends e_miss := hm_eq ▸ Sym2.mem_mk_left vm₁ vm₂
      by_cases hvmA : vm₁ ∈ A
      · obtain ⟨k, hk⟩ := hvmA
        exact ⟨k, e_miss, he_miss_not, hk.symm ▸ hvm₁⟩
      · obtain ⟨p⟩ := hconn L[0].2.1 e_miss L[0].1 hu₀_mem vm₁ hvm₁
        have hex_cross : ∀ {x y : V} (q : G.underlyingSimpleGraph.Walk x y), x ∈ A → y ∉ A →
            ∃ a b : V, a ∈ A ∧ b ∉ A ∧ G.underlyingSimpleGraph.Adj a b := by
          intro x y q
          induction q with
          | nil => intro hx hy; exact absurd hx hy
          | @cons a b c hab q' ih =>
            intro ha hc
            by_cases hb : b ∈ A
            · exact ih hb hc
            · exact ⟨a, b, ha, hb, hab⟩
        obtain ⟨a, b, haA, hbA, hab⟩ := hex_cross p hu₀_A hvmA
        obtain ⟨e₁, he₁_ends⟩ := hab.2
        have he₁_not : e₁ ∉ trailEdges L := by
          intro hmem
          obtain ⟨s, hs, rfl⟩ := mem_trailEdges.mp hmem
          have hsb : b ∈ G.ends s.2.1 := he₁_ends ▸ Sym2.mem_mk_right a b
          rw [hL.ends_ok s hs, Sym2.mem_iff] at hsb
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
          rcases hsb with rfl | rfl
          · exact hbA ⟨⟨i, hi⟩, rfl⟩
          · apply hbA
            by_cases hlt' : i + 1 < L.length
            · exact ⟨⟨i + 1, hlt'⟩, (hL.chain i hlt').symm⟩
            · have hi_last : i = L.length - 1 := by omega
              refine ⟨⟨0, hpos⟩, ?_⟩
              simpa [hi_last] using hL.closed.symm
        obtain ⟨k, hk⟩ := haA
        exact ⟨k, e₁, he₁_not, hk.symm ▸ (he₁_ends ▸ Sym2.mem_mk_left a b)⟩
  obtain ⟨k, e₁, he₁_not, hwk_in⟩ := hex_inc
  obtain ⟨z, hz_ends⟩ := G.ends_eq_otherEnd_any hwk_in
  let F' : Finset E := Finset.univ \ trailEdges L
  have heven' : ∀ v : V, Even (G.subLoopDegree F' v) := by
    intro v
    have hsum : G.subLoopDegree F' v + G.subLoopDegree (trailEdges L) v = G.subLoopDegree Finset.univ v :=
      G.subLoopDegree_sdiff (Finset.subset_univ (trailEdges L)) v
    obtain ⟨a, ha⟩ := heven v
    obtain ⟨b, hb⟩ := G.closedTrail_even_degree hL v
    rw [loopDegree] at ha
    have hle_ba : b ≤ a := by omega
    refine ⟨a - b, ?_⟩
    omega
  obtain ⟨L₂, hL₂, hL₂_start, _⟩ :=
    G.exists_closedTrail_from_edge heven' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e₁, he₁_not⟩) hz_ends
  obtain ⟨hLrot, hLrot_len, hLrot_tr, hLrot_0⟩ := G.rotate_closedTrail hL k.val k.isLt
  have hL₂_univ : G.IsClosedTrail Finset.univ L₂ :=
    ⟨⟨hL₂.nonempty, fun _ _ => Finset.mem_univ _, hL₂.edges_nodup, hL₂.ends_ok, hL₂.chain⟩, hL₂.closed⟩
  have hdisj : Disjoint (trailEdges (L.drop k.val ++ L.take k.val)) (trailEdges L₂) := by
    rw [hLrot_tr, Finset.disjoint_left]
    intro e he₁ he₂
    exact (Finset.mem_sdiff.mp (G.trailEdges_subset hL₂.toIsOpenTrail he₂)).2 he₁
  have hsame : ((L.drop k.val ++ L.take k.val)[0]'(List.length_pos_of_ne_nil hLrot.nonempty)).1 =
      (L₂[0]'(List.length_pos_of_ne_nil hL₂_univ.nonempty)).1 := by
    rw [hLrot_0, hL₂_start]; rfl
  have hcat := G.append_closedTrail hLrot hL₂_univ hdisj hsame
  have hpos₂ : 0 < L₂.length := List.length_pos_of_ne_nil hL₂.nonempty
  have hcat_len : (L.drop k.val ++ L.take k.val ++ L₂).length = m + L₂.length := by
    rw [List.length_append, hLrot_len, hLlen]
  have hcat_le : m + L₂.length ≤ Fintype.card E := by
    have := G.length_le_card_of_openTrail hcat.toIsOpenTrail
    rw [Finset.card_univ, hcat_len] at this
    exact this
  have hmem_S : m + L₂.length ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), _, hcat, hcat_len⟩
  have hmax := Finset.le_max' S (m + L₂.length) hmem_S
  omega

/-- **Petersen's Balanced Edge Partition (Even-Length Eulerian Split):**
If every vertex of a finite multigraph `G` (possibly with loops) has even loop-degree,
`|E|` is even, and all edges lie in one connected component, then `E` splits into two disjoint
subsets `F₁ ⊔ F₂ = univ` with `subLoopDegree F₁ v = subLoopDegree F₂ v` for every vertex `v`. -/
theorem exists_balanced_edge_partition [Fintype E]
    (heven_deg : ∀ v : V, Even (G.loopDegree v))
    (heven_edges : Even (Fintype.card E))
    (hconn : ∀ e₁ e₂ : E, ∀ u ∈ G.ends e₁, ∀ v ∈ G.ends e₂,
      G.underlyingSimpleGraph.Reachable u v) :
    ∃ (F₁ F₂ : Finset E), Disjoint F₁ F₂ ∧ F₁ ∪ F₂ = Finset.univ ∧
      ∀ v : V, G.subLoopDegree F₁ v = G.subLoopDegree F₂ v := by
  classical
  by_cases hempty : IsEmpty E
  · refine ⟨∅, ∅, Finset.disjoint_empty_left _, ?_, fun _ => rfl⟩
    ext e; exact hempty.elim e
  · have : Nonempty E := not_isEmpty_iff.mp hempty
    obtain ⟨L, hL, hLlen⟩ := G.exists_eulerian_closed_trail heven_deg hconn
    have hpos : 0 < L.length := List.length_pos_of_ne_nil hL.nonempty
    have heven_L : L.length % 2 = 0 := by
      obtain ⟨k, hk⟩ := heven_edges; omega
    let eAt (i : Fin L.length) : E := L[i].2.1
    have heAt_inj : Function.Injective eAt := by
      intro i j hij
      have h1 : (L.map (fun s => s.2.1))[i.val]'(by rw [List.length_map]; exact i.isLt) =
          (L.map (fun s => s.2.1))[j.val]'(by rw [List.length_map]; exact j.isLt) := by
        simpa [eAt] using hij
      have hfin := List.nodup_iff_injective_getElem.mp hL.edges_nodup
        (a₁ := ⟨i.val, by rw [List.length_map]; exact i.isLt⟩)
        (a₂ := ⟨j.val, by rw [List.length_map]; exact j.isLt⟩) h1
      exact Fin.ext (congrArg (Fin.val : Fin (L.map (fun s => s.2.1)).length → ℕ) hfin)
    let idxEven : Finset (Fin L.length) := Finset.univ.filter fun i => i.val % 2 = 0
    let idxOdd : Finset (Fin L.length) := Finset.univ.filter fun i => i.val % 2 = 1
    let F₁ : Finset E := idxEven.image eAt
    let F₂ : Finset E := idxOdd.image eAt
    have hdisj_idx : Disjoint idxEven idxOdd := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hdisj : Disjoint F₁ F₂ := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp h2
      exact Finset.disjoint_left.mp hdisj_idx hi (heAt_inj hij ▸ hj)
    have hcov_idx : idxEven ∪ idxOdd = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        idxEven, idxOdd]
      omega
    have hcov : F₁ ∪ F₂ = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ heAt_inj,
          Finset.card_image_of_injective _ heAt_inj, ← Finset.card_union_of_disjoint hdisj_idx,
          hcov_idx, Finset.card_univ, Finset.card_univ, Fintype.card_fin, hLlen]
    refine ⟨F₁, F₂, hdisj, hcov, fun v => ?_⟩
    let shift (i : Fin L.length) : Fin L.length := ⟨(i.val + 1) % L.length, Nat.mod_lt _ hpos⟩
    have hstep_mod : ∀ i : Fin L.length, L[i].2.2 = L[shift i].1 := by
      intro i
      dsimp only [shift]
      by_cases hlt : i.val + 1 < L.length
      · have hmod : (i.val + 1) % L.length = i.val + 1 := Nat.mod_eq_of_lt hlt
        simp only [hmod]
        exact hL.chain i.val hlt
      · have hi_last : i.val = L.length - 1 := by have := i.isLt; omega
        have hmod : (i.val + 1) % L.length = 0 := by
          have hadd : i.val + 1 = L.length := by have := i.isLt; omega
          rw [hadd, Nat.mod_self]
        have h1 : L[i] = L[L.length - 1]'(by omega) := by simp [hi_last]
        have h2 : L[(⟨(i.val + 1) % L.length, Nat.mod_lt _ hpos⟩ : Fin L.length)] = L[0]'hpos := by
          simp [hmod]
        rw [h1, h2]
        exact hL.closed
    have hshift_inj : Function.Injective shift := by
      intro i j hij
      have hv := congrArg Fin.val hij
      dsimp only [shift] at hv
      have hi := i.isLt; have hj := j.isLt
      apply Fin.ext
      by_cases h1 : i.val + 1 < L.length <;> by_cases h2 : j.val + 1 < L.length
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
      · have : j.val + 1 = L.length := by omega
        rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at hv; omega
      · have : i.val + 1 = L.length := by omega
        rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
      · omega
    have hshift_parity : ∀ i : Fin L.length,
        (i.val % 2 = 0 → (shift i).val % 2 = 1) ∧ (i.val % 2 = 1 → (shift i).val % 2 = 0) := by
      intro i
      have hi := i.isLt
      dsimp only [shift]
      by_cases hlt : i.val + 1 < L.length
      · rw [Nat.mod_eq_of_lt hlt]; constructor <;> omega
      · have : i.val + 1 = L.length := by omega
        rw [this, Nat.mod_self]; constructor <;> omega
    have hsum_even_out : (∑ i ∈ idxEven, if L[i].2.2 = v then 1 else 0) =
        ∑ j ∈ idxOdd, if L[j].1 = v then 1 else 0 := by
      refine Finset.sum_bij (fun i _ => shift i) ?_ ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hshift_parity i).1 (Finset.mem_filter.mp hi).2⟩
      · intro i _ j _ h; exact hshift_inj h
      · intro j hj
        have hj_odd : j.val % 2 = 1 := (Finset.mem_filter.mp hj).2
        have hj_lt := j.isLt
        let i : Fin L.length := ⟨j.val - 1, by omega⟩
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [i]; omega⟩, ?_⟩
        apply Fin.ext; dsimp [shift, i]
        have : j.val - 1 + 1 = j.val := by omega
        rw [this, Nat.mod_eq_of_lt hj_lt]
      · intro i _; rw [hstep_mod i]
    have hsum_odd_out : (∑ j ∈ idxOdd, if L[j].2.2 = v then 1 else 0) =
        ∑ i ∈ idxEven, if L[i].1 = v then 1 else 0 := by
      refine Finset.sum_bij (fun j _ => shift j) ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hshift_parity j).2 (Finset.mem_filter.mp hj).2⟩
      · intro i _ j _ h; exact hshift_inj h
      · intro i hi
        have hi_even : i.val % 2 = 0 := (Finset.mem_filter.mp hi).2
        have hi_lt := i.isLt
        by_cases hi0 : i.val = 0
        · let j : Fin L.length := ⟨L.length - 1, by omega⟩
          refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [j]; omega⟩, ?_⟩
          apply Fin.ext; dsimp [shift, j]
          have : L.length - 1 + 1 = L.length := by omega
          rw [this, Nat.mod_self, hi0]
        · let j : Fin L.length := ⟨i.val - 1, by omega⟩
          refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [j]; omega⟩, ?_⟩
          apply Fin.ext; dsimp [shift, j]
          have : i.val - 1 + 1 = i.val := by omega
          rw [this, Nat.mod_eq_of_lt hi_lt]
      · intro j _; rw [hstep_mod j]
    have hF1 : G.subLoopDegree F₁ v =
        (∑ i ∈ idxEven, if L[i].1 = v then 1 else 0) +
        (∑ i ∈ idxEven, if L[i].2.2 = v then 1 else 0) := by
      unfold subLoopDegree
      rw [Finset.sum_image (fun _ _ _ _ h => heAt_inj h), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact G.incCount_eq_ends v L[i].1 L[i].2.2 (eAt i) (hL.ends_ok L[i] (List.getElem_mem i.isLt))
    have hF2 : G.subLoopDegree F₂ v =
        (∑ j ∈ idxOdd, if L[j].1 = v then 1 else 0) +
        (∑ j ∈ idxOdd, if L[j].2.2 = v then 1 else 0) := by
      unfold subLoopDegree
      rw [Finset.sum_image (fun _ _ _ _ h => heAt_inj h), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact G.incCount_eq_ends v L[j].1 L[j].2.2 (eAt j) (hL.ends_ok L[j] (List.getElem_mem j.isLt))
    rw [hF1, hF2, hsum_even_out, hsum_odd_out, add_comm]

end Trails

end Multigraph
