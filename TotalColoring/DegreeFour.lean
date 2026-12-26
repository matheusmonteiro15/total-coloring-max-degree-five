module

public import TotalColoring.Defs
public import TotalColoring.BrooksArboricity
public import TotalColoring.Eulerian
public import TotalColoring.GoodColoring

/-!
# Kostochka's Theorem 1: Multigraphs of Maximum Degree at Most 4

We formalize Section 3 of Kostochka (1996, *Discrete Math.* 162, pp. 201–203):

- `Multigraph.lemma1_optimal_cut`: Every connected `4`-regular loopless multigraph `G ≇ K₅`
  admits a bipartition `[V₁, V₁ᶜ]` such that (1) both `G(V₁)` and `G(V₁ᶜ)` have no cycles of
  length `≥ 3`, (2) `Δ(G(V₁)) ≤ 2` and `Δ(G(V₁ᶜ)) ≤ 2`, and (3) the bipartite cut multigraph
  `G([V₁, V₁ᶜ])` is connected.
- `Multigraph.lemma2_two_factors`: Every `4`-regular connected multigraph with a cut satisfying
  Lemma 1 decomposes into two disjoint `2`-factors `F₁ ⊔ F₂` with `Δ(G(F_i) ∩ G(V_j)) ≤ 1`.
- `Multigraph.totalColorable_five_of_K5`: Every `4`-regular loopless multigraph whose underlying
  simple graph is `K₅` is totally `5`-colorable.
- `Multigraph.kostochka_multigraph_maxDegree_le_four`: **Theorem 1** — every finite loopless
  multigraph with maximum degree at most `4` is totally `6`-colorable.
-/

@[expose] public section

open SimpleGraph

namespace Multigraph

section HelperLemmas

/-- Membership characterization for `Multigraph.cutEdges`. -/
lemma mem_cutEdges {V E : Type*} [Fintype E] (G : Multigraph V E) (S : Finset V) (e : E) :
    e ∈ G.cutEdges S ↔ ∃ u v, G.ends e = s(u, v) ∧ u ∈ S ∧ v ∉ S := by
  classical
  simp [Multigraph.cutEdges, Multigraph.cutEdgesIn]

/-- Adding a vertex with at most one neighbor in an acyclic induced subgraph preserves acyclicity
(re-exported cleanly for `SimpleGraph` subsets). -/
private lemma isAcyclic_insert_le_one {V : Type*} {H : SimpleGraph V}
    {A : Set V} (hA : (H.induce A).IsAcyclic) (w : V)
    (hle : ∀ a ∈ A, ∀ b ∈ A, H.Adj w a → H.Adj w b → a = b) :
    (H.induce (insert w A)).IsAcyclic := by
  classical
  intro v c hc
  let w₀ : ↥(insert w A) := ⟨w, Set.mem_insert w A⟩
  by_cases hw : w₀ ∈ c.support
  · have hc' : (c.rotate w₀ hw).IsCycle := (Walk.isCycle_rotate hw).mpr hc
    have h3 : 3 ≤ (c.rotate w₀ hw).length := hc'.three_le_length
    generalize hc'_eq : c.rotate w₀ hw = c' at hc' h3
    cases c' with
    | nil => simp at h3
    | @cons _ a _ hwa q =>
      have hq_nodup : q.support.Nodup := by
        simpa using hc'.support_nodup
      have hq_len : 2 ≤ q.length := by simp only [Walk.length_cons] at h3; omega
      have hqr_nodup : q.reverse.support.Nodup := by
        rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hq_nodup
      have hqr_len : 2 ≤ q.reverse.length := by rwa [Walk.length_reverse]
      generalize hr_eq : q.reverse = qr at hqr_nodup hqr_len
      cases qr with
      | nil => simp at hqr_len
      | @cons _ b _ hwb p =>
        simp only [Walk.support_cons, List.nodup_cons] at hqr_nodup
        have hp_len : 1 ≤ p.length := by simp only [Walk.length_cons] at hqr_len; omega
        have hab : a ≠ b := by
          intro h; subst h
          cases p with
          | nil => simp at hp_len
          | @cons _ _ _ _ p' =>
            have hp_nodup := hqr_nodup.2
            simp only [Walk.support_cons, List.nodup_cons] at hp_nodup
            exact hp_nodup.1 (Walk.end_mem_support p')
        have haA : a.1 ∈ A := by
          rcases a.2 with h | h
          · have hwa' : H.Adj w a.1 := hwa; rw [h] at hwa'; exact absurd hwa' (H.loopless.irrefl w)
          · exact h
        have hbA : b.1 ∈ A := by
          rcases b.2 with h | h
          · have hwb' : H.Adj w b.1 := hwb; rw [h] at hwb'; exact absurd hwb' (H.loopless.irrefl w)
          · exact h
        exact hab (Subtype.ext (hle a.1 haA b.1 hbA hwa hwb))
  · -- Support avoids `w₀`, so lift `c` to `H.induce A`.
    have hsub : ∀ z ∈ c.support, z.1 ∈ A := by
      intro z hz
      rcases z.2 with h | h
      · exact absurd ((show z = w₀ from Subtype.ext h) ▸ hz) hw
      · exact h
    let cH := c.map (Embedding.induce (G := H) (insert w A)).toHom
    have hcH_mem : ∀ x ∈ cH.support, x ∈ A := by
      intro x hx
      dsimp only [cH] at hx
      rw [Walk.support_map, List.mem_map] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      exact hsub u hu
    let cA : (H.induce A).Walk ⟨v.1, hsub v (Walk.start_mem_support c)⟩
        ⟨v.1, hsub v (Walk.start_mem_support c)⟩ := cH.induce A hcH_mem
    have hmap_ind : ∀ {u₁ u₂ : V} (p : H.Walk u₁ u₂) (hp : ∀ x ∈ p.support, x ∈ A),
        (p.induce A hp).map (Embedding.induce (G := H) A).toHom = p := by
      intro u₁ u₂ p
      induction p with
      | nil => intro _; rfl
      | @cons a b c hab q ih =>
        intro hp
        simp only [Walk.induce_cons, Walk.map_cons]
        congr 1; exact ih fun x hx => hp x (by simp [hx])
    have hmapA : cA.map (Embedding.induce (G := H) A).toHom = cH := hmap_ind cH hcH_mem
    have hcH_cyc : cH.IsCycle := hc.map (Embedding.induce (G := H) (insert w A)).injective
    have hcA_cyc : cA.IsCycle := by
      have hm : (cA.map (Embedding.induce (G := H) A).toHom).IsCycle := hmapA.symm ▸ hcH_cyc
      rw [Walk.isCycle_def] at hm ⊢
      refine ⟨?_, ?_, ?_⟩
      · rw [Walk.isTrail_def] at hm ⊢
        rw [Walk.edges_map] at hm
        exact List.Nodup.of_map _ hm.1
      · intro hnil; exact hm.2.1 (by simp [hnil])
      · rw [Walk.support_map] at hm
        have htail : (List.map (⇑(Embedding.induce (G := H) A).toHom) cA.support).tail =
            List.map (⇑(Embedding.induce (G := H) A).toHom) cA.support.tail := by
          cases cA.support <;> rfl
        rw [htail] at hm
        exact List.Nodup.of_map _ hm.2.2
    exact hA cA hcA_cyc

/-- Disjoint union of two induced acyclic subgraphs with no cross-edges is acyclic. -/
private lemma isAcyclic_union_of_no_cross {V : Type*} {H : SimpleGraph V}
    {A B : Set V} (hA : (H.induce A).IsAcyclic) (hB : (H.induce B).IsAcyclic)
    (hnocross : ∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b) :
    (H.induce (A ∪ B)).IsAcyclic := by
  intro v c hc
  have hstay : ∀ {S : Set V} (hS : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, H.Adj x y → (x ∈ S ↔ y ∈ S))
      {x y : ↥(A ∪ B)} (p : (H.induce (A ∪ B)).Walk x y), x.1 ∈ S ↔ y.1 ∈ S := by
    intro S hS x y p
    induction p with
    | nil => rfl
    | @cons a b _ hab _ ih => exact (hS a.1 a.2 b.1 b.2 hab).trans ih
  have hlift : ∀ {S : Set V}, (H.induce S).IsAcyclic → (∀ z ∈ c.support, z.1 ∈ S) → False := by
    intro S hS hsub
    let cH := c.map (Embedding.induce (G := H) (A ∪ B)).toHom
    have hcH_mem : ∀ x ∈ cH.support, x ∈ S := by
      intro x hx
      dsimp only [cH] at hx
      rw [Walk.support_map, List.mem_map] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      exact hsub u hu
    let cS : (H.induce S).Walk ⟨v.1, hsub v (Walk.start_mem_support c)⟩
        ⟨v.1, hsub v (Walk.start_mem_support c)⟩ := cH.induce S hcH_mem
    have hmap_ind : ∀ {u₁ u₂ : V} (p : H.Walk u₁ u₂) (hp : ∀ x ∈ p.support, x ∈ S),
        (p.induce S hp).map (Embedding.induce (G := H) S).toHom = p := by
      intro u₁ u₂ p
      induction p with
      | nil => intro _; rfl
      | @cons a b c hab q ih =>
        intro hp
        simp only [Walk.induce_cons, Walk.map_cons]
        congr 1; exact ih fun x hx => hp x (by simp [hx])
    have hcH_cyc : cH.IsCycle := hc.map (Embedding.induce (G := H) (A ∪ B)).injective
    have hm : (cS.map (Embedding.induce (G := H) S).toHom).IsCycle :=
      (hmap_ind cH hcH_mem).symm ▸ hcH_cyc
    have hcS_cyc : cS.IsCycle := by
      rw [Walk.isCycle_def] at hm ⊢
      refine ⟨?_, ?_, ?_⟩
      · rw [Walk.isTrail_def] at hm ⊢; rw [Walk.edges_map] at hm; exact List.Nodup.of_map _ hm.1
      · intro hnil; exact hm.2.1 (by simp [hnil])
      · rw [Walk.support_map] at hm
        have htail : (List.map (⇑(Embedding.induce (G := H) S).toHom) cS.support).tail =
            List.map (⇑(Embedding.induce (G := H) S).toHom) cS.support.tail := by
          cases cS.support <;> rfl
        rw [htail] at hm; exact List.Nodup.of_map _ hm.2.2
    exact hS cS hcS_cyc
  classical
  rcases v.2 with hvA | hvB
  · refine hlift hA fun z hz => ?_
    have hclosed : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, H.Adj x y → (x ∈ A ↔ y ∈ A) := by
      intro x hx y hy hxy
      constructor
      · intro hxA; rcases hy with hyA | hyB; exact hyA; exact absurd hxy (hnocross x hxA y hyB)
      · intro hyA; rcases hx with hxA | hxB; exact hxA; exact absurd hxy.symm (hnocross y hyA x hxB)
    exact (hstay hclosed (c.takeUntil z hz)).mp hvA
  · refine hlift hB fun z hz => ?_
    have hclosed : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, H.Adj x y → (x ∈ B ↔ y ∈ B) := by
      intro x hx y hy hxy
      constructor
      · intro hxB; rcases hy with hyA | hyB; exact absurd hxy.symm (hnocross y hyA x hxB); exact hyB
      · intro hyB; rcases hx with hxA | hxB; exact absurd hxy (hnocross x hxA y hyB); exact hxB
    exact (hstay hclosed (c.takeUntil z hz)).mp hvB

/-- Every nonempty finite forest has a vertex of degree at most `1`. -/
private lemma exists_leaf_of_isAcyclic {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hacyc : H.IsAcyclic) [Nonempty V] :
    ∃ v : V, H.degree v ≤ 1 := by
  classical
  let IsChain (L : List V) : Prop := L.Nodup ∧ L.IsChain H.Adj
  let validL : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun l =>
    ∃ L : List V, IsChain L ∧ L.length = l
  have hvalid_ne : validL.Nonempty := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hpos := Fintype.card_pos (α := V)
    exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), [v₀],
      ⟨List.nodup_singleton _, List.isChain_singleton _⟩, rfl⟩⟩
  set m := validL.max' hvalid_ne
  obtain ⟨L, ⟨hL_nodup, hL_chain⟩, hL_len⟩ := (Finset.mem_filter.mp (Finset.max'_mem validL hvalid_ne)).2
  change L.length = m at hL_len
  have hm_pos : 1 ≤ m := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hpos := Fintype.card_pos (α := V)
    exact Finset.le_max' validL 1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), [v₀],
      ⟨List.nodup_singleton _, List.isChain_singleton _⟩, rfl⟩)
  have hm_max : ∀ L' : List V, IsChain L' → L'.length ≤ m := fun L' hL' =>
    Finset.le_max' validL L'.length (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hL'.1.length_le_card; omega), L', hL', rfl⟩)
  let u := L[m - 1]'(by omega)
  refine ⟨u, ?_⟩
  rw [← H.card_neighborFinset_eq_degree]
  -- Every neighbor `w` of `u` MUST lie in `L` (by maximality of `m`) and MUST equal `L[m - 2]` (by acyclicity)!
  have hnb_sub : ∀ w ∈ H.neighborFinset u, m ≥ 2 ∧ w = L[m - 2]'(by omega) := by
    intro w hw
    have huw : H.Adj u w := (H.mem_neighborFinset u w).mp hw
    have hwL : w ∈ L := by
      by_contra hnot
      have hsnoc : IsChain (L ++ [w]) := by
        refine ⟨?_, ?_⟩
        · rw [List.nodup_append]
          exact ⟨hL_nodup, List.nodup_singleton w, fun x hx y hy hxy => by
            rw [List.mem_singleton.mp hy] at hxy; exact hnot (hxy ▸ hx)⟩
        · rw [List.isChain_iff_getElem]
          intro i hi
          simp only [List.length_append, List.length_singleton, hL_len] at hi
          by_cases hlt : i + 1 < m
          · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
            exact List.isChain_iff_getElem.mp hL_chain i (by omega)
          · have hi_eq : i = m - 1 := by omega
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have h0 : i + 1 - L.length = 0 := by omega
            simp only [h0, List.getElem_cons_zero]
            simpa [u, hi_eq] using huw
      have hle := hm_max (L ++ [w]) hsnoc
      simp only [List.length_append, List.length_singleton, hL_len] at hle
      omega
    obtain ⟨k, hk, hLk⟩ := List.mem_iff_getElem.mp hwL
    have hk_ne : k ≠ m - 1 := by
      intro h; subst h
      simp [u, hLk] at huw
    have hm2 : 2 ≤ m := by omega
    refine ⟨hm2, ?_⟩
    by_contra hne
    have hk_lt : k + 1 < m - 1 := by
      have : k ≠ m - 2 := fun h => hne (by subst h; exact hLk.symm)
      omega
    -- Build a cycle `[L[k], L[k+1], ..., L[m-1], L[k]]` of length `(m - 1 - k) + 1 ≥ 3`, contradicting `hacyc`!
    have hex_walk : ∀ (a b : ℕ) (ha : a ≤ b) (hb : b < m),
        ∃ p : H.Walk (L[a]'(by omega)) (L[b]'(by omega)),
          p.support = (L.drop a).take (b - a + 1) := by
      intro a b ha hb
      induction hdiff : b - a generalizing b with
      | zero =>
        have hab : a = b := by omega
        subst hab
        refine ⟨Walk.nil, ?_⟩
        apply List.ext_getElem
        · simp [hL_len]; omega
        · intro i h1 h2
          have hi : i = 0 := by simp at h1; omega
          subst hi; simp
      | succ d ih =>
        obtain ⟨p, hp⟩ := ih (b - 1) (by omega) (by omega) (by omega)
        have hadj : H.Adj (L[b - 1]'(by omega)) (L[b]'(by omega)) := by
          have := List.isChain_iff_getElem.mp hL_chain (b - 1) (by omega)
          have hadd : b - 1 + 1 = b := by omega
          simpa [hadd] using this
        refine ⟨p.concat hadj, ?_⟩
        rw [Walk.support_concat, hp]
        apply List.ext_getElem
        · simp [hL_len]; omega
        · intro i h1 h2
          simp only [List.length_take, List.length_drop, hL_len] at h2
          by_cases hlt : i < b - a
          · rw [List.getElem_append_left (by simp [hL_len]; omega),
                List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
          · have hi_eq : i = b - a := by omega
            have hlen1 : ((L.drop a).take (d + 1)).length = b - a := by
              simp [hL_len]; omega
            rw [List.getElem_append_right (by omega)]
            have hsub0 : i - ((L.drop a).take (d + 1)).length = 0 := by omega
            simp only [hsub0, List.getElem_cons_zero, List.getElem_take, List.getElem_drop]
            congr 1; omega
    obtain ⟨p, hp⟩ := hex_walk k (m - 1) (by omega) (by omega)
    let cyc : H.Walk (L[k]'(by omega)) (L[k]'(by omega)) := p.concat (hLk ▸ huw)
    have hcyc_sup_tail : cyc.support.tail =
        (L.drop (k + 1)).take (m - 1 - k) ++ [L[k]'(by omega)] := by
      rw [Walk.support_concat, hp]
      have htake : (L.drop k).take (m - 1 - k + 1) = L[k]'(by omega) :: (L.drop (k + 1)).take (m - 1 - k) := by
        apply List.ext_getElem
        · simp [hL_len]; omega
        · intro i h1 h2
          cases i with
          | zero => simp
          | succ i =>
            simp only [List.getElem_take, List.getElem_drop, List.getElem_cons_succ]
            congr 1; omega
      rw [htake, List.cons_append, List.tail_cons]
    have hcyc_nodup : cyc.support.tail.Nodup := by
      rw [hcyc_sup_tail, List.nodup_append]
      refine ⟨(hL_nodup.drop).take, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
      rw [List.mem_singleton.mp hy] at hxy; subst hxy
      obtain ⟨t, ht, heq⟩ := List.mem_iff_getElem.mp hx
      simp only [List.length_take, List.length_drop, hL_len] at ht
      simp only [List.getElem_take, List.getElem_drop] at heq
      have hfin := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hL_nodup
        (a₁ := ⟨k + 1 + t, by omega⟩) (a₂ := ⟨k, by omega⟩) heq)
      dsimp only at hfin; omega
    have hcyc_len3 : 3 ≤ cyc.length := by
      have hlen : cyc.support.tail.length = cyc.length := by
        rw [List.length_tail, Walk.length_support]; omega
      rw [← hlen, hcyc_sup_tail]
      simp [hL_len]; omega
    have hcyc_isCyc : cyc.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨?_, ?_, hcyc_nodup⟩
      · rw [Walk.isTrail_def]
        have hp_path : p.IsPath := by
          rw [Walk.isPath_def, hp]; exact (hL_nodup.drop).take
        rw [Walk.edges_concat, List.concat_eq_append, List.nodup_append]
        refine ⟨hp_path.edges_nodup, List.nodup_singleton _, fun e₁ he₁ e₂ he₂ heq => ?_⟩
        rw [List.mem_singleton.mp he₂] at heq; subst heq
        have hedge_p : ∀ {a b : V} (q : H.Walk a b), ∀ e ∈ q.edges,
            ∃ (i : ℕ) (hi : i + 1 < q.support.length),
              e = s(q.support[i]'(by omega), q.support[i + 1]'hi) := by
          intro a b q
          induction q with
          | nil => intro _ h; simp at h
          | @cons x y z hxy q' ih =>
            intro e he
            simp only [Walk.edges_cons, List.mem_cons] at he
            rcases he with rfl | he'
            · refine ⟨0, by simp, ?_⟩
              cases q' <;> simp
            · obtain ⟨i, hi, rfl⟩ := ih e he'
              exact ⟨i + 1, by simp at hi ⊢; omega, by simp⟩
        obtain ⟨i, hi, heq_e⟩ := hedge_p p _ he₁
        have hi' : i + 1 < m - 1 - k + 1 := by
          rw [hp, List.length_take, List.length_drop, hL_len] at hi; omega
        have hs1 : p.support[i]'(by omega) = L[k + i]'(by omega) := by
          rw [List.getElem_of_eq hp (by omega), List.getElem_take, List.getElem_drop]
        have hs2 : p.support[i + 1]'hi = L[k + (i + 1)]'(by omega) := by
          rw [List.getElem_of_eq hp hi, List.getElem_take, List.getElem_drop]
        rw [hs1, hs2] at heq_e
        rcases Sym2.eq_iff.mp heq_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1' := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hL_nodup
            (a₁ := ⟨m - 1, by omega⟩) (a₂ := ⟨k + i, by omega⟩) h1)
          dsimp only at h1'; omega
        · have h1' := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hL_nodup
            (a₁ := ⟨m - 1, by omega⟩) (a₂ := ⟨k + (i + 1), by omega⟩) h1)
          have h2' := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hL_nodup
            (a₁ := ⟨k, by omega⟩) (a₂ := ⟨k + i, by omega⟩) h2)
          dsimp only at h1' h2'; omega
      · intro hnil; simp [hnil] at hcyc_len3
    exact hacyc cyc hcyc_isCyc
  by_cases hm2 : 2 ≤ m
  · have hsub : H.neighborFinset u ⊆ {L[m - 2]'(by omega)} := fun w hw =>
      Finset.mem_singleton.mpr (hnb_sub w hw).2
    exact (Finset.card_le_card hsub).trans (by simp)
  · have hemp : H.neighborFinset u = ∅ := by
      ext w; simp only [Finset.notMem_empty, iff_false]
      intro hw; exact hm2 (hnb_sub w hw).1
    rw [hemp]; simp

/-- A finite simple graph `H₁ ⊔ M` where `H₁` is acyclic (a forest) and `M` has maximum degree
at most `1` (a matching) is `2`-degenerate and hence `3`-colorable. -/
private lemma colorable_forest_plus_matching {V : Type*} [Fintype V] [DecidableEq V]
    (H₁ M : SimpleGraph V) [DecidableRel H₁.Adj] [DecidableRel M.Adj]
    (hacyc : H₁.IsAcyclic) (hM : ∀ v : V, M.degree v ≤ 1) :
    ∃ c : V → Fin 3, ∀ u v, (H₁ ⊔ M).Adj u v → c u ≠ c v := by
  classical
  suffices ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∃ c : V → Fin 3, ∀ u ∈ S, ∀ v ∈ S, (H₁ ⊔ M).Adj u v → c u ≠ c v by
    obtain ⟨c, hc⟩ := this (Finset.univ : Finset V).card Finset.univ rfl
    exact ⟨c, fun u v huv => hc u (Finset.mem_univ _) v (Finset.mem_univ _) huv⟩
  intro n
  induction n with
  | zero =>
    intro S hS
    have hemp : S = ∅ := Finset.card_eq_zero.mp hS
    exact ⟨fun _ => 0, fun u hu => (Finset.notMem_empty u (hemp ▸ hu)).elim⟩
  | succ n ih =>
    intro S hS
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have : Nonempty (S : Set V) := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
    obtain ⟨v, hv_deg1⟩ := exists_leaf_of_isAcyclic (H₁.induce (S : Set V)) (hacyc.induce _)
    have hcard_er : (S.erase v.1).card = n := by
      rw [Finset.card_erase_of_mem v.2, hS]; omega
    obtain ⟨c', hc'⟩ := ih (S.erase v.1) hcard_er
    -- Count neighbors of `v.1` in `S.erase v.1` under `H₁ ⊔ M`: at most `1 + 1 = 2`!
    let nbH := (S.erase v.1).filter fun w => H₁.Adj v.1 w
    let nbM := (S.erase v.1).filter fun w => M.Adj v.1 w
    have hnbH_le1 : nbH.card ≤ 1 := by
      have hle : nbH.card ≤ ((H₁.induce (S : Set V)).neighborFinset v).card := by
        refine Finset.card_le_card_of_injOn
          (fun w => if hw : w ∈ S then (⟨w, hw⟩ : (S : Set V)) else v) ?_ ?_
        · intro w hw
          have hwS : w ∈ S := Finset.mem_of_mem_erase (Finset.mem_filter.mp hw).1
          dsimp only
          rw [dite_eq_left_of_eq_true (eq_true hwS)]
          exact ((H₁.induce (S : Set V)).mem_neighborFinset v ⟨w, hwS⟩).mpr (Finset.mem_filter.mp hw).2
        · intro w₁ hw₁ w₂ hw₂ heq
          have h1 : w₁ ∈ S := Finset.mem_of_mem_erase (Finset.mem_filter.mp hw₁).1
          have h2 : w₂ ∈ S := Finset.mem_of_mem_erase (Finset.mem_filter.mp hw₂).1
          dsimp only at heq
          rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at heq
          exact congrArg Subtype.val heq
      rw [(H₁.induce (S : Set V)).card_neighborFinset_eq_degree] at hle
      exact hle.trans hv_deg1
    have hnbM_le1 : nbM.card ≤ 1 := by
      have hsub : nbM ⊆ M.neighborFinset v.1 := fun w hw =>
        (M.mem_neighborFinset v.1 w).mpr (Finset.mem_filter.mp hw).2
      exact (Finset.card_le_card hsub).trans (by rw [M.card_neighborFinset_eq_degree]; exact hM v.1)
    let forb : Finset (Fin 3) := (nbH ∪ nbM).image c'
    have hforb_le2 : forb.card ≤ 2 :=
      Finset.card_image_le.trans ((Finset.card_union_le nbH nbM).trans (by omega))
    have hlt : forb.card < (Finset.univ : Finset (Fin 3)).card := by simp; omega
    obtain ⟨col, _, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨Function.update c' v.1 col, fun a ha b hb hab => ?_⟩
    have hne_ab : a ≠ b := (H₁ ⊔ M).ne_of_adj hab
    by_cases hav : a = v.1
    · subst hav
      have hbv : b ≠ v.1 := hne_ab.symm
      rw [Function.update_self, Function.update_of_ne hbv]
      intro heq
      apply hcol
      refine Finset.mem_image.mpr ⟨b, ?_, heq.symm⟩
      rcases hab with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbv, hb⟩, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbv, hb⟩, h2⟩)
    · by_cases hbv : b = v.1
      · subst hbv
        rw [Function.update_self, Function.update_of_ne hav]
        intro heq
        apply hcol
        refine Finset.mem_image.mpr ⟨a, ?_, heq⟩
        rcases hab with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hav, ha⟩, h1.symm⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hav, ha⟩, h2.symm⟩)
      · rw [Function.update_of_ne hav, Function.update_of_ne hbv]
        exact hc' a (Finset.mem_erase.mpr ⟨hav, ha⟩) b (Finset.mem_erase.mpr ⟨hbv, hb⟩) hab

end HelperLemmas

section Lemma1And2

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **Kostochka's Lemma 1 (1996, p. 201):**
Every connected `4`-regular loopless multigraph `G` whose underlying simple graph is not `K₅`
admits a bipartition `V₁ : Finset V` such that:
1. Both induced simple subgraphs on `V₁` and `V₁ᶜ` are acyclic (no cycles of length `≥ 3`);
2. Every vertex `v ∈ V₁` has at most `2` edges in `G` with both endpoints in `V₁`, and
   every vertex `v ∉ V₁` has at most `2` edges in `G` with both endpoints outside `V₁`;
3. The bipartite cut multigraph `G([V₁, V₁ᶜ])` is connected. -/
theorem lemma1_optimal_cut (G : Multigraph V E) (hloop : G.IsLoopless)
    (hconn : (G.toSimpleGraph hloop).Connected)
    (hreg : G.IsRegularOfDegree 4)
    (hnotK5 : ¬ (G.toSimpleGraph hloop = ⊤ ∧ Fintype.card V = 5)) :
    ∃ V₁ : Finset V,
      ((G.toSimpleGraph hloop).induce (V₁ : Set V)).IsAcyclic ∧
      ((G.toSimpleGraph hloop).induce ((V₁ : Set V)ᶜ)).IsAcyclic ∧
      (∀ v ∈ V₁, (Finset.univ.filter fun e : E => v ∈ G.ends e ∧ ∀ w ∈ G.ends e, w ∈ V₁).card ≤ 2) ∧
      (∀ v ∉ V₁, (Finset.univ.filter fun e : E => v ∈ G.ends e ∧ ∀ w ∈ G.ends e, w ∉ V₁).card ≤ 2) ∧
      ((G.restrictEdges (G.cutEdges V₁)).toSimpleGraph (fun e => hloop e.1)).Connected := by
  classical
  let H := G.toSimpleGraph hloop
  have hH_deg4 : ∀ v, H.degree v ≤ 4 := fun v =>
    (G.toSimpleGraph_degree_le hloop v).trans (hreg v).le
  obtain ⟨S₀, hS₀A, hS₀B⟩ :=
    TotalColoring.borodin_kronk_mitchem_vertex_arboricity H hconn hH_deg4 hnotK5
  let Good (A : Finset V) : Prop :=
    (H.induce (A : Set V)).IsAcyclic ∧ (H.induce ((A : Set V)ᶜ)).IsAcyclic
  let goodSets : Finset (Finset V) := Finset.univ.filter Good
  have hgood_ne : goodSets.Nonempty := by
    let A₀ : Finset V := Finset.univ.filter (· ∈ S₀)
    have hA₀_coe : (A₀ : Set V) = S₀ := by ext v; simp [A₀]
    refine ⟨A₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · rwa [hA₀_coe]
    · rwa [hA₀_coe]
  obtain ⟨V₁, hV₁_mem, hV₁_max⟩ :=
    Finset.exists_max_image goodSets (fun A => (G.cutEdges A).card) hgood_ne
  obtain ⟨hA₁, hA₂⟩ := (Finset.mem_filter.mp hV₁_mem).2
  -- Helper: cut edges incident to a vertex `v` vs internal edges incident to `v`.
  have hdeg_split : ∀ (A : Finset V) (v : V),
      (Finset.univ.filter fun e : E => v ∈ G.ends e ∧ e ∈ G.cutEdges A).card +
      (Finset.univ.filter fun e : E => v ∈ G.ends e ∧ e ∉ G.cutEdges A).card = 4 := by
    intro A v
    have hdisj : Disjoint
        (Finset.univ.filter fun e : E => v ∈ G.ends e ∧ e ∈ G.cutEdges A)
        (Finset.univ.filter fun e : E => v ∈ G.ends e ∧ e ∉ G.cutEdges A) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : (Finset.univ.filter fun e : E => v ∈ G.ends e ∧ e ∈ G.cutEdges A) ∪
        (Finset.univ.filter fun e : E => v ∈ G.ends e ∧ e ∉ G.cutEdges A) =
        Finset.univ.filter fun e : E => v ∈ G.ends e := by
      ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [hunion]
    have hdeg := hreg v
    rw [G.degree_eq_card_filter v] at hdeg
    convert hdeg
  -- Property (2a): `v ∈ V₁` has at most `2` internal edges in `V₁`.
  have hdeg1 : ∀ v ∈ V₁,
      (Finset.univ.filter fun e : E => v ∈ G.ends e ∧ ∀ w ∈ G.ends e, w ∈ V₁).card ≤ 2 := by
    intro v hv
    by_contra hgt; push Not at hgt
    let E_in := Finset.univ.filter fun e : E => v ∈ G.ends e ∧ ∀ w ∈ G.ends e, w ∈ V₁
    let E_cut := Finset.univ.filter fun e : E => v ∈ G.ends e ∧ e ∈ G.cutEdges V₁
    have hEin_eq : E_in = Finset.univ.filter fun e : E => v ∈ G.ends e ∧ e ∉ G.cutEdges V₁ := by
      ext e
      simp only [E_in, Finset.mem_filter, Finset.mem_univ, true_and, Multigraph.mem_cutEdges]
      constructor
      · rintro ⟨hv_e, hall⟩
        refine ⟨hv_e, fun ⟨u, w, he, hu, hw⟩ => ?_⟩
        exact hw (hall w (he ▸ Sym2.mem_mk_right u w))
      · rintro ⟨hv_e, hncut⟩
        refine ⟨hv_e, fun w hw => ?_⟩
        by_contra hw1
        obtain ⟨x, hx⟩ := G.ends_eq_otherEnd_any hv_e
        rw [hx, Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact hw1 hv
        · exact hncut ⟨v, w, hx, hv, hw1⟩
    have hcut_le1 : E_cut.card ≤ 1 := by
      have hsp := hdeg_split V₁ v
      rw [← hEin_eq] at hsp
      change E_cut.card + E_in.card = 4 at hsp
      have : 3 ≤ E_in.card := by change 2 < E_in.card at hgt; omega
      omega
    -- Moving `v` out of `V₁` preserves acyclicity and strictly increases cut size!
    let V₁' := V₁.erase v
    have hA₁' : (H.induce (V₁' : Set V)).IsAcyclic := by
      let f : H.induce (V₁' : Set V) ↪g H.induce (V₁ : Set V) :=
        { toFun := fun x => ⟨x.1, Finset.mem_of_mem_erase x.2⟩
          inj' := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
          map_rel_iff' := Iff.rfl }
      exact hA₁.embedding f
    have hA₂' : (H.induce ((V₁' : Set V)ᶜ)).IsAcyclic := by
      have hcoe : ((V₁' : Set V)ᶜ) = insert v ((V₁ : Set V)ᶜ) := by
        ext x; simp [V₁']; tauto
      rw [hcoe]
      refine isAcyclic_insert_le_one hA₂ v fun a ha b hb hva hvb => ?_
      have hvb_ne : v ≠ b := H.ne_of_adj hvb
      obtain ⟨e₁, he₁⟩ := hva
      obtain ⟨e₂, he₂⟩ := hvb
      have h1 : e₁ ∈ E_cut := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁ ▸ Sym2.mem_mk_left _ _,
        (G.mem_cutEdges V₁ e₁).mpr ⟨v, a, he₁, hv, ha⟩⟩
      have h2 : e₂ ∈ E_cut := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₂ ▸ Sym2.mem_mk_left _ _,
        (G.mem_cutEdges V₁ e₂).mpr ⟨v, b, he₂, hv, hb⟩⟩
      have he12 : e₁ = e₂ := Finset.card_le_one.mp hcut_le1 e₁ h1 e₂ h2
      have hsym : s(v, a) = s(v, b) := he₁.symm.trans (he12 ▸ he₂)
      rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h hvb_ne
    have hcut_gt : (G.cutEdges V₁).card < (G.cutEdges V₁').card := by
      -- `cutEdges V₁' = (cutEdges V₁ \ E_cut) ∪ E_in` (disjoint!).
      have hcut_eq : G.cutEdges V₁' = (G.cutEdges V₁ \ E_cut) ∪ E_in := by
        ext e
        simp only [Finset.mem_union, Finset.mem_sdiff, Multigraph.mem_cutEdges, E_cut, E_in,
          Finset.mem_filter, Finset.mem_univ, true_and, V₁', Finset.mem_erase]
        constructor
        · rintro ⟨a, b, hab, ⟨hav, ha1⟩, hnb⟩
          have hbv : b = v ∨ b ∉ V₁ := by tauto
          rcases hbv with rfl | hb1
          · right
            refine ⟨hab ▸ Sym2.mem_mk_right _ _, fun w hw => ?_⟩
            rw [hab, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
          · left
            refine ⟨⟨a, b, hab, ha1, hb1⟩, fun ⟨hv_e, _⟩ => ?_⟩
            rw [hab, Sym2.mem_iff] at hv_e
            rcases hv_e with h | h
            · exact hav h.symm
            · exact hb1 (h ▸ hv)
        · rintro (⟨⟨a, b, hab, ha1, hb1⟩, hnot⟩ | ⟨hv_e, hall⟩)
          · have hav : a ≠ v := fun h => hnot ⟨h ▸ (hab ▸ Sym2.mem_mk_left _ _), ⟨a, b, hab, ha1, hb1⟩⟩
            exact ⟨a, b, hab, ⟨hav, ha1⟩, fun ⟨_, h⟩ => hb1 h⟩
          · obtain ⟨w, hw_ends⟩ := G.ends_eq_otherEnd_any hv_e
            have hwv : w ≠ v := fun h => hloop e (hw_ends ▸ h ▸ Sym2.mk_isDiag_iff.mpr rfl)
            have hw1 : w ∈ V₁ := hall w (hw_ends ▸ Sym2.mem_mk_right _ _)
            exact ⟨w, v, hw_ends.trans Sym2.eq_swap, ⟨hwv, hw1⟩, fun ⟨h, _⟩ => h rfl⟩
      have hdisj : Disjoint (G.cutEdges V₁ \ E_cut) E_in := by
        rw [Finset.disjoint_left]; intro e h1 h2
        rw [hEin_eq] at h2
        exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_sdiff.mp h1).1
      have hsub : E_cut ⊆ G.cutEdges V₁ := fun e he => (Finset.mem_filter.mp he).2.2
      rw [hcut_eq, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
      have : 3 ≤ E_in.card := by change 2 < E_in.card at hgt; omega
      have hle_c : E_cut.card ≤ (G.cutEdges V₁).card := Finset.card_le_card hsub
      omega
    have hle_max := hV₁_max V₁' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA₁', hA₂'⟩)
    omega
  -- Property (2b): `v ∉ V₁` has at most `2` internal edges outside `V₁` (symmetric!).
  have hdeg2 : ∀ v ∉ V₁,
      (Finset.univ.filter fun e : E => v ∈ G.ends e ∧ ∀ w ∈ G.ends e, w ∉ V₁).card ≤ 2 := by
    intro v hv
    by_contra hgt; push Not at hgt
    let E_in := Finset.univ.filter fun e : E => v ∈ G.ends e ∧ ∀ w ∈ G.ends e, w ∉ V₁
    let E_cut := Finset.univ.filter fun e : E => v ∈ G.ends e ∧ e ∈ G.cutEdges V₁
    have hEin_eq : E_in = Finset.univ.filter fun e : E => v ∈ G.ends e ∧ e ∉ G.cutEdges V₁ := by
      ext e
      simp only [E_in, Finset.mem_filter, Finset.mem_univ, true_and, Multigraph.mem_cutEdges]
      constructor
      · rintro ⟨hv_e, hall⟩
        refine ⟨hv_e, fun ⟨u, w, he, hu, hw⟩ => ?_⟩
        exact hall u (he ▸ Sym2.mem_mk_left u w) hu
      · rintro ⟨hv_e, hncut⟩
        refine ⟨hv_e, fun w hw hw1 => ?_⟩
        obtain ⟨x, hx⟩ := G.ends_eq_otherEnd_any hv_e
        rw [hx, Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact hv hw1
        · exact hncut ⟨w, v, hx.trans Sym2.eq_swap, hw1, hv⟩
    have hcut_le1 : E_cut.card ≤ 1 := by
      have hsp := hdeg_split V₁ v
      rw [← hEin_eq] at hsp
      change E_cut.card + E_in.card = 4 at hsp
      have : 3 ≤ E_in.card := by change 2 < E_in.card at hgt; omega
      omega
    let V₁' := insert v V₁
    have hA₂' : (H.induce ((V₁' : Set V)ᶜ)).IsAcyclic := by
      let f : H.induce ((V₁' : Set V)ᶜ) ↪g H.induce ((V₁ : Set V)ᶜ) :=
        { toFun := fun x => ⟨x.1, fun h => x.2 (Finset.mem_insert_of_mem h)⟩
          inj' := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
          map_rel_iff' := Iff.rfl }
      exact hA₂.embedding f
    have hA₁' : (H.induce (V₁' : Set V)).IsAcyclic := by
      rw [show (V₁' : Set V) = insert v (V₁ : Set V) from Finset.coe_insert v V₁]
      refine isAcyclic_insert_le_one hA₁ v fun a ha b hb hva hvb => ?_
      have hvb_ne : v ≠ b := H.ne_of_adj hvb
      obtain ⟨e₁, he₁⟩ := hva
      obtain ⟨e₂, he₂⟩ := hvb
      have h1 : e₁ ∈ E_cut := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁ ▸ Sym2.mem_mk_left _ _,
        (G.mem_cutEdges V₁ e₁).mpr ⟨a, v, he₁.trans Sym2.eq_swap, ha, hv⟩⟩
      have h2 : e₂ ∈ E_cut := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₂ ▸ Sym2.mem_mk_left _ _,
        (G.mem_cutEdges V₁ e₂).mpr ⟨b, v, he₂.trans Sym2.eq_swap, hb, hv⟩⟩
      have he12 : e₁ = e₂ := Finset.card_le_one.mp hcut_le1 e₁ h1 e₂ h2
      have hsym : s(v, a) = s(v, b) := he₁.symm.trans (he12 ▸ he₂)
      rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h hvb_ne
    have hcut_gt : (G.cutEdges V₁).card < (G.cutEdges V₁').card := by
      have hcut_eq : G.cutEdges V₁' = (G.cutEdges V₁ \ E_cut) ∪ E_in := by
        ext e
        simp only [Finset.mem_union, Finset.mem_sdiff, Multigraph.mem_cutEdges, E_cut, E_in,
          Finset.mem_filter, Finset.mem_univ, true_and, V₁', Finset.mem_insert]
        constructor
        · rintro ⟨a, b, hab, ha_ins, hnb⟩
          have hbv : b ≠ v := fun h => hnb (Or.inl h)
          have hb1 : b ∉ V₁ := fun h => hnb (Or.inr h)
          rcases ha_ins with rfl | ha1
          · right
            refine ⟨hab ▸ Sym2.mem_mk_left _ _, fun w hw => ?_⟩
            rw [hab, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
          · left
            refine ⟨⟨a, b, hab, ha1, hb1⟩, fun ⟨hv_e, _⟩ => ?_⟩
            rw [hab, Sym2.mem_iff] at hv_e
            rcases hv_e with h | h
            · exact hv (h ▸ ha1)
            · exact hbv h.symm
        · rintro (⟨⟨a, b, hab, ha1, hb1⟩, hnot⟩ | ⟨hv_e, hall⟩)
          · have hbv : b ≠ v := fun h => hnot ⟨h ▸ (hab ▸ Sym2.mem_mk_right _ _), ⟨a, b, hab, ha1, hb1⟩⟩
            exact ⟨a, b, hab, Or.inr ha1, fun h => by rcases h with rfl | h; exact hbv rfl; exact hb1 h⟩
          · obtain ⟨w, hw_ends⟩ := G.ends_eq_otherEnd_any hv_e
            have hwv : w ≠ v := fun h => hloop e (hw_ends ▸ h ▸ Sym2.mk_isDiag_iff.mpr rfl)
            have hw1 : w ∉ V₁ := hall w (hw_ends ▸ Sym2.mem_mk_right _ _)
            exact ⟨v, w, hw_ends, Or.inl rfl, fun h => by rcases h with rfl | h; exact hwv rfl; exact hw1 h⟩
      have hdisj : Disjoint (G.cutEdges V₁ \ E_cut) E_in := by
        rw [Finset.disjoint_left]; intro e h1 h2
        rw [hEin_eq] at h2
        exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_sdiff.mp h1).1
      have hsub : E_cut ⊆ G.cutEdges V₁ := fun e he => (Finset.mem_filter.mp he).2.2
      rw [hcut_eq, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
      have : 3 ≤ E_in.card := by change 2 < E_in.card at hgt; omega
      have hle_c : E_cut.card ≤ (G.cutEdges V₁).card := Finset.card_le_card hsub
      omega
    have hle_max := hV₁_max V₁' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA₁', hA₂'⟩)
    omega
  -- Property (3): `G_cut` is connected!
  have hcut_conn : ((G.restrictEdges (G.cutEdges V₁)).toSimpleGraph (fun e => hloop e.1)).Connected := by
    let Gc := (G.restrictEdges (G.cutEdges V₁)).toSimpleGraph (fun e => hloop e.1)
    by_contra hnc
    obtain ⟨v₀⟩ := hconn.nonempty
    let K₀ := Gc.connectedComponentMk v₀
    let W₁ : Finset V := Finset.univ.filter fun v => Gc.connectedComponentMk v = K₀
    have hv₀W : v₀ ∈ W₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hex_out : ∃ w : V, w ∉ W₁ := by
      by_contra h; push Not at h; apply hnc
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      exact ⟨v₀, fun w => SimpleGraph.ConnectedComponent.eq.mp (Finset.mem_filter.mp (h w)).2.symm⟩
    obtain ⟨w₀, hw₀W⟩ := hex_out
    have hno_cut_between : ∀ a ∈ W₁, ∀ b ∉ W₁, ∀ e ∈ G.cutEdges V₁, G.ends e ≠ s(a, b) := by
      intro a ha b hb e he hends
      have hadj : Gc.Adj a b := ⟨⟨e, he⟩, hends⟩
      have hEq : Gc.connectedComponentMk b = Gc.connectedComponentMk a :=
        SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable
      exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.trans (Finset.mem_filter.mp ha).2⟩)
    -- Flip `V₁` on `W₁ᶜ`!
    let V₁' : Finset V := (V₁ ∩ W₁) ∪ ((Finset.univ \ V₁) \ W₁)
    have hV₁'_mem : ∀ x, x ∈ V₁' ↔ (x ∈ V₁ ∧ x ∈ W₁) ∨ (x ∉ V₁ ∧ x ∉ W₁) := by
      intro x; simp [V₁']
    have hA₁' : (H.induce (V₁' : Set V)).IsAcyclic := by
      have hset : (V₁' : Set V) = ((V₁ ∩ W₁ : Finset V) : Set V) ∪ (((Finset.univ \ V₁) \ W₁ : Finset V) : Set V) := by
        ext x; simp [V₁']
      rw [hset]
      refine isAcyclic_union_of_no_cross ?_ ?_ ?_
      · let f : H.induce ((V₁ ∩ W₁ : Finset V) : Set V) ↪g H.induce (V₁ : Set V) :=
          { toFun := fun x => ⟨x.1, (Finset.mem_inter.mp x.2).1⟩
            inj' := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
            map_rel_iff' := Iff.rfl }
        exact hA₁.embedding f
      · let f : H.induce (((Finset.univ \ V₁) \ W₁ : Finset V) : Set V) ↪g H.induce ((V₁ : Set V)ᶜ) :=
          { toFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp x.2).1).2⟩
            inj' := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
            map_rel_iff' := Iff.rfl }
        exact hA₂.embedding f
      · intro a ha b hb hab
        obtain ⟨e, he⟩ := hab
        have ha1 : a ∈ V₁ := (Finset.mem_inter.mp ha).1
        have haW : a ∈ W₁ := (Finset.mem_inter.mp ha).2
        have hb1 : b ∉ V₁ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).2
        have hbW : b ∉ W₁ := (Finset.mem_sdiff.mp hb).2
        exact hno_cut_between a haW b hbW e ((G.mem_cutEdges V₁ e).mpr ⟨a, b, he, ha1, hb1⟩) he
    have hA₂' : (H.induce ((V₁' : Set V)ᶜ)).IsAcyclic := by
      have hset : ((V₁' : Set V)ᶜ) = ((V₁ \ W₁ : Finset V) : Set V) ∪ ((W₁ \ V₁ : Finset V) : Set V) := by
        ext x; simp only [Set.mem_compl_iff, Finset.mem_coe, hV₁'_mem, Set.mem_union,
          Finset.mem_sdiff]; tauto
      rw [hset]
      refine isAcyclic_union_of_no_cross ?_ ?_ ?_
      · let f : H.induce ((V₁ \ W₁ : Finset V) : Set V) ↪g H.induce (V₁ : Set V) :=
          { toFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩
            inj' := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
            map_rel_iff' := Iff.rfl }
        exact hA₁.embedding f
      · let f : H.induce ((W₁ \ V₁ : Finset V) : Set V) ↪g H.induce ((V₁ : Set V)ᶜ) :=
          { toFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
            inj' := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
            map_rel_iff' := Iff.rfl }
        exact hA₂.embedding f
      · intro a ha b hb hab
        obtain ⟨e, he⟩ := hab
        have ha1 : a ∈ V₁ := (Finset.mem_sdiff.mp ha).1
        have haW : a ∉ W₁ := (Finset.mem_sdiff.mp ha).2
        have hbW : b ∈ W₁ := (Finset.mem_sdiff.mp hb).1
        have hb1 : b ∉ V₁ := (Finset.mem_sdiff.mp hb).2
        exact hno_cut_between b hbW a haW e ((G.mem_cutEdges V₁ e).mpr ⟨a, b, he, ha1, hb1⟩)
          (he.trans Sym2.eq_swap)
    have hsub_cut : G.cutEdges V₁ ⊆ G.cutEdges V₁' := by
      intro e he
      obtain ⟨a, b, hab, ha1, hb1⟩ := (G.mem_cutEdges V₁ e).mp he
      by_cases haW : a ∈ W₁ <;> by_cases hbW : b ∈ W₁
      · exact (G.mem_cutEdges V₁' e).mpr ⟨a, b, hab, (hV₁'_mem a).mpr (Or.inl ⟨ha1, haW⟩),
          fun h => by rcases (hV₁'_mem b).mp h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hb1 h1; exact h2 hbW⟩
      · exact absurd hab (hno_cut_between a haW b hbW e he)
      · exact absurd (hab.trans Sym2.eq_swap) (hno_cut_between b hbW a haW e he)
      · exact (G.mem_cutEdges V₁' e).mpr ⟨b, a, hab.trans Sym2.eq_swap,
          (hV₁'_mem b).mpr (Or.inr ⟨hb1, hbW⟩),
          fun h => by rcases (hV₁'_mem a).mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact haW h2; exact h1 ha1⟩
    -- Since `H` is connected, there is an edge between `W₁` and `W₁ᶜ`, which is in `cutEdges V₁' \ cutEdges V₁`!
    obtain ⟨p⟩ := hconn v₀ w₀
    have hex_cross : ∀ {x y : V} (q : H.Walk x y), x ∈ W₁ → y ∉ W₁ →
        ∃ a b, a ∈ W₁ ∧ b ∉ W₁ ∧ H.Adj a b := by
      intro x y q
      induction q with
      | nil => intro hx hy; exact absurd hx hy
      | @cons a b _ hab _ ih =>
        intro ha hc
        by_cases hb : b ∈ W₁
        · exact ih hb hc
        · exact ⟨a, b, ha, hb, hab⟩
    obtain ⟨a, b, haW, hbW, hab⟩ := hex_cross p hv₀W hw₀W
    obtain ⟨e_new, he_new⟩ := hab
    have hnot_old : e_new ∉ G.cutEdges V₁ := fun he => hno_cut_between a haW b hbW e_new he he_new
    have hin_new : e_new ∈ G.cutEdges V₁' := by
      by_cases ha1 : a ∈ V₁ <;> by_cases hb1 : b ∈ V₁
      · exact (G.mem_cutEdges V₁' e_new).mpr ⟨a, b, he_new, (hV₁'_mem a).mpr (Or.inl ⟨ha1, haW⟩),
          fun h => by rcases (hV₁'_mem b).mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hbW h2; exact h1 hb1⟩
      · exact absurd ((G.mem_cutEdges V₁ e_new).mpr ⟨a, b, he_new, ha1, hb1⟩) hnot_old
      · exact absurd ((G.mem_cutEdges V₁ e_new).mpr ⟨b, a, he_new.trans Sym2.eq_swap, hb1, ha1⟩) hnot_old
      · exact (G.mem_cutEdges V₁' e_new).mpr ⟨b, a, he_new.trans Sym2.eq_swap,
          (hV₁'_mem b).mpr (Or.inr ⟨hb1, hbW⟩),
          fun h => by rcases (hV₁'_mem a).mp h with ⟨h1, _⟩ | ⟨_, h2⟩; exact ha1 h1; exact h2 haW⟩
    have hlt : (G.cutEdges V₁).card < (G.cutEdges V₁').card :=
      Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub_cut |>.mpr ⟨e_new, hin_new, hnot_old⟩)
    have hle_max := hV₁_max V₁' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA₁', hA₂'⟩)
    omega
  exact ⟨V₁, hA₁, hA₂, hdeg1, hdeg2, hcut_conn⟩

/-- **Kostochka's Lemma 2 (1996, p. 201):**
Given a `4`-regular loopless multigraph `G` and a cut `V₁` satisfying Lemma 1, `E` partitions
into two disjoint `2`-factors `F₁ ⊔ F₂ = univ` such that every vertex has internal degree at
most `1` in `F₁` and in `F₂` within its part (`V₁` or `V₁ᶜ`). -/
theorem lemma2_two_factors (G : Multigraph V E) (hloop : G.IsLoopless)
    (hreg : G.IsRegularOfDegree 4)
    (V₁ : Finset V)
    (hA₁ : ((G.toSimpleGraph hloop).induce (V₁ : Set V)).IsAcyclic)
    (hA₂ : ((G.toSimpleGraph hloop).induce ((V₁ : Set V)ᶜ)).IsAcyclic)
    (hdeg1 : ∀ v ∈ V₁, (Finset.univ.filter fun e : E => v ∈ G.ends e ∧ ∀ w ∈ G.ends e, w ∈ V₁).card ≤ 2)
    (hdeg2 : ∀ v ∉ V₁, (Finset.univ.filter fun e : E => v ∈ G.ends e ∧ ∀ w ∈ G.ends e, w ∉ V₁).card ≤ 2)
    (hcut_conn : ((G.restrictEdges (G.cutEdges V₁)).toSimpleGraph (fun e => hloop e.1)).Connected) :
    ∃ (F₁ F₂ : Finset E), Disjoint F₁ F₂ ∧ F₁ ∪ F₂ = Finset.univ ∧
      (∀ v : V, G.subDegree F₁ v = 2 ∧ G.subDegree F₂ v = 2) ∧
      (∀ v ∈ V₁, ∀ e₁ ∈ F₁, ∀ e₂ ∈ F₁, v ∈ G.ends e₁ → (∀ w ∈ G.ends e₁, w ∈ V₁) →
        v ∈ G.ends e₂ → (∀ w ∈ G.ends e₂, w ∈ V₁) → e₁ = e₂) ∧
      (∀ v ∉ V₁, ∀ e₁ ∈ F₂, ∀ e₂ ∈ F₂, v ∈ G.ends e₁ → (∀ w ∈ G.ends e₁, w ∉ V₁) →
        v ∈ G.ends e₂ → (∀ w ∈ G.ends e₂, w ∉ V₁) → e₁ = e₂) := by
  classical
  -- Step 1: Partition `Finset.univ` into `E_cut := G.cutEdges V₁`, `E_2cyc` (internal 2-cycles),
  -- and `E_path` (remaining simple internal edges).
  let E_cut : Finset E := G.cutEdges V₁
  let E_in : Finset E := Finset.univ \ E_cut
  have hEin_same : ∀ e ∈ E_in, (∀ w ∈ G.ends e, w ∈ V₁) ∨ (∀ w ∈ G.ends e, w ∉ V₁) := by
    intro e he
    have hnc : e ∉ E_cut := (Finset.mem_sdiff.mp he).2
    induction hends : G.ends e using Sym2.ind with
    | _ a b =>
      by_cases ha : a ∈ V₁ <;> by_cases hb : b ∈ V₁
      · left; intro w hw; rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
      · exact absurd ((G.mem_cutEdges V₁ e).mpr ⟨a, b, hends, ha, hb⟩) hnc
      · exact absurd ((G.mem_cutEdges V₁ e).mpr ⟨b, a, hends.trans Sym2.eq_swap, hb, ha⟩) hnc
      · right; intro w hw; rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
  have hEin_deg : ∀ v : V, (E_in.filter fun e => v ∈ G.ends e).card ≤ 2 := by
    intro v
    by_cases hv : v ∈ V₁
    · refine (Finset.card_le_card fun e he => ?_).trans (hdeg1 v hv)
      obtain ⟨he_in, hv_e⟩ := Finset.mem_filter.mp he
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_e, ?_⟩
      rcases hEin_same e he_in with h | h
      · exact h
      · exact absurd hv (h v hv_e)
    · refine (Finset.card_le_card fun e he => ?_).trans (hdeg2 v hv)
      obtain ⟨he_in, hv_e⟩ := Finset.mem_filter.mp he
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_e, ?_⟩
      rcases hEin_same e he_in with h | h
      · exact absurd (h v hv_e) hv
      · exact h
  let E_2cyc : Finset E := E_in.filter fun e => ∃ e' ∈ E_in, e' ≠ e ∧ G.ends e' = G.ends e
  let E_path : Finset E := E_in \ E_2cyc
  let E_rem : Finset E := Finset.univ \ E_2cyc
  -- Split `E_2cyc` cleanly into `A₁ ⊔ A₂`: for each `s : Sym2 V` hit by `E_2cyc`, there are EXACTLY 2 edges!
  have h2cyc_pair : ∀ e ∈ E_2cyc, ∃! e' : E, e' ∈ E_2cyc ∧ e' ≠ e ∧ G.ends e' = G.ends e := by
    intro e he
    obtain ⟨he_in, e', he'_in, hne, hends⟩ := Finset.mem_filter.mp he
    have he'_2cyc : e' ∈ E_2cyc :=
      Finset.mem_filter.mpr ⟨he'_in, e, he_in, hne.symm, hends.symm⟩
    refine ⟨e', ⟨he'_2cyc, hne, hends⟩, fun e'' ⟨he''_2cyc, hne'', hends''⟩ => ?_⟩
    by_contra hdiff
    obtain ⟨u, hu⟩ : ∃ u, u ∈ G.ends e := by
      induction h : G.ends e using Sym2.ind with | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
    have hsub : ({e, e', e''} : Finset E) ⊆ E_in.filter (fun f => u ∈ G.ends f) := by
      intro f hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨he_in, hu⟩
      · exact Finset.mem_filter.mpr ⟨he'_in, hends ▸ hu⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he''_2cyc).1, hends'' ▸ hu⟩
    have h3 : ({e, e', e''} : Finset E).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne.symm, hne''.symm]), Finset.card_pair (Ne.symm hdiff)]
    have := (Finset.card_le_card hsub).trans (hEin_deg u)
    omega
  -- Choose one canonical representative per `s ∈ E_2cyc.image G.ends`.
  let pairEnds : Finset (Sym2 V) := E_2cyc.image G.ends
  have hpick : ∀ s : Sym2 V, s ∈ pairEnds → ∃ e ∈ E_2cyc, G.ends e = s := fun s hs =>
    Finset.mem_image.mp hs
  let rep (s : Sym2 V) : Option E := if h : s ∈ pairEnds then some (hpick s h).choose else none
  let A₁ : Finset E := E_2cyc.filter fun e => rep (G.ends e) = some e
  let A₂ : Finset E := E_2cyc \ A₁
  have hA_disj : Disjoint A₁ A₂ := disjoint_sdiff_self_right
  have hA_union : A₁ ∪ A₂ = E_2cyc := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have h2cyc_deg : ∀ v : V,
      (A₁.filter fun e => v ∈ G.ends e).card = (A₂.filter fun e => v ∈ G.ends e).card ∧
      (A₁.filter fun e => v ∈ G.ends e).card ≤ 1 ∧
      ((A₁.filter fun e => v ∈ G.ends e).card = 1 →
        (E_path.filter fun e => v ∈ G.ends e).card = 0) := by
    intro v
    have hpair_at : ∀ e ∈ E_2cyc, v ∈ G.ends e →
        ∃ e' ∈ E_2cyc, e' ≠ e ∧ G.ends e' = G.ends e ∧
          ((e ∈ A₁ ∧ e' ∈ A₂) ∨ (e ∈ A₂ ∧ e' ∈ A₁)) := by
      intro e he _
      obtain ⟨e', ⟨he', hne, hends⟩, huniq⟩ := h2cyc_pair e he
      have hs : G.ends e ∈ pairEnds := Finset.mem_image.mpr ⟨e, he, rfl⟩
      set r := (hpick (G.ends e) hs).choose
      have hr_spec := (hpick (G.ends e) hs).choose_spec
      change r ∈ E_2cyc ∧ G.ends r = G.ends e at hr_spec
      have hr_eq : r = e ∨ r = e' := by
        by_cases hre : r = e
        · exact Or.inl hre
        · exact Or.inr (huniq r ⟨hr_spec.1, hre, hr_spec.2⟩)
      refine ⟨e', he', hne, hends, ?_⟩
      rcases hr_eq with hre | hre'
      · left
        have he1 : e ∈ A₁ := Finset.mem_filter.mpr ⟨he, by
          dsimp [rep]; rw [dite_eq_left_of_eq_true (eq_true hs)]; exact congrArg some hre⟩
        have he2 : e' ∉ A₁ := fun h => by
          have hrep := (Finset.mem_filter.mp h).2
          rw [hends] at hrep; dsimp [rep] at hrep
          rw [dite_eq_left_of_eq_true (eq_true hs)] at hrep
          change some r = some e' at hrep
          rw [hre] at hrep
          exact hne (Option.some.inj hrep).symm
        exact ⟨he1, Finset.mem_sdiff.mpr ⟨he', he2⟩⟩
      · right
        have he1' : e' ∈ A₁ := Finset.mem_filter.mpr ⟨he', by
          rw [hends]; dsimp [rep]; rw [dite_eq_left_of_eq_true (eq_true hs)]; exact congrArg some hre'⟩
        have he2' : e ∉ A₁ := fun h => by
          have hrep := (Finset.mem_filter.mp h).2
          dsimp [rep] at hrep
          rw [dite_eq_left_of_eq_true (eq_true hs)] at hrep
          change some r = some e at hrep
          rw [hre'] at hrep
          exact hne (Option.some.inj hrep)
        exact ⟨Finset.mem_sdiff.mpr ⟨he, he2'⟩, he1'⟩
    by_cases hex : ∃ e ∈ E_2cyc, v ∈ G.ends e
    · obtain ⟨e, he, hv_e⟩ := hex
      obtain ⟨e', he', hne, hends, hsplit⟩ := hpair_at e he hv_e
      -- `{e, e'}` are ALL edges of `E_in` incident to `v`!
      have hEin_eq : E_in.filter (fun f => v ∈ G.ends f) = {e, e'} := by
        have hsub : ({e, e'} : Finset E) ⊆ E_in.filter (fun f => v ∈ G.ends f) := by
          intro f hf
          simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, hv_e⟩
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he').1, hends ▸ hv_e⟩
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne.symm]; exact hEin_deg v)).symm
      have hEpath0 : (E_path.filter fun f => v ∈ G.ends f).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro f hf
        obtain ⟨hf_path, hv_f⟩ := Finset.mem_filter.mp hf
        have hf_in : f ∈ E_in.filter (fun g => v ∈ G.ends g) :=
          Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hf_path).1, hv_f⟩
        rw [hEin_eq, Finset.mem_insert, Finset.mem_singleton] at hf_in
        rcases hf_in with rfl | rfl
        · exact (Finset.mem_sdiff.mp hf_path).2 he
        · exact (Finset.mem_sdiff.mp hf_path).2 he'
      rcases hsplit with ⟨heA1, he'A2⟩ | ⟨heA2, he'A1⟩
      · have hA1_eq : A₁.filter (fun f => v ∈ G.ends f) = {e} := by
          ext f; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hf1, hvf⟩
            have hf_in : f ∈ E_in.filter (fun g => v ∈ G.ends g) :=
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.filter_subset _ _ hf1)).1, hvf⟩
            rw [hEin_eq, Finset.mem_insert, Finset.mem_singleton] at hf_in
            rcases hf_in with rfl | rfl; rfl
            exact absurd hf1 (Finset.disjoint_left.mp hA_disj.symm he'A2)
          · rintro rfl; exact ⟨heA1, hv_e⟩
        have hA2_eq : A₂.filter (fun f => v ∈ G.ends f) = {e'} := by
          ext f; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hf2, hvf⟩
            have hf_in : f ∈ E_in.filter (fun g => v ∈ G.ends g) :=
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.sdiff_subset hf2)).1, hvf⟩
            rw [hEin_eq, Finset.mem_insert, Finset.mem_singleton] at hf_in
            rcases hf_in with rfl | rfl
            · exact absurd hf2 (Finset.disjoint_left.mp hA_disj heA1)
            · rfl
          · rintro rfl; exact ⟨he'A2, hends ▸ hv_e⟩
        rw [hA1_eq, hA2_eq, Finset.card_singleton, Finset.card_singleton]
        exact ⟨rfl, le_rfl, fun _ => hEpath0⟩
      · have hA1_eq : A₁.filter (fun f => v ∈ G.ends f) = {e'} := by
          ext f; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hf1, hvf⟩
            have hf_in : f ∈ E_in.filter (fun g => v ∈ G.ends g) :=
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.filter_subset _ _ hf1)).1, hvf⟩
            rw [hEin_eq, Finset.mem_insert, Finset.mem_singleton] at hf_in
            rcases hf_in with rfl | rfl
            · exact absurd hf1 (Finset.disjoint_left.mp hA_disj.symm heA2)
            · rfl
          · rintro rfl; exact ⟨he'A1, hends ▸ hv_e⟩
        have hA2_eq : A₂.filter (fun f => v ∈ G.ends f) = {e} := by
          ext f; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hf2, hvf⟩
            have hf_in : f ∈ E_in.filter (fun g => v ∈ G.ends g) :=
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.sdiff_subset hf2)).1, hvf⟩
            rw [hEin_eq, Finset.mem_insert, Finset.mem_singleton] at hf_in
            rcases hf_in with rfl | rfl; rfl
            exact absurd hf2 (Finset.disjoint_left.mp hA_disj he'A1)
          · rintro rfl; exact ⟨heA2, hv_e⟩
        rw [hA1_eq, hA2_eq, Finset.card_singleton, Finset.card_singleton]
        exact ⟨rfl, le_rfl, fun _ => hEpath0⟩
    · push Not at hex
      have h1 : A₁.filter (fun f => v ∈ G.ends f) = ∅ := by
        ext f; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hf, hvf⟩; exact hex f (Finset.filter_subset _ _ hf) hvf
      have h2 : A₂.filter (fun f => v ∈ G.ends f) = ∅ := by
        ext f; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hf, hvf⟩; exact hex f (Finset.sdiff_subset hf) hvf
      rw [h1, h2, Finset.card_empty]
      exact ⟨rfl, Nat.zero_le 1, fun h => by omega⟩
  -- Step 2: Detach degree-2 vertices of `E_path` into `Sum.inr` on `V ⊕ Mid`!
  let degP (v : V) : ℕ := (E_path.filter fun e => v ∈ G.ends e).card
  let Mid : Finset V := Finset.univ.filter fun v => degP v = 2
  let mapVert (e : E) (v : V) : V ⊕ {u : V // u ∈ Mid} :=
    if e ∈ E_path then
      if hv : v ∈ Mid then Sum.inr ⟨v, hv⟩ else Sum.inl v
    else Sum.inl v
  let G_aux : Multigraph (V ⊕ {u : V // u ∈ Mid}) {e : E // e ∈ E_rem} :=
    { ends := fun e => (G.ends e.1).map (mapVert e.1) }
  have haux_loopless : G_aux.IsLoopless := by
    intro e
    have hmap_inj : Function.Injective (mapVert e.1) := by
      intro a b hab
      dsimp only [mapVert] at hab
      split_ifs at hab <;> first | exact congrArg Subtype.val (Sum.inr.inj hab) | exact Sum.inl.inj hab
    intro hdiag
    induction he : G.ends e.1 using Sym2.ind with
    | _ a b =>
      change ((G.ends e.1).map (mapVert e.1)).IsDiag at hdiag
      rw [he] at hdiag
      change (s(mapVert e.1 a, mapVert e.1 b)).IsDiag at hdiag
      rw [Sym2.mk_isDiag_iff] at hdiag
      exact hloop e.1 (he ▸ hmap_inj hdiag ▸ Sym2.mk_isDiag_iff.mpr rfl)
  -- Helper: incidence in `G_aux`!
  have haux_mem_inl : ∀ (v : V) (e : {e : E // e ∈ E_rem}),
      Sum.inl v ∈ G_aux.ends e ↔ v ∈ G.ends e.1 ∧ (e.1 ∈ E_cut ∨ v ∉ Mid) := by
    intro v e
    have he_split : e.1 ∈ E_cut ∨ e.1 ∈ E_path := by
      have hnot2 : e.1 ∉ E_2cyc := (Finset.mem_sdiff.mp e.2).2
      by_cases hc : e.1 ∈ E_cut
      · exact Or.inl hc
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩, hnot2⟩)
    have hdisj_cp : ¬ (e.1 ∈ E_cut ∧ e.1 ∈ E_path) := fun ⟨h1, h2⟩ =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 h1
    change Sum.inl v ∈ (G.ends e.1).map (mapVert e.1) ↔ _
    rw [Sym2.mem_map]
    constructor
    · rintro ⟨w, hw, heq⟩
      dsimp only [mapVert] at heq
      by_cases hp : e.1 ∈ E_path
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hp)] at heq
        by_cases hwM : w ∈ Mid
        · rw [dite_eq_left_of_eq_true (eq_true hwM)] at heq; cases heq
        · rw [dite_eq_right_of_eq_false (eq_false hwM)] at heq
          have := Sum.inl.inj heq; subst this
          exact ⟨hw, Or.inr hwM⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)] at heq
        have := Sum.inl.inj heq; subst this
        exact ⟨hw, Or.inl (he_split.resolve_right hp)⟩
    · rintro ⟨hv, hco⟩
      refine ⟨v, hv, ?_⟩
      dsimp only [mapVert]
      rcases hco with hc | hvM
      · have hnp : e.1 ∉ E_path := fun hp => hdisj_cp ⟨hc, hp⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnp)]
      · by_cases hp : e.1 ∈ E_path
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), dite_eq_right_of_eq_false (eq_false hvM)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
  have haux_mem_inr : ∀ (u : {u : V // u ∈ Mid}) (e : {e : E // e ∈ E_rem}),
      Sum.inr u ∈ G_aux.ends e ↔ u.1 ∈ G.ends e.1 ∧ e.1 ∈ E_path := by
    intro u e
    change Sum.inr u ∈ (G.ends e.1).map (mapVert e.1) ↔ _
    rw [Sym2.mem_map]
    constructor
    · rintro ⟨w, hw, heq⟩
      dsimp only [mapVert] at heq
      by_cases hp : e.1 ∈ E_path
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hp)] at heq
        by_cases hwM : w ∈ Mid
        · rw [dite_eq_left_of_eq_true (eq_true hwM)] at heq
          have : (⟨w, hwM⟩ : {u : V // u ∈ Mid}) = u := Sum.inr.inj heq
          have hwu : w = u.1 := congrArg Subtype.val this
          exact ⟨hwu ▸ hw, hp⟩
        · rw [dite_eq_right_of_eq_false (eq_false hwM)] at heq; cases heq
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)] at heq; cases heq
    · rintro ⟨hu, hp⟩
      refine ⟨u.1, hu, ?_⟩
      dsimp only [mapVert]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hp), dite_eq_left_of_eq_true (eq_true u.2)]
  -- Check even loop-degrees of `G_aux`!
  have haux_even_deg : ∀ x : V ⊕ {u : V // u ∈ Mid}, Even (G_aux.loopDegree x) := by
    intro x
    rw [G_aux.loopDegree_eq_degree_of_isLoopless haux_loopless x, G_aux.degree_eq_card_filter x]
    cases x with
    | inr u =>
      have hcard : (Finset.univ.filter fun e : {e : E // e ∈ E_rem} => Sum.inr u ∈ G_aux.ends e).card =
          degP u.1 := by
        dsimp only [degP]
        refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro e he
          obtain ⟨hu, hp⟩ := (haux_mem_inr u e).mp (Finset.mem_filter.mp he).2
          exact Finset.mem_filter.mpr ⟨hp, hu⟩
        · intro e he
          obtain ⟨hp, hu⟩ := Finset.mem_filter.mp he
          have he_rem : e ∈ E_rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hp).2⟩
          exact ⟨⟨e, he_rem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (haux_mem_inr u ⟨e, he_rem⟩).mpr ⟨hu, hp⟩⟩, rfl⟩
      rw [hcard, (Finset.mem_filter.mp u.2).2]; exact ⟨1, rfl⟩
    | inl v =>
      -- Partition `G`'s 4 incident edges at `v` into `E_cut`, `E_path`, `E_2cyc`!
      let cCut := (E_cut.filter fun e => v ∈ G.ends e).card
      let cPath := degP v
      let c2c := (E_2cyc.filter fun e => v ∈ G.ends e).card
      have hsum4 : cCut + cPath + c2c = 4 := by
        have hdisj1 : Disjoint (E_cut.filter fun e => v ∈ G.ends e) (E_path.filter fun e => v ∈ G.ends e) := by
          rw [Finset.disjoint_left]; intro e h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1).2 (Finset.mem_filter.mp h1).1
        have hdisj2 : Disjoint ((E_cut.filter fun e => v ∈ G.ends e) ∪ (E_path.filter fun e => v ∈ G.ends e))
            (E_2cyc.filter fun e => v ∈ G.ends e) := by
          rw [Finset.disjoint_left]; intro e h1 h2
          have h2in := (Finset.mem_filter.mp h2).1
          rcases Finset.mem_union.mp h1 with h1' | h1'
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2in).1).2 (Finset.mem_filter.mp h1').1
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1').1).2 h2in
        have hunion : (E_cut.filter fun e => v ∈ G.ends e) ∪ (E_path.filter fun e => v ∈ G.ends e) ∪
            (E_2cyc.filter fun e => v ∈ G.ends e) = Finset.univ.filter fun e => v ∈ G.ends e := by
          ext e
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, E_path, E_in, Finset.mem_sdiff]
          tauto
        rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, hunion]
        have h4 := hreg v; rw [G.degree_eq_card_filter v] at h4; convert h4
      have hc2c_even : c2c = 0 ∨ c2c = 2 := by
        have h2d := h2cyc_deg v
        have hc2c_eq : c2c = (A₁.filter fun e => v ∈ G.ends e).card + (A₂.filter fun e => v ∈ G.ends e).card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hA_disj),
              ← Finset.filter_union, hA_union]
        omega
      by_cases hvM : v ∈ Mid
      · have hcard : (Finset.univ.filter fun e : {e : E // e ∈ E_rem} => Sum.inl v ∈ G_aux.ends e).card = cCut := by
          refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro e he
            obtain ⟨hv, hco⟩ := (haux_mem_inl v e).mp (Finset.mem_filter.mp he).2
            exact Finset.mem_filter.mpr ⟨hco.resolve_right (not_not.mpr hvM), hv⟩
          · intro e he
            obtain ⟨hcut, hv⟩ := Finset.mem_filter.mp he
            have he_rem : e ∈ E_rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
              fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hcut⟩
            exact ⟨⟨e, he_rem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (haux_mem_inl v ⟨e, he_rem⟩).mpr ⟨hv, Or.inl hcut⟩⟩, rfl⟩
        have hcP2 : cPath = 2 := (Finset.mem_filter.mp hvM).2
        rw [hcard]
        rcases hc2c_even with h0 | h2
        · refine ⟨1, ?_⟩; omega
        · refine ⟨0, ?_⟩; omega
      · have hcard : (Finset.univ.filter fun e : {e : E // e ∈ E_rem} => Sum.inl v ∈ G_aux.ends e).card =
            cCut + cPath := by
          have hdisj : Disjoint (E_cut.filter fun e => v ∈ G.ends e) (E_path.filter fun e => v ∈ G.ends e) := by
            rw [Finset.disjoint_left]; intro e h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1).2 (Finset.mem_filter.mp h1).1
          rw [← Finset.card_union_of_disjoint hdisj]
          refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro e he
            obtain ⟨hv, _⟩ := (haux_mem_inl v e).mp (Finset.mem_filter.mp he).2
            by_cases hc : e.1 ∈ E_cut
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, hv⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩, (Finset.mem_sdiff.mp e.2).2⟩, hv⟩)
          · intro e he
            rcases Finset.mem_union.mp he with he | he
            · obtain ⟨hc, hv⟩ := Finset.mem_filter.mp he
              have he_rem : e ∈ E_rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hc⟩
              exact ⟨⟨e, he_rem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (haux_mem_inl v ⟨e, he_rem⟩).mpr ⟨hv, Or.inl hc⟩⟩, rfl⟩
            · obtain ⟨hp, hv⟩ := Finset.mem_filter.mp he
              have he_rem : e ∈ E_rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hp).2⟩
              exact ⟨⟨e, he_rem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (haux_mem_inl v ⟨e, he_rem⟩).mpr ⟨hv, Or.inr hvM⟩⟩, rfl⟩
        rw [hcard]
        rcases hc2c_even with h0 | h2
        · refine ⟨2, ?_⟩; omega
        · refine ⟨1, ?_⟩; omega
  -- Check `Even (Fintype.card {e : E // e ∈ E_rem})`!
  have haux_even_edges : Even (Fintype.card {e : E // e ∈ E_rem}) := by
    have hcard_E_even : Even (Fintype.card E) := by
      have hhs := G.sum_degree hloop
      have hsum4 : ∑ v : V, G.degree v = 4 * Fintype.card V := by
        rw [Finset.sum_congr rfl fun v _ => hreg v, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      rw [hsum4] at hhs
      exact ⟨Fintype.card V, by omega⟩
    have hcard_2c_even : Even E_2cyc.card := by
      have hbij : A₁.card = A₂.card := by
        have htwin : ∀ e ∈ A₁, ∃ e' ∈ A₂, G.ends e' = G.ends e := by
          intro e he
          have he2 : e ∈ E_2cyc := Finset.filter_subset _ _ he
          obtain ⟨e', ⟨he'2, hne, hends⟩, _⟩ := h2cyc_pair e he2
          have he'n1 : e' ∉ A₁ := fun h => by
            have h1 := (Finset.mem_filter.mp he).2
            have h2 := (Finset.mem_filter.mp h).2
            rw [hends, h1] at h2
            exact hne (Option.some.inj h2).symm
          exact ⟨e', Finset.mem_sdiff.mpr ⟨he'2, he'n1⟩, hends⟩
        refine Finset.card_bij (fun e he => (htwin e he).choose)
          (fun e he => (htwin e he).choose_spec.1) ?_ ?_
        · intro e₁ h1 e₂ h2 heq
          have he12_ends : G.ends e₁ = G.ends e₂ :=
            (htwin e₁ h1).choose_spec.2.symm.trans (heq ▸ (htwin e₂ h2).choose_spec.2)
          have hrep1 := (Finset.mem_filter.mp h1).2
          have hrep2 := (Finset.mem_filter.mp h2).2
          rw [← he12_ends, hrep1] at hrep2
          exact Option.some.inj hrep2
        · intro e' he'
          have he'2 : e' ∈ E_2cyc := Finset.sdiff_subset he'
          obtain ⟨e, ⟨he2, hne, hends⟩, huniq⟩ := h2cyc_pair e' he'2
          have hs : G.ends e' ∈ pairEnds := Finset.mem_image.mpr ⟨e', he'2, rfl⟩
          have hr_spec := (hpick (G.ends e') hs).choose_spec
          have hr_ne : (hpick (G.ends e') hs).choose ≠ e' := fun h =>
            (Finset.mem_sdiff.mp he').2 (Finset.mem_filter.mpr ⟨he'2, by
              dsimp [rep]; rw [dite_eq_left_of_eq_true (eq_true hs), h]⟩)
          have hr_eq : (hpick (G.ends e') hs).choose = e := huniq _ ⟨hr_spec.1, hr_ne, hr_spec.2⟩
          have heA1 : e ∈ A₁ := Finset.mem_filter.mpr ⟨he2, by
            rw [hends]; dsimp [rep]; rw [dite_eq_left_of_eq_true (eq_true hs), hr_eq]⟩
          refine ⟨e, heA1, ?_⟩
          have hspec := (htwin e heA1).choose_spec
          have hne_ch : (htwin e heA1).choose ≠ e := fun h =>
            (Finset.mem_sdiff.mp hspec.1).2 (h.symm ▸ heA1)
          exact (h2cyc_pair e he2).choose_spec.2 _ ⟨Finset.sdiff_subset hspec.1, hne_ch, hspec.2⟩ |>.trans
            ((h2cyc_pair e he2).choose_spec.2 e' ⟨he'2, hne.symm, hends.symm⟩).symm
      rw [← hA_union, Finset.card_union_of_disjoint hA_disj, hbij]
      exact ⟨A₂.card, by omega⟩
    rw [Fintype.card_coe]
    have hsub : E_2cyc ⊆ Finset.univ := Finset.subset_univ _
    have hdiff : E_rem.card = Fintype.card E - E_2cyc.card := by
      dsimp only [E_rem]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_univ]
    obtain ⟨a, ha⟩ := hcard_E_even
    obtain ⟨b, hb⟩ := hcard_2c_even
    have hle : E_2cyc.card ≤ Fintype.card E := by
      have := Finset.card_le_card hsub; rwa [Finset.card_univ] at this
    refine ⟨a - b, ?_⟩
    omega
  -- Check connectedness of `G_aux.underlyingSimpleGraph`!
  have haux_conn : ∀ (x y : V ⊕ {u : V // u ∈ Mid}), G_aux.underlyingSimpleGraph.Reachable x y := by
    -- First, all `Sum.inl v` are mutually reachable via `E_cut`!
    have hinl_reach : ∀ a b : V, G_aux.underlyingSimpleGraph.Reachable (Sum.inl a) (Sum.inl b) := by
      intro a b
      obtain ⟨p⟩ := hcut_conn a b
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v w huv _ ih =>
        have huv_ne : u ≠ v := ((G.restrictEdges E_cut).toSimpleGraph (fun f => hloop f.1)).ne_of_adj huv
        obtain ⟨⟨e, he_cut⟩, hends⟩ := huv
        change G.ends e = s(u, v) at hends
        have he_rem : e ∈ E_rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 he_cut⟩
        have hadj : G_aux.underlyingSimpleGraph.Adj (Sum.inl u) (Sum.inl v) := by
          refine ⟨fun h => huv_ne (Sum.inl.inj h), ⟨e, he_rem⟩, ?_⟩
          change (G.ends e).map (mapVert e) = s(Sum.inl u, Sum.inl v)
          have hnp : e ∉ E_path := fun hp => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).2 he_cut
          rw [hends]
          change s(mapVert e u, mapVert e v) = s(Sum.inl u, Sum.inl v)
          simp [mapVert, hnp]
        exact hadj.reachable.trans ih
    -- Second, every `Sum.inr u` (`u ∈ Mid`) reaches some `Sum.inl w` along a simple path in `E_path`!
    have hinr_to_inl : ∀ u : {u : V // u ∈ Mid}, ∃ w : V,
        G_aux.underlyingSimpleGraph.Reachable (Sum.inr u) (Sum.inl w) := by
      intro u
      -- Take a maximal simple path in `E_path` starting at `u.1`: its endpoint `w` has `degP w = 1`, so `w ∉ Mid`!
      let HP : SimpleGraph V := (G.restrictEdges E_path).toSimpleGraph (fun e => hloop e.1)
      have hHP_adj : ∀ a b, HP.Adj a b ↔ ∃ e ∈ E_path, G.ends e = s(a, b) := fun a b =>
        ⟨fun ⟨⟨e, he⟩, h⟩ => ⟨e, he, h⟩, fun ⟨e, he, h⟩ => ⟨⟨e, he⟩, h⟩⟩
      have hHP_acyc : HP.IsAcyclic := by
        intro v c hc
        -- Every edge of `HP` stays inside `V₁` or inside `V₁ᶜ`, so `c` contradicts `hA₁` or `hA₂`!
        let H := G.toSimpleGraph hloop
        have hHP_le : HP ≤ H := fun a b ⟨⟨e, _⟩, he⟩ => ⟨e, he⟩
        have hstay : ∀ {a b : V} (p : HP.Walk a b), a ∈ V₁ ↔ b ∈ V₁ := by
          intro a b p
          induction p with
          | nil => rfl
          | @cons x y _ hxy _ ih =>
            obtain ⟨⟨e, heP⟩, hends⟩ := hxy
            rcases hEin_same e (Finset.mem_sdiff.mp heP).1 with h1 | h2
            · have hx := h1 x (hends ▸ Sym2.mem_mk_left x y)
              have hy := h1 y (hends ▸ Sym2.mem_mk_right x y)
              exact ⟨fun _ => ih.mp hy, fun _ => hx⟩
            · have hx := h2 x (hends ▸ Sym2.mem_mk_left x y)
              have hy := h2 y (hends ▸ Sym2.mem_mk_right x y)
              exact ⟨fun h => absurd h hx, fun h => absurd (ih.mpr h) hy⟩
        have hlift_H : ∀ {S : Set V}, (H.induce S).IsAcyclic → (∀ z ∈ c.support, z ∈ S) → False := by
          intro S hS hsub
          let cH : H.Walk v v := c.map (Hom.ofLE hHP_le)
          have hcH_mem : ∀ z ∈ cH.support, z ∈ S := by
            intro z hz; dsimp only [cH] at hz; rw [Walk.support_map, List.mem_map] at hz
            obtain ⟨x, hx, rfl⟩ := hz; exact hsub x hx
          let cS : (H.induce S).Walk ⟨v, hsub v (Walk.start_mem_support c)⟩
              ⟨v, hsub v (Walk.start_mem_support c)⟩ := cH.induce S hcH_mem
          have hmap_ind : ∀ {u₁ u₂ : V} (p : H.Walk u₁ u₂) (hp : ∀ x ∈ p.support, x ∈ S),
              (p.induce S hp).map (Embedding.induce (G := H) S).toHom = p := by
            intro u₁ u₂ p; induction p with
            | nil => intro _; rfl
            | @cons a b c hab q ih => intro hp; simp only [Walk.induce_cons, Walk.map_cons]; congr 1; exact ih fun x hx => hp x (by simp [hx])
          have hcH_cyc : cH.IsCycle := hc.map (f := Hom.ofLE hHP_le) Function.injective_id
          have hm : (cS.map (Embedding.induce (G := H) S).toHom).IsCycle :=
            (hmap_ind cH hcH_mem).symm ▸ hcH_cyc
          have hcS_cyc : cS.IsCycle := by
            rw [Walk.isCycle_def] at hm ⊢
            refine ⟨?_, ?_, ?_⟩
            · rw [Walk.isTrail_def] at hm ⊢; rw [Walk.edges_map] at hm; exact List.Nodup.of_map _ hm.1
            · intro hnil; exact hm.2.1 (by simp [hnil])
            · rw [Walk.support_map] at hm
              have htail : (List.map (⇑(Embedding.induce (G := H) S).toHom) cS.support).tail =
                  List.map (⇑(Embedding.induce (G := H) S).toHom) cS.support.tail := by
                cases cS.support <;> rfl
              rw [htail] at hm; exact List.Nodup.of_map _ hm.2.2
          exact hS cS hcS_cyc
        by_cases hv : v ∈ V₁
        · exact hlift_H hA₁ fun z hz => (hstay (c.takeUntil z hz)).mp hv
        · exact hlift_H hA₂ fun z hz h => hv ((hstay (c.takeUntil z hz)).mpr h)
      -- Look at the connected component of `u.1` in `HP`: it's a finite tree, so it has a vertex `w` of `HP.degree w ≤ 1`!
      let compP := HP.connectedComponentMk u.1
      have : Nonempty compP.supp := ⟨⟨u.1, rfl⟩⟩
      obtain ⟨w, hw_deg1⟩ := exists_leaf_of_isAcyclic (HP.induce compP.supp) (hHP_acyc.induce _)
      have hw_degHP : HP.degree w.1 = (HP.induce compP.supp).degree w := by
        rw [← HP.card_neighborFinset_eq_degree, ← (HP.induce compP.supp).card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun x hx => ⟨x, (SimpleGraph.ConnectedComponent.eq.mpr
            ((HP.mem_neighborFinset w.1 x).mp hx).symm.reachable).trans w.2⟩)
          (fun x hx => ((HP.induce compP.supp).mem_neighborFinset w _).mpr ((HP.mem_neighborFinset w.1 x).mp hx))
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun x hx => ⟨x.1, (HP.mem_neighborFinset w.1 x.1).mpr (((HP.induce compP.supp).mem_neighborFinset w x).mp hx),
            Subtype.ext rfl⟩)
      have hw_degP_eq : degP w.1 = HP.degree w.1 := by
        rw [← HP.card_neighborFinset_eq_degree]
        dsimp only [degP]
        refine Finset.card_bij (fun e he => (G.ends_eq_otherEnd_any (Finset.mem_filter.mp he).2).choose) ?_ ?_ ?_
        · intro e he
          have hspec := (G.ends_eq_otherEnd_any (Finset.mem_filter.mp he).2).choose_spec
          exact (HP.mem_neighborFinset _ _).mpr ((hHP_adj _ _).mpr ⟨e, (Finset.mem_filter.mp he).1, hspec⟩)
        · intro e₁ h1 e₂ h2 heq
          have hs1 := (G.ends_eq_otherEnd_any (Finset.mem_filter.mp h1).2).choose_spec
          have hs2 := (G.ends_eq_otherEnd_any (Finset.mem_filter.mp h2).2).choose_spec
          by_contra hne
          have h1in := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1
          have h2in := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1
          have h2not := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2
          exact h2not (Finset.mem_filter.mpr ⟨h1in, e₂, h2in, Ne.symm hne, hs2.trans (heq ▸ hs1.symm)⟩)
        · intro x hx
          obtain ⟨e, heP, hends⟩ := (hHP_adj w.1 x).mp ((HP.mem_neighborFinset w.1 x).mp hx)
          refine ⟨e, Finset.mem_filter.mpr ⟨heP, hends ▸ Sym2.mem_mk_left _ _⟩, ?_⟩
          have hs := (G.ends_eq_otherEnd_any (hends ▸ Sym2.mem_mk_left w.1 x)).choose_spec
          have hsym := hs.symm.trans hends
          rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h (HP.ne_of_adj ((HP.mem_neighborFinset w.1 x).mp hx))
      have hw_notM : w.1 ∉ Mid := fun h => by
        have h2 := (Finset.mem_filter.mp h).2
        omega
      -- Lift a walk in `HP` from `u.1` to `w.1` into `G_aux.underlyingSimpleGraph`!
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp w.2.symm
      have hlift_p : ∀ {a b : V} (q : HP.Walk a b),
          G_aux.underlyingSimpleGraph.Reachable
            (if ha : a ∈ Mid then Sum.inr ⟨a, ha⟩ else Sum.inl a)
            (if hb : b ∈ Mid then Sum.inr ⟨b, hb⟩ else Sum.inl b) := by
        intro a b q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy _ ih =>
          obtain ⟨e, heP, hends⟩ := (hHP_adj x y).mp hxy
          have he_rem : e ∈ E_rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp heP).2⟩
          have hadj : G_aux.underlyingSimpleGraph.Adj
              (if hx : x ∈ Mid then Sum.inr ⟨x, hx⟩ else Sum.inl x)
              (if hy : y ∈ Mid then Sum.inr ⟨y, hy⟩ else Sum.inl y) := by
            refine ⟨?_, ⟨e, he_rem⟩, ?_⟩
            · intro heq
              have hxy_ne : x ≠ y := HP.ne_of_adj hxy
              split_ifs at heq
              · exact hxy_ne (congrArg Subtype.val (Sum.inr.inj heq))
              · exact hxy_ne (Sum.inl.inj heq)
            · change (G.ends e).map (mapVert e) = _
              rw [hends]
              change s(mapVert e x, mapVert e y) = _
              simp [mapVert, heP]
          exact hadj.reachable.trans ih
      have hreach := hlift_p p
      rw [dite_eq_left_of_eq_true (eq_true u.2), dite_eq_right_of_eq_false (eq_false hw_notM)] at hreach
      exact ⟨w.1, hreach⟩
    intro x y
    cases x with
    | inl a =>
      cases y with
      | inl b => exact hinl_reach a b
      | inr v =>
        obtain ⟨w, hw⟩ := hinr_to_inl v
        exact (hinl_reach a w).trans hw.symm
    | inr u =>
      obtain ⟨w₁, hw₁⟩ := hinr_to_inl u
      cases y with
      | inl b => exact hw₁.trans (hinl_reach w₁ b)
      | inr v =>
        obtain ⟨w₂, hw₂⟩ := hinr_to_inl v
        exact hw₁.trans ((hinl_reach w₁ w₂).trans hw₂.symm)
  -- Step 3: Apply Petersen's balanced edge partition (`exists_balanced_edge_partition`) to `G_aux`!
  obtain ⟨B₁_sub, B₂_sub, hB_disj, hB_cov, hB_bal⟩ :=
    G_aux.exists_balanced_edge_partition haux_even_deg haux_even_edges
      (fun _ _ u _ v _ => haux_conn u v)
  let B₁ : Finset E := B₁_sub.image Subtype.val
  let B₂ : Finset E := B₂_sub.image Subtype.val
  have hB12_disj : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨e₂, he₂, heq⟩ := Finset.mem_image.mp h2
    exact Finset.disjoint_left.mp hB_disj he₁ (Subtype.ext heq ▸ he₂)
  have hB12_cov : B₁ ∪ B₂ = E_rem := by
    ext e
    simp only [B₁, B₂, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨⟨e', he'⟩, _, rfl⟩ | ⟨⟨e', he'⟩, _, rfl⟩) <;> exact he'
    · intro he
      have hmem : (⟨e, he⟩ : {e : E // e ∈ E_rem}) ∈ B₁_sub ∪ B₂_sub := by
        rw [hB_cov]; exact Finset.mem_univ _
      rcases Finset.mem_union.mp hmem with h | h
      · exact Or.inl ⟨⟨e, he⟩, h, rfl⟩
      · exact Or.inr ⟨⟨e, he⟩, h, rfl⟩
  let F₁ : Finset E := B₁ ∪ A₁
  let F₂ : Finset E := B₂ ∪ A₂
  have hdisj_BA : ∀ {X Y : Finset E}, X ⊆ E_rem → Y ⊆ E_2cyc → Disjoint X Y := by
    intro X Y hX hY
    rw [Finset.disjoint_left]; intro e heX heY
    exact (Finset.mem_sdiff.mp (hX heX)).2 (hY heY)
  have hB1_rem : B₁ ⊆ E_rem := fun e he => by
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he; exact e'.2
  have hB2_rem : B₂ ⊆ E_rem := fun e he => by
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he; exact e'.2
  have hA1_2c : A₁ ⊆ E_2cyc := Finset.filter_subset _ _
  have hA2_2c : A₂ ⊆ E_2cyc := Finset.sdiff_subset
  have hF_disj : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hB12_disj, hdisj_BA hB1_rem hA2_2c⟩, ⟨(hdisj_BA hB2_rem hA1_2c).symm, hA_disj⟩⟩
  have hF_cov : F₁ ∪ F₂ = Finset.univ := by
    have : F₁ ∪ F₂ = (B₁ ∪ B₂) ∪ (A₁ ∪ A₂) := by ext e; simp [F₁, F₂]; tauto
    rw [this, hB12_cov, hA_union]
    exact Finset.sdiff_union_of_subset (Finset.subset_univ _)
  -- Helper: connect `G_aux.subLoopDegree B_i_sub` to `G.subDegree`!
  have hbal_inl : ∀ v : V,
      (B₁.filter fun e => v ∈ G.ends e ∧ (e ∈ E_cut ∨ v ∉ Mid)).card =
      (B₂.filter fun e => v ∈ G.ends e ∧ (e ∈ E_cut ∨ v ∉ Mid)).card := by
    intro v
    have hb := hB_bal (Sum.inl v)
    rw [G_aux.subLoopDegree_eq_subDegree_of_isLoopless haux_loopless,
        G_aux.subLoopDegree_eq_subDegree_of_isLoopless haux_loopless] at hb
    have hEq : ∀ (S_sub : Finset {e : E // e ∈ E_rem}),
        G_aux.subDegree S_sub (Sum.inl v) =
        ((S_sub.image Subtype.val).filter fun e => v ∈ G.ends e ∧ (e ∈ E_cut ∨ v ∉ Mid)).card := by
      intro S_sub
      rw [G_aux.subDegree_eq_card_filter]
      refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro e he
        obtain ⟨heS, hv⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, heS, rfl⟩, (haux_mem_inl v e).mp hv⟩
      · intro e he
        obtain ⟨heImg, hv⟩ := Finset.mem_filter.mp he
        obtain ⟨e', he'S, rfl⟩ := Finset.mem_image.mp heImg
        exact ⟨e', Finset.mem_filter.mpr ⟨he'S, (haux_mem_inl v e').mpr hv⟩, rfl⟩
    rw [hEq B₁_sub, hEq B₂_sub] at hb
    exact hb
  have hbal_inr : ∀ (v : V) (hv : v ∈ Mid),
      (B₁.filter fun e => v ∈ G.ends e ∧ e ∈ E_path).card = 1 ∧
      (B₂.filter fun e => v ∈ G.ends e ∧ e ∈ E_path).card = 1 := by
    intro v hv
    have hb := hB_bal (Sum.inr ⟨v, hv⟩)
    rw [G_aux.subLoopDegree_eq_subDegree_of_isLoopless haux_loopless,
        G_aux.subLoopDegree_eq_subDegree_of_isLoopless haux_loopless] at hb
    have hEq : ∀ (S_sub : Finset {e : E // e ∈ E_rem}),
        G_aux.subDegree S_sub (Sum.inr ⟨v, hv⟩) =
        ((S_sub.image Subtype.val).filter fun e => v ∈ G.ends e ∧ e ∈ E_path).card := by
      intro S_sub
      rw [G_aux.subDegree_eq_card_filter]
      refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro e he
        obtain ⟨heS, hv'⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, heS, rfl⟩, (haux_mem_inr ⟨v, hv⟩ e).mp hv'⟩
      · intro e he
        obtain ⟨heImg, hv'⟩ := Finset.mem_filter.mp he
        obtain ⟨e', he'S, rfl⟩ := Finset.mem_image.mp heImg
        exact ⟨e', Finset.mem_filter.mpr ⟨he'S, (haux_mem_inr ⟨v, hv⟩ e').mpr hv'⟩, rfl⟩
    rw [hEq B₁_sub, hEq B₂_sub] at hb
    change (B₁.filter fun e => v ∈ G.ends e ∧ e ∈ E_path).card =
        (B₂.filter fun e => v ∈ G.ends e ∧ e ∈ E_path).card at hb
    have hsum : (B₁.filter fun e => v ∈ G.ends e ∧ e ∈ E_path).card +
        (B₂.filter fun e => v ∈ G.ends e ∧ e ∈ E_path).card = 2 := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hB12_disj),
          ← Finset.filter_union, hB12_cov]
      have heq : (E_rem.filter fun e => v ∈ G.ends e ∧ e ∈ E_path) = E_path.filter fun e => v ∈ G.ends e := by
        ext e; simp only [Finset.mem_filter, E_rem, E_path, E_in, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
      rw [heq]
      exact (Finset.mem_filter.mp hv).2
    omega
  -- Verify `deg_{F₁} = deg_{F₂} = 2` for every vertex `v`!
  have h2fac : ∀ v : V, G.subDegree F₁ v = 2 ∧ G.subDegree F₂ v = 2 := by
    intro v
    have htot : G.subDegree F₁ v + G.subDegree F₂ v = 4 := by
      rw [← G.subDegree_union_of_disjoint hF_disj, hF_cov, G.subDegree_univ, hreg v]
    have hB_eq : (B₁.filter fun e => v ∈ G.ends e).card = (B₂.filter fun e => v ∈ G.ends e).card := by
      by_cases hvM : v ∈ Mid
      · have hsplit : ∀ B : Finset E, B ⊆ E_rem →
            (B.filter fun e => v ∈ G.ends e).card =
            (B.filter fun e => v ∈ G.ends e ∧ (e ∈ E_cut ∨ v ∉ Mid)).card +
            (B.filter fun e => v ∈ G.ends e ∧ e ∈ E_path).card := by
          intro B hB
          have hd : Disjoint (B.filter fun e => v ∈ G.ends e ∧ (e ∈ E_cut ∨ v ∉ Mid))
              (B.filter fun e => v ∈ G.ends e ∧ e ∈ E_path) := by
            rw [Finset.disjoint_left]; intro e h1 h2
            rcases (Finset.mem_filter.mp h1).2.2 with hc | hnm
            · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).2.2).1).2 hc
            · exact hnm hvM
          rw [← Finset.card_union_of_disjoint hd]
          congr 1; ext e
          simp only [Finset.mem_union, Finset.mem_filter, hvM, not_true_eq_false, or_false]
          constructor
          · intro ⟨heB, hv⟩
            have hnot2 := (Finset.mem_sdiff.mp (hB heB)).2
            by_cases hc : e ∈ E_cut
            · exact Or.inl ⟨heB, hv, hc⟩
            · exact Or.inr ⟨heB, hv, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩, hnot2⟩⟩
          · rintro (⟨heB, hv, _⟩ | ⟨heB, hv, _⟩) <;> exact ⟨heB, hv⟩
        rw [hsplit B₁ hB1_rem, hsplit B₂ hB2_rem, hbal_inl v, (hbal_inr v hvM).1, (hbal_inr v hvM).2]
      · have h1 := hbal_inl v
        have hEq : ∀ B : Finset E,
            (B.filter fun e => v ∈ G.ends e ∧ (e ∈ E_cut ∨ v ∉ Mid)) = B.filter fun e => v ∈ G.ends e := by
          intro B; ext e; simp [hvM]
        rw [hEq B₁, hEq B₂] at h1; exact h1
    have hF1_eq : G.subDegree F₁ v = (B₁.filter fun e => v ∈ G.ends e).card +
        (A₁.filter fun e => v ∈ G.ends e).card := by
      rw [G.subDegree_eq_card_filter]
      dsimp only [F₁]
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (hdisj_BA hB1_rem hA1_2c))]
    have hF2_eq : G.subDegree F₂ v = (B₂.filter fun e => v ∈ G.ends e).card +
        (A₂.filter fun e => v ∈ G.ends e).card := by
      rw [G.subDegree_eq_card_filter]
      dsimp only [F₂]
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (hdisj_BA hB2_rem hA2_2c))]
    have hA_eq := (h2cyc_deg v).1
    omega
  -- Helper: internal degree in `F_i` at ANY vertex `v` is at most `1`!
  have hint_le1 : ∀ (v : V) (B A : Finset E),
      (B = B₁ ∧ A = A₁) ∨ (B = B₂ ∧ A = A₂) →
      ∀ e₁ ∈ B ∪ A, ∀ e₂ ∈ B ∪ A, v ∈ G.ends e₁ → e₁ ∈ E_in → v ∈ G.ends e₂ → e₂ ∈ E_in → e₁ = e₂ := by
    intro v B A hBA e₁ he₁ e₂ he₂ hv₁ hin₁ hv₂ hin₂
    have hB_rem : B ⊆ E_rem := by rcases hBA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hB1_rem; exact hB2_rem
    have hA_2c : A ⊆ E_2cyc := by rcases hBA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hA1_2c; exact hA2_2c
    have hA_card : (A.filter fun e => v ∈ G.ends e).card ≤ 1 := by
      have h2 := h2cyc_deg v
      rcases hBA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hA_zeroP : (A.filter fun e => v ∈ G.ends e).card = 1 → degP v = 0 := by
      have h2 := h2cyc_deg v
      change (A₁.filter fun e => v ∈ G.ends e).card = (A₂.filter fun e => v ∈ G.ends e).card ∧
        (A₁.filter fun e => v ∈ G.ends e).card ≤ 1 ∧
        ((A₁.filter fun e => v ∈ G.ends e).card = 1 → degP v = 0) at h2
      rcases hBA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h2.2.2
      · intro h; exact h2.2.2 (h2.1.trans h)
    have hB_card : (B.filter fun e => v ∈ G.ends e ∧ e ∈ E_path).card ≤ 1 := by
      by_cases hvM : v ∈ Mid
      · have hb := hbal_inr v hvM
        rcases hBA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · have hle : degP v ≤ 1 := by
          have h1 : degP v ≤ (E_in.filter fun e => v ∈ G.ends e).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
          have h2 := hEin_deg v
          have hne : degP v ≠ 2 := fun h => hvM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          omega
        refine (Finset.card_le_card fun e he => ?_).trans hle
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).2.2, (Finset.mem_filter.mp he).2.1⟩
    have hmem_case : ∀ e ∈ B ∪ A, v ∈ G.ends e → e ∈ E_in →
        (e ∈ B ∧ e ∈ E_path) ∨ e ∈ A := by
      intro e he _ hin
      rcases Finset.mem_union.mp he with heB | heA
      · exact Or.inl ⟨heB, Finset.mem_sdiff.mpr ⟨hin, (Finset.mem_sdiff.mp (hB_rem heB)).2⟩⟩
      · exact Or.inr heA
    rcases hmem_case e₁ he₁ hv₁ hin₁ with ⟨h1B, h1P⟩ | h1A <;>
      rcases hmem_case e₂ he₂ hv₂ hin₂ with ⟨h2B, h2P⟩ | h2A
    · exact Finset.card_le_one.mp hB_card e₁ (Finset.mem_filter.mpr ⟨h1B, hv₁, h1P⟩)
        e₂ (Finset.mem_filter.mpr ⟨h2B, hv₂, h2P⟩)
    · exfalso
      have h1 : 1 ≤ (A.filter fun e => v ∈ G.ends e).card :=
        Finset.card_pos.mpr ⟨e₂, Finset.mem_filter.mpr ⟨h2A, hv₂⟩⟩
      have h0 := hA_zeroP (by omega)
      have hpos : 1 ≤ degP v := Finset.card_pos.mpr ⟨e₁, Finset.mem_filter.mpr ⟨h1P, hv₁⟩⟩
      omega
    · exfalso
      have h1 : 1 ≤ (A.filter fun e => v ∈ G.ends e).card :=
        Finset.card_pos.mpr ⟨e₁, Finset.mem_filter.mpr ⟨h1A, hv₁⟩⟩
      have h0 := hA_zeroP (by omega)
      have hpos : 1 ≤ degP v := Finset.card_pos.mpr ⟨e₂, Finset.mem_filter.mpr ⟨h2P, hv₂⟩⟩
      omega
    · exact Finset.card_le_one.mp hA_card e₁ (Finset.mem_filter.mpr ⟨h1A, hv₁⟩)
        e₂ (Finset.mem_filter.mpr ⟨h2A, hv₂⟩)
  refine ⟨F₁, F₂, hF_disj, hF_cov, h2fac, ?_, ?_⟩
  · intro v _ e₁ he₁ e₂ he₂ hv₁ hW₁ hv₂ hW₂
    have hin : ∀ e, (∀ w ∈ G.ends e, w ∈ V₁) → e ∈ E_in := fun e h =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hc => by
        obtain ⟨a, b, hab, _, hb⟩ := (G.mem_cutEdges V₁ e).mp hc
        exact hb (h b (hab ▸ Sym2.mem_mk_right a b))⟩
    exact hint_le1 v B₁ A₁ (Or.inl ⟨rfl, rfl⟩) e₁ he₁ e₂ he₂ hv₁ (hin e₁ hW₁) hv₂ (hin e₂ hW₂)
  · intro v _ e₁ he₁ e₂ he₂ hv₁ hW₁ hv₂ hW₂
    have hin : ∀ e, (∀ w ∈ G.ends e, w ∉ V₁) → e ∈ E_in := fun e h =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hc => by
        obtain ⟨a, b, hab, ha, _⟩ := (G.mem_cutEdges V₁ e).mp hc
        exact h a (hab ▸ Sym2.mem_mk_left a b) ha⟩
    exact hint_le1 v B₂ A₂ (Or.inr ⟨rfl, rfl⟩) e₁ he₁ e₂ he₂ hv₁ (hin e₁ hW₁) hv₂ (hin e₂ hW₂)

end Lemma1And2

section Theorem1

universe u_v u_e

variable {V : Type u_v} {E : Type u_e} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Explicit `5`-total-coloring of `K₅` (any `4`-regular loopless multigraph whose underlying
simple graph is complete on `5` vertices has no parallel edges and is totally `5`-colorable). -/
theorem totalColorable_five_of_K5 (G : Multigraph V E) (hloop : G.IsLoopless)
    (hreg : G.IsRegularOfDegree 4)
    (htop : G.toSimpleGraph hloop = ⊤) (hcard5 : Fintype.card V = 5) :
    G.TotalColorable 5 := by
  classical
  -- First show `G` has no parallel edges (since every vertex already has 4 distinct neighbors).
  have hno_par : ∀ e₁ e₂ : E, e₁ ≠ e₂ → G.ends e₁ ≠ G.ends e₂ := by
    intro e₁ e₂ hne heq
    induction h1 : G.ends e₁ using Sym2.ind with
    | _ u v =>
      have h2 : G.ends e₂ = s(u, v) := heq.symm.trans h1
      let H := G.toSimpleGraph hloop
      have hH_deg : H.degree u = 4 := by
        rw [← H.card_neighborFinset_eq_degree]
        have hnb : H.neighborFinset u = Finset.univ.erase u := by
          ext w; simp only [H.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
          dsimp only [H]; rw [htop, top_adj]; exact ne_comm
        rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard5]
      -- Each of the 4 neighbors of `u` gives a distinct edge incident to `u`, plus `e₂` is a 5th!
      let inc := Finset.univ.filter fun e : E => u ∈ G.ends e
      have hinc4 : inc.card = 4 := by
        have := hreg u; rw [G.degree_eq_card_filter u] at this; convert this
      have hmap_card : (inc.image G.ends).card ≤ 3 := by
        have hsub : inc.image G.ends ⊆ (inc.erase e₂).image G.ends := by
          intro s hs
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
          by_cases he2 : e = e₂
          · subst he2
            exact Finset.mem_image.mpr ⟨e₁, Finset.mem_erase.mpr
              ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ Sym2.mem_mk_left u v⟩⟩,
              h1.trans h2.symm⟩
          · exact Finset.mem_image.mpr ⟨e, Finset.mem_erase.mpr ⟨he2, he⟩, rfl⟩
        have h1' := (Finset.card_le_card hsub).trans Finset.card_image_le
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2 ▸ Sym2.mem_mk_left u v⟩),
            hinc4] at h1'
        exact h1'
      have hge4 : 4 ≤ (inc.image G.ends).card := by
        rw [← hH_deg, ← H.card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_injOn (fun w => s(u, w)) ?_ ?_
        · intro w hw
          obtain ⟨e, he⟩ := (H.mem_neighborFinset u w).mp hw
          exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ Sym2.mem_mk_left u w⟩, he⟩
        · intro w₁ hw₁ w₂ hw₂ heq'
          rcases Sym2.eq_iff.mp heq' with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h (H.ne_of_adj ((H.mem_neighborFinset u w₂).mp hw₂))
      omega
  let e : V ≃ Fin 5 := Fintype.equivFinOfCardEq hcard5
  let fv : V → Fin 5 := fun v => ⟨(2 * (e v).val) % 5, Nat.mod_lt _ (by omega)⟩
  let fe_pair (u v : V) : Fin 5 := ⟨((e u).val + (e v).val) % 5, Nat.mod_lt _ (by omega)⟩
  have hsym : ∀ u v, fe_pair u v = fe_pair v u := fun u v => by simp [fe_pair, add_comm]
  let fe : E → Fin 5 := fun edge => Sym2.lift ⟨fe_pair, hsym⟩ (G.ends edge)
  refine ⟨fv, fe, ?_, ?_, ?_⟩
  · intro edge u v hends heq
    have huv : u ≠ v := fun h => hloop edge (hends ▸ h ▸ Sym2.mk_isDiag_iff.mpr rfl)
    have hval := congrArg Fin.val heq; dsimp only [fv] at hval
    have ha := (e u).isLt; have hb := (e v).isLt
    exact huv (e.injective (Fin.ext (by omega)))
  · intro e₁ e₂ hne ⟨v, hv₁, hv₂⟩ heq
    obtain ⟨u₁, h1⟩ := G.ends_eq_otherEnd_any hv₁
    obtain ⟨u₂, h2⟩ := G.ends_eq_otherEnd_any hv₂
    have hu12 : u₁ ≠ u₂ := fun h => hno_par e₁ e₂ hne (h1.trans (h ▸ h2.symm))
    have hval := congrArg Fin.val heq
    dsimp only [fe] at hval
    rw [h1, h2] at hval
    change ((e v).val + (e u₁).val) % 5 = ((e v).val + (e u₂).val) % 5 at hval
    have ha := (e v).isLt; have hb := (e u₁).isLt; have hc := (e u₂).isLt
    exact hu12 (e.injective (Fin.ext (by omega)))
  · intro v edge hv heq
    obtain ⟨u, h1⟩ := G.ends_eq_otherEnd_any hv
    have huv : v ≠ u := fun h => hloop edge (h1 ▸ h ▸ Sym2.mk_isDiag_iff.mpr rfl)
    have hval := congrArg Fin.val heq
    dsimp only [fv, fe] at hval
    rw [h1] at hval
    change (2 * (e v).val) % 5 = ((e v).val + (e u).val) % 5 at hval
    have ha := (e v).isLt; have hb := (e u).isLt
    exact huv (e.injective (Fin.ext (by omega)))

/-- In any loopless multigraph `F` with `Δ(F) ≤ 2` and `Δ(F(W₁)) ≤ 1`, the relation of being
connected by a `[W₁, W₁ᶜ]`-path in `F` has degree at most `1` (it is a matching on `W₁`). -/
lemma cutPath_endpoints_matching {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (F : Multigraph V E) (hloop : F.IsLoopless) (hdeg2 : F.MaxDegreeLE 2)
    (W₁ : Set V)
    (hW1 : ∀ v ∈ W₁, ∀ e₁ e₂ : E,
      v ∈ F.ends e₁ → (∀ w ∈ F.ends e₁, w ∈ W₁) →
      v ∈ F.ends e₂ → (∀ w ∈ F.ends e₂, w ∈ W₁) → e₁ = e₂)
    {u w₁ w₂ : V} {xs₁ xs₂ : List V}
    (h₁ : F.IsCutPath W₁ xs₁) (h₂ : F.IsCutPath W₁ xs₂)
    (hs₁ : xs₁[0]'(by have := h₁.len_ge; omega) = u)
    (hs₂ : xs₂[0]'(by have := h₂.len_ge; omega) = u)
    (he₁ : xs₁[xs₁.length - 1]'(by have := h₁.len_ge; omega) = w₁)
    (he₂ : xs₂[xs₂.length - 1]'(by have := h₂.len_ge; omega) = w₂) :
    w₁ = w₂ := by
  classical
  -- Prove by induction on `i` that `xs₁[i] = xs₂[i]` as long as `i < min xs₁.length xs₂.length`,
  -- and that `xs₁.length = xs₂.length`!
  have h1_len := h₁.len_ge; have h2_len := h₂.len_ge
  have h1_odd := h₁.len_odd; have h2_odd := h₂.len_odd
  -- Helper: given `x` with two distinct neighbors `y, z` in `F`, every neighbor of `x` in `F` is `y` or `z`.
  have hnb_pair : ∀ (x y z a : V), y ≠ z → F.Adj x y → F.Adj x z → F.Adj x a → a = y ∨ a = z := by
    intro x y z a hyz ⟨e1, h1⟩ ⟨e2, h2⟩ ⟨e3, h3⟩
    by_contra h
    push Not at h
    have hne12 : e1 ≠ e2 := fun heq => by
      have hs := h1.symm.trans (heq ▸ h2)
      rcases Sym2.eq_iff.mp hs with ⟨_, h'⟩ | ⟨_, h'⟩
      · exact hyz h'
      · exact hloop e1 (by rw [h1, h']; exact Sym2.mk_isDiag_iff.mpr rfl)
    have hne13 : e1 ≠ e3 := fun heq => by
      have hs := h1.symm.trans (heq ▸ h3)
      rcases Sym2.eq_iff.mp hs with ⟨_, h'⟩ | ⟨_, h'⟩
      · exact h.1 h'.symm
      · exact hloop e1 (by rw [h1, h']; exact Sym2.mk_isDiag_iff.mpr rfl)
    have hne23 : e2 ≠ e3 := fun heq => by
      have hs := h2.symm.trans (heq ▸ h3)
      rcases Sym2.eq_iff.mp hs with ⟨_, h'⟩ | ⟨_, h'⟩
      · exact h.2 h'.symm
      · exact hloop e2 (by rw [h2, h']; exact Sym2.mk_isDiag_iff.mpr rfl)
    have hsub : ({e1, e2, e3} : Finset E) ⊆ Finset.univ.filter (fun e => x ∈ F.ends e) := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ Sym2.mem_mk_left _ _⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2 ▸ Sym2.mem_mk_left _ _⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3 ▸ Sym2.mem_mk_left _ _⟩
    have h3c : ({e1, e2, e3} : Finset E).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
    have hdeg := hdeg2 x
    rw [F.degree_eq_card_filter x] at hdeg
    have hle : (Finset.univ.filter fun e => x ∈ F.ends e).card ≤ 2 := by convert hdeg
    have := (Finset.card_le_card hsub).trans hle
    omega
  have hagree : ∀ (i : ℕ) (hi₁ : i < xs₁.length) (hi₂ : i < xs₂.length), xs₁[i] = xs₂[i] := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi₁ hi₂
      match i with
      | 0 => exact hs₁.trans hs₂.symm
      | 1 =>
        -- Both `(u, xs₁[1])` and `(u, xs₂[1])` are edges inside `W₁`!
        have huW : u ∈ W₁ := by
          by_contra h
          have := (h₁.mem_iff 0 (by omega)).mp (hs₁.symm ▸ h)
          omega
        have hx1W : xs₁[1]'(by omega) ∈ W₁ := by
          by_contra h
          have := (h₁.mem_iff 1 (by omega)).mp h
          omega
        have hx2W : xs₂[1]'(by omega) ∈ W₁ := by
          by_contra h
          have := (h₂.mem_iff 1 (by omega)).mp h
          omega
        obtain ⟨e₁, he₁'⟩ := h₁.adj 0 (by omega)
        obtain ⟨e₂, he₂'⟩ := h₂.adj 0 (by omega)
        rw [hs₁] at he₁'; rw [hs₂] at he₂'
        have heq := hW1 u huW e₁ e₂ (he₁' ▸ Sym2.mem_mk_left _ _)
          (fun w hw => by rw [he₁', Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption)
          (he₂' ▸ Sym2.mem_mk_left _ _)
          (fun w hw => by rw [he₂', Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption)
        have hsym := he₁'.symm.trans (heq ▸ he₂')
        rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · exact absurd (by rw [he₁', h]; exact Sym2.mk_isDiag_iff.mpr rfl) (hloop e₁)
      | k + 2 =>
        -- `xs₁[k] = xs₂[k]`, `xs₁[k+1] = xs₂[k+1]`, and `xs₁[k+2] ≠ xs₁[k]` (nodup), so forced equal!
        have hprev0 : xs₁[k]'(by omega) = xs₂[k]'(by omega) := ih k (by omega) (by omega) (by omega)
        have hprev1 : xs₁[k + 1]'(by omega) = xs₂[k + 1]'(by omega) := ih (k + 1) (by omega) (by omega) (by omega)
        have hadj_back : F.Adj (xs₁[k + 1]'(by omega)) (xs₁[k]'(by omega)) := by
          obtain ⟨e, he⟩ := h₁.adj k (by omega)
          exact ⟨e, he.trans Sym2.eq_swap⟩
        have hadj1 : F.Adj (xs₁[k + 1]'(by omega)) (xs₁[k + 2]'hi₁) := h₁.adj (k + 1) hi₁
        have hadj2 : F.Adj (xs₁[k + 1]'(by omega)) (xs₂[k + 2]'hi₂) := hprev1 ▸ h₂.adj (k + 1) hi₂
        have hne1 : xs₁[k + 2]'hi₁ ≠ xs₁[k]'(by omega) := fun h => by
          have hv := congrArg Fin.val (List.nodup_iff_injective_getElem.mp h₁.nodup
            (a₁ := ⟨k + 2, hi₁⟩) (a₂ := ⟨k, by omega⟩) h)
          dsimp only at hv; omega
        have hne2 : xs₂[k + 2]'hi₂ ≠ xs₁[k]'(by omega) := fun h => by
          have hv := congrArg Fin.val (List.nodup_iff_injective_getElem.mp h₂.nodup
            (a₁ := ⟨k + 2, hi₂⟩) (a₂ := ⟨k, by omega⟩) (h.trans hprev0))
          dsimp only at hv; omega
        exact (hnb_pair _ _ _ _ hne1 hadj1 hadj_back hadj2).resolve_right hne2 |>.symm
  have hlen_eq : xs₁.length = xs₂.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · -- `xs₁.length - 1` is nonzero even and `< xs₂.length - 1`, so `xs₂[xs₁.length - 1] ∉ W₁`,
      -- contradicting `xs₁[xs₁.length - 1] ∈ W₁`!
      have h1_in : xs₁[xs₁.length - 1]'(by omega) ∈ W₁ := by
        by_contra h; have := (h₁.mem_iff (xs₁.length - 1) (by omega)).mp h; omega
      have h2_out : xs₂[xs₁.length - 1]'(by omega) ∉ W₁ :=
        (h₂.mem_iff (xs₁.length - 1) (by omega)).mpr ⟨by omega, by omega, by omega⟩
      exact h2_out (hagree (xs₁.length - 1) (by omega) (by omega) ▸ h1_in)
    · have h2_in : xs₂[xs₂.length - 1]'(by omega) ∈ W₁ := by
        by_contra h; have := (h₂.mem_iff (xs₂.length - 1) (by omega)).mp h; omega
      have h1_out : xs₁[xs₂.length - 1]'(by omega) ∉ W₁ :=
        (h₁.mem_iff (xs₂.length - 1) (by omega)).mpr ⟨by omega, by omega, by omega⟩
      exact h1_out ((hagree (xs₂.length - 1) (by omega) (by omega)).symm ▸ h2_in)
  rw [← he₁, ← he₂]
  simpa [hlen_eq] using hagree (xs₁.length - 1) (by omega) (by omega)

/-- Every connected `4`-regular loopless multigraph is totally `6`-colorable. -/
private theorem totalColorable_six_of_four_regular (G : Multigraph V E) (hloop : G.IsLoopless)
    (hconn : (G.toSimpleGraph hloop).Connected) (hreg : G.IsRegularOfDegree 4) :
    G.TotalColorable 6 := by
  classical
  by_cases hK5 : G.toSimpleGraph hloop = ⊤ ∧ Fintype.card V = 5
  · exact Multigraph.TotalColorable.mono G (totalColorable_five_of_K5 G hloop hreg hK5.1 hK5.2) (by omega)
  · obtain ⟨V₁, hA₁, hA₂, hdeg1, hdeg2, hcut_conn⟩ :=
      lemma1_optimal_cut G hloop hconn hreg hK5
    obtain ⟨F₁, F₂, hF_disj, hF_cov, h2fac, hW1_F1, hW2_F2⟩ :=
      lemma2_two_factors G hloop hreg V₁ hA₁ hA₂ hdeg1 hdeg2 hcut_conn
    -- Helper: color a part `W` and its 2-factor `Fi` with `Fin 3`!
    have color_half : ∀ (W : Set V) (Fi : Finset E),
        ((G.toSimpleGraph hloop).induce W).IsAcyclic →
        (∀ v : V, G.subDegree Fi v = 2) →
        (∀ v ∈ W, ∀ e₁ ∈ Fi, ∀ e₂ ∈ Fi, v ∈ G.ends e₁ → (∀ w ∈ G.ends e₁, w ∈ W) →
          v ∈ G.ends e₂ → (∀ w ∈ G.ends e₂, w ∈ W) → e₁ = e₂) →
        ∃ (fv : W → Fin 3) (fe : {e : E // e ∈ Fi} → Fin 3),
          (∀ u v : W, (G.toSimpleGraph hloop).Adj u.1 v.1 → fv u ≠ fv v) ∧
          (∀ e₁ e₂ : {e : E // e ∈ Fi}, e₁ ≠ e₂ →
            (∃ v : V, v ∈ G.ends e₁.1 ∧ v ∈ G.ends e₂.1) → fe e₁ ≠ fe e₂) ∧
          (∀ (u : W) (e : {e : E // e ∈ Fi}), u.1 ∈ G.ends e.1 → fv u ≠ fe e) := by
      intro W Fi hWA hFi2 hW_Fi
      let Gi : Multigraph V {e : E // e ∈ Fi} := G.restrictEdges Fi
      have hGi_loop : Gi.IsLoopless := fun e => hloop e.1
      have hGi_deg2 : Gi.MaxDegreeLE 2 := fun v => by
        rw [Gi.degree_eq_card_filter v]
        have hcard : (Finset.univ.filter fun e : {e : E // e ∈ Fi} => v ∈ Gi.ends e).card = G.subDegree Fi v := by
          rw [G.subDegree_eq_card_filter]
          refine Finset.card_bij (fun e _ => e.1)
            (fun e he => Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, rfl⟩)
        rw [hcard, hFi2 v]
      have hGi_W1 : ∀ v ∈ W, ∀ e₁ e₂ : {e : E // e ∈ Fi},
          v ∈ Gi.ends e₁ → (∀ w ∈ Gi.ends e₁, w ∈ W) →
          v ∈ Gi.ends e₂ → (∀ w ∈ Gi.ends e₂, w ∈ W) → e₁ = e₂ :=
        fun v hv e₁ e₂ h1 hw1 h2 hw2 => Subtype.ext (hW_Fi v hv e₁.1 e₁.2 e₂.1 e₂.2 h1 hw1 h2 hw2)
      -- Define the matching `M` on `W` joining endpoints of `[W, Wᶜ]`-paths in `Gi`!
      let M : SimpleGraph W :=
        { Adj := fun u v => ∃ (xs : List V) (hxs : Gi.IsCutPath W xs),
            xs[0]'(by have := hxs.len_ge; omega) = u.1 ∧
            xs[xs.length - 1]'(by have := hxs.len_ge; omega) = v.1
          symm := ⟨by
            rintro u v ⟨xs, hxs, h0, hlast⟩
            have hlen := hxs.len_ge; have hodd := hxs.len_odd
            refine ⟨xs.reverse, ⟨List.nodup_reverse.mpr hxs.nodup, by simp; omega, by simp; omega, ?_, ?_⟩, ?_, ?_⟩
            · intro i hi
              simp only [List.length_reverse] at hi
              rw [List.getElem_reverse, List.getElem_reverse]
              have hidx : xs.length - 1 - i = (xs.length - 1 - (i + 1)) + 1 := by omega
              obtain ⟨e, he⟩ := hxs.adj (xs.length - 1 - (i + 1)) (by omega)
              refine ⟨e, ?_⟩
              simpa [hidx] using he.trans Sym2.eq_swap
            · intro i hi
              simp only [List.length_reverse] at hi
              rw [List.getElem_reverse]
              have hm := hxs.mem_iff (xs.length - 1 - i) (by omega)
              constructor
              · intro h; have := hm.mp h; simp only [List.length_reverse]; omega
              · intro h; simp only [List.length_reverse] at h
                exact hm.mpr ⟨by omega, by omega, by omega⟩
            · simp [List.getElem_reverse, hlast]
            · simp [List.getElem_reverse, h0]⟩
          loopless := ⟨by
            rintro u ⟨xs, hxs, h0, hlast⟩
            have hlen := hxs.len_ge
            have h := List.nodup_iff_injective_getElem.mp hxs.nodup
              (a₁ := ⟨0, by omega⟩) (a₂ := ⟨xs.length - 1, by omega⟩) (h0.trans hlast.symm)
            have hval := congrArg Fin.val h; dsimp only at hval; omega⟩ }
      have hM_deg1 : ∀ u : W, M.degree u ≤ 1 := by
        intro u
        rw [← M.card_neighborFinset_eq_degree, Finset.card_le_one]
        intro w₁ hw₁ w₂ hw₂
        obtain ⟨xs₁, h1, h0₁, he₁⟩ := (M.mem_neighborFinset u w₁).mp hw₁
        obtain ⟨xs₂, h2, h0₂, he₂⟩ := (M.mem_neighborFinset u w₂).mp hw₂
        exact Subtype.ext (cutPath_endpoints_matching Gi hGi_loop hGi_deg2 W hGi_W1 h1 h2 h0₁ h0₂ he₁ he₂)
      let HW := (G.toSimpleGraph hloop).induce W
      obtain ⟨fv, hfv⟩ := colorable_forest_plus_matching HW M hWA hM_deg1
      let fv_opt : V → Option (Fin 3) := fun v => if hv : v ∈ W then some (fv ⟨v, hv⟩) else none
      have hgood : Gi.IsGoodPartialColoring W fv_opt := by
        refine ⟨?_, ?_, ?_⟩
        · intro v c hfc
          dsimp only [fv_opt] at hfc
          by_cases hv : v ∈ W
          · exact hv
          · rw [dite_eq_right_of_eq_false (eq_false hv)] at hfc; cases hfc
        · intro e u v hends c₁ c₂ hc₁ hc₂
          have huW : u ∈ W := by
            by_contra h; dsimp only [fv_opt] at hc₁; rw [dite_eq_right_of_eq_false (eq_false h)] at hc₁; cases hc₁
          have hvW : v ∈ W := by
            by_contra h; dsimp only [fv_opt] at hc₂; rw [dite_eq_right_of_eq_false (eq_false h)] at hc₂; cases hc₂
          dsimp only [fv_opt] at hc₁ hc₂
          rw [dite_eq_left_of_eq_true (eq_true huW)] at hc₁
          rw [dite_eq_left_of_eq_true (eq_true hvW)] at hc₂
          rw [← Option.some.inj hc₁, ← Option.some.inj hc₂]
          exact hfv ⟨u, huW⟩ ⟨v, hvW⟩ (Or.inl ⟨e.1, hends⟩)
        · intro xs hxs
          right
          intro c₀ cr h0 hlast
          have hlen := hxs.len_ge
          have huW : xs[0]'(by omega) ∈ W := by
            by_contra h; have := (hxs.mem_iff 0 (by omega)).mp h; omega
          have hvW : xs[xs.length - 1]'(by omega) ∈ W := by
            by_contra h; have := (hxs.mem_iff (xs.length - 1) (by omega)).mp h; omega
          dsimp only [fv_opt] at h0 hlast
          rw [dite_eq_left_of_eq_true (eq_true huW)] at h0
          rw [dite_eq_left_of_eq_true (eq_true hvW)] at hlast
          left
          rw [← Option.some.inj h0, ← Option.some.inj hlast]
          exact hfv ⟨xs[0]'(by omega), huW⟩ ⟨xs[xs.length - 1]'(by omega), hvW⟩
            (Or.inr ⟨xs, hxs, rfl, rfl⟩)
      obtain ⟨fe, hfe⟩ := Gi.lemma3_good_coloring hGi_loop hGi_deg2 W hGi_W1 fv_opt hgood
      refine ⟨fv, fe, fun u v huv => hfv u v (Or.inl huv), hfe.1, fun u e hu => ?_⟩
      exact (hfe.2 u.1 e hu (fv u) (by dsimp [fv_opt]; rw [dite_eq_left_of_eq_true (eq_true u.2)])).symm
    obtain ⟨fv₁, fe₁, hvv₁, hee₁, hve₁⟩ := color_half (V₁ : Set V) F₁ hA₁ (fun v => (h2fac v).1) hW1_F1
    obtain ⟨fv₂, fe₂, hvv₂, hee₂, hve₂⟩ := color_half ((V₁ : Set V)ᶜ) F₂ hA₂ (fun v => (h2fac v).2) hW2_F2
    let col1 (c : Fin 3) : Fin 6 := Fin.castLE (by omega) c
    let col2 (c : Fin 3) : Fin 6 := ⟨c.val + 3, by omega⟩
    have h12 : ∀ a b : Fin 3, col1 a ≠ col2 b := fun a b h => by
      have := congrArg Fin.val h; dsimp [col1, col2] at this; omega
    have hinj1 : Function.Injective col1 := Fin.castLE_injective (by omega)
    have hinj2 : Function.Injective col2 := fun a b h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [col2] at this; omega)
    let fv (v : V) : Fin 6 := if hv : v ∈ V₁ then col1 (fv₁ ⟨v, hv⟩) else col2 (fv₂ ⟨v, hv⟩)
    let fe (e : E) : Fin 6 :=
      if he : e ∈ F₁ then col1 (fe₁ ⟨e, he⟩)
      else col2 (fe₂ ⟨e, by
        have h : e ∈ F₁ ∪ F₂ := hF_cov ▸ Finset.mem_univ e
        exact (Finset.mem_union.mp h).resolve_left he⟩)
    refine ⟨fv, fe, ?_, ?_, ?_⟩
    · intro e u v hends
      dsimp only [fv]
      by_cases hu : u ∈ V₁ <;> by_cases hv : v ∈ V₁
      · rw [dite_eq_left_of_eq_true (eq_true hu), dite_eq_left_of_eq_true (eq_true hv)]
        exact hinj1.ne (hvv₁ ⟨u, hu⟩ ⟨v, hv⟩ ⟨e, hends⟩)
      · rw [dite_eq_left_of_eq_true (eq_true hu), dite_eq_right_of_eq_false (eq_false hv)]
        exact h12 _ _
      · rw [dite_eq_right_of_eq_false (eq_false hu), dite_eq_left_of_eq_true (eq_true hv)]
        exact (h12 _ _).symm
      · rw [dite_eq_right_of_eq_false (eq_false hu), dite_eq_right_of_eq_false (eq_false hv)]
        exact hinj2.ne (hvv₂ ⟨u, hu⟩ ⟨v, hv⟩ ⟨e, hends⟩)
    · intro e₁ e₂ hne hinc
      dsimp only [fe]
      by_cases h1 : e₁ ∈ F₁ <;> by_cases h2 : e₂ ∈ F₁
      · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
        exact hinj1.ne (hee₁ ⟨e₁, h1⟩ ⟨e₂, h2⟩ (fun h => hne (Subtype.mk.inj h)) hinc)
      · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2)]
        exact h12 _ _
      · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
        exact (h12 _ _).symm
      · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
        exact hinj2.ne (hee₂ _ _ (fun h => hne (Subtype.mk.inj h)) hinc)
    · intro v e hv
      dsimp only [fv, fe]
      by_cases hv1 : v ∈ V₁ <;> by_cases he1 : e ∈ F₁
      · rw [dite_eq_left_of_eq_true (eq_true hv1), dite_eq_left_of_eq_true (eq_true he1)]
        exact hinj1.ne (hve₁ ⟨v, hv1⟩ ⟨e, he1⟩ hv)
      · rw [dite_eq_left_of_eq_true (eq_true hv1), dite_eq_right_of_eq_false (eq_false he1)]
        exact h12 _ _
      · rw [dite_eq_right_of_eq_false (eq_false hv1), dite_eq_left_of_eq_true (eq_true he1)]
        exact (h12 _ _).symm
      · rw [dite_eq_right_of_eq_false (eq_false hv1), dite_eq_right_of_eq_false (eq_false he1)]
        exact hinj2.ne (hve₂ ⟨v, hv1⟩ _ hv)

/-- **Kostochka's Theorem 1 (1996, p. 200 & p. 203):**
Every finite loopless multigraph with maximum degree at most `4` is totally `6`-colorable. -/
theorem kostochka_multigraph_maxDegree_le_four (G : Multigraph V E) (hloop : G.IsLoopless)
    (hΔ : G.MaxDegreeLE 4) :
    G.TotalColorable 6 := by
  classical
  -- First prove for any connected loopless multigraph with `Δ ≤ 4`, by strong induction on
  -- the degree deficit `∑ v, (4 - H.degree v)`.
  have hconn_thm : ∀ (d : ℕ) {W : Type u_v} {F : Type u_e} [Fintype W] [Fintype F]
      [DecidableEq W] [DecidableEq F] (H : Multigraph W F) (hHloop : H.IsLoopless),
      (H.toSimpleGraph hHloop).Connected → H.MaxDegreeLE 4 →
      (∑ v : W, (4 - H.degree v)) = d → H.TotalColorable 6 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro W F _ _ _ _ H hHloop hHconn hHΔ hd
      by_cases hcard1 : Fintype.card W ≤ 1
      · refine ⟨fun _ => 0, fun _ => 1, ?_, ?_, ?_⟩
        · intro e u v he
          exact absurd (by rw [he, Fintype.card_le_one_iff.mp hcard1 u v]; exact Sym2.mk_isDiag_iff.mpr rfl) (hHloop e)
        · intro e _ _ ⟨v, hv, _⟩
          obtain ⟨w, hw⟩ := H.ends_eq_otherEnd_any hv
          exact absurd (by rw [hw, Fintype.card_le_one_iff.mp hcard1 v w]; exact Sym2.mk_isDiag_iff.mpr rfl) (hHloop e)
        · intro v e hv
          obtain ⟨w, hw⟩ := H.ends_eq_otherEnd_any hv
          exact absurd (by rw [hw, Fintype.card_le_one_iff.mp hcard1 v w]; exact Sym2.mk_isDiag_iff.mpr rfl) (hHloop e)
      · by_cases htwo : ∃ u v : W, u ≠ v ∧ H.degree u < 4 ∧ H.degree v < 4
        · -- Add an edge between `u` and `v`; deficit drops by `2`!
          obtain ⟨u, v, huv, hu4, hv4⟩ := htwo
          let H' : Multigraph W (Option F) :=
            { ends := fun e => match e with | none => s(u, v) | some f => H.ends f }
          have hH'_loop : H'.IsLoopless := fun e => by
            cases e with
            | none => exact Sym2.mk_isDiag_iff.not.mpr huv
            | some f => exact hHloop f
          have hH'_conn : (H'.toSimpleGraph hH'_loop).Connected := by
            have hle : H.toSimpleGraph hHloop ≤ H'.toSimpleGraph hH'_loop :=
              fun a b ⟨e, he⟩ => ⟨some e, he⟩
            exact hHconn.mono hle
          have hH'_deg : ∀ w : W, H'.degree w = H.degree w + (if w = u ∨ w = v then 1 else 0) := by
            intro w
            rw [H'.degree_eq_card_filter w, H.degree_eq_card_filter w]
            have hpart : (Finset.univ.filter fun e : Option F => w ∈ H'.ends e).card =
                (if w ∈ s(u, v) then 1 else 0) +
                (Finset.univ.filter fun f : F => w ∈ H.ends f).card := by
              have h1 : (Finset.univ.filter fun e : Option F => w ∈ H'.ends e) =
                  (if w ∈ s(u, v) then {none} else ∅) ∪
                  (Finset.univ.filter fun f : F => w ∈ H.ends f).image Option.some := by
                ext e
                cases e with
                | none => simp [H']; split_ifs <;> simp [*]
                | some f => simp [H']; split_ifs <;> simp
              have hdisj : Disjoint (if w ∈ s(u, v) then ({none} : Finset (Option F)) else ∅)
                  ((Finset.univ.filter fun f : F => w ∈ H.ends f).image Option.some) := by
                rw [Finset.disjoint_left]; intro e h1' h2'
                obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp h2'
                split_ifs at h1' <;> simp at h1'
              rw [h1, Finset.card_union_of_disjoint hdisj,
                  Finset.card_image_of_injective _ (Option.some_injective F)]
              split_ifs <;> simp
            rw [hpart]
            by_cases hw : w = u ∨ w = v
            · have hmem : w ∈ s(u, v) := Sym2.mem_iff.mpr hw
              simp only [hw, hmem, ↓reduceIte]; omega
            · have hmem : w ∉ s(u, v) := fun h => hw (Sym2.mem_iff.mp h)
              simp only [hw, hmem, ↓reduceIte]; omega
          have hH'_Δ : H'.MaxDegreeLE 4 := fun w => by
            rw [hH'_deg w]; have := hHΔ w
            by_cases hw : w = u ∨ w = v
            · rcases hw with rfl | rfl <;> simp <;> omega
            · simp [hw]; exact this
          have hdef_lt : (∑ w : W, (4 - H'.degree w)) < d := by
            rw [← hd]
            refine Finset.sum_lt_sum (fun w _ => by rw [hH'_deg w]; omega) ⟨u, Finset.mem_univ _, ?_⟩
            rw [hH'_deg u]; simp; omega
          have hcol' := ih _ hdef_lt H' hH'_loop hH'_conn hH'_Δ rfl
          exact H.totalColorable_pullback id Option.some (Option.some_injective F)
            (fun _ => by simp [H']) hcol'
        · -- At most ONE vertex `s` has `H.degree s < 4`!
          push Not at htwo
          by_cases hall4 : H.IsRegularOfDegree 4
          · exact totalColorable_six_of_four_regular H hHloop hHconn hall4
          · have hex_s : ∃ s : W, H.degree s < 4 := by
              by_contra h; push Not at h
              exact hall4 fun w => le_antisymm (hHΔ w) (h w)
            obtain ⟨s, hs4⟩ := hex_s
            have hother4 : ∀ w : W, w ≠ s → H.degree w = 4 := fun w hws =>
              le_antisymm (hHΔ w) (htwo s w hws.symm hs4)
            let k := 4 - H.degree s
            have hk_pos : 1 ≤ k := by omega
            let H2 : Multigraph (W ⊕ W) (F ⊕ F ⊕ Fin k) :=
              { ends := fun e => match e with
                  | Sum.inl f => (H.ends f).map Sum.inl
                  | Sum.inr (Sum.inl f) => (H.ends f).map Sum.inr
                  | Sum.inr (Sum.inr _) => s(Sum.inl s, Sum.inr s) }
            have hH2_loop : H2.IsLoopless := fun e => by
              cases e with
              | inl f =>
                intro hdiag
                induction hs : H.ends f using Sym2.ind with
                | _ a b =>
                  change ((H.ends f).map Sum.inl).IsDiag at hdiag
                  rw [hs] at hdiag
                  change (s(Sum.inl a, Sum.inl b)).IsDiag at hdiag
                  rw [Sym2.mk_isDiag_iff] at hdiag
                  exact hHloop f (hs ▸ Sum.inl.inj hdiag ▸ Sym2.mk_isDiag_iff.mpr rfl)
              | inr e' => cases e' with
                | inl f =>
                  intro hdiag
                  induction hs : H.ends f using Sym2.ind with
                  | _ a b =>
                    change ((H.ends f).map Sum.inr).IsDiag at hdiag
                    rw [hs] at hdiag
                    change (s(Sum.inr a, Sum.inr b)).IsDiag at hdiag
                    rw [Sym2.mk_isDiag_iff] at hdiag
                    exact hHloop f (hs ▸ Sum.inr.inj hdiag ▸ Sym2.mk_isDiag_iff.mpr rfl)
                | inr _ => exact Sym2.mk_isDiag_iff.not.mpr (by simp)
            have hH2_conn : (H2.toSimpleGraph hH2_loop).Connected := by
              have : Nonempty (W ⊕ W) := ⟨Sum.inl s⟩
              have hbridge : (H2.toSimpleGraph hH2_loop).Adj (Sum.inl s) (Sum.inr s) :=
                ⟨Sum.inr (Sum.inr ⟨0, by omega⟩), rfl⟩
              have hinl : ∀ a b : W, (H2.toSimpleGraph hH2_loop).Reachable (Sum.inl a) (Sum.inl b) := by
                intro a b; obtain ⟨p⟩ := hHconn a b
                induction p with
                | nil => exact SimpleGraph.Reachable.refl _
                | @cons x y _ hxy _ ih =>
                  obtain ⟨f, hf⟩ := hxy
                  have hadj : (H2.toSimpleGraph hH2_loop).Adj (Sum.inl x) (Sum.inl y) :=
                    ⟨Sum.inl f, by simp [H2, hf]⟩
                  exact hadj.reachable.trans ih
              have hinr : ∀ a b : W, (H2.toSimpleGraph hH2_loop).Reachable (Sum.inr a) (Sum.inr b) := by
                intro a b; obtain ⟨p⟩ := hHconn a b
                induction p with
                | nil => exact SimpleGraph.Reachable.refl _
                | @cons x y _ hxy _ ih =>
                  obtain ⟨f, hf⟩ := hxy
                  have hadj : (H2.toSimpleGraph hH2_loop).Adj (Sum.inr x) (Sum.inr y) :=
                    ⟨Sum.inr (Sum.inl f), by simp [H2, hf]⟩
                  exact hadj.reachable.trans ih
              refine ⟨fun x y => ?_⟩
              cases x with
              | inl a =>
                cases y with
                | inl b => exact hinl a b
                | inr b => exact (hinl a s).trans (hbridge.reachable.trans (hinr s b))
              | inr a =>
                cases y with
                | inl b => exact (hinr a s).trans (hbridge.symm.reachable.trans (hinl s b))
                | inr b => exact hinr a b
            have hH2_reg : H2.IsRegularOfDegree 4 := by
              intro x
              rw [H2.degree_eq_card_filter x]
              cases x with
              | inl w =>
                have hsplit : (Finset.univ.filter fun e : F ⊕ F ⊕ Fin k => Sum.inl w ∈ H2.ends e) =
                    (Finset.univ.filter fun f : F => w ∈ H.ends f).image Sum.inl ∪
                    (if w = s then Finset.univ.image (fun j : Fin k => Sum.inr (Sum.inr j)) else ∅) := by
                  ext e
                  cases e with
                  | inl f =>
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                      Finset.mem_image, H2, Sym2.mem_map]
                    constructor
                    · rintro ⟨a, ha, heq⟩; left; exact ⟨f, Sum.inl.inj heq ▸ ha, rfl⟩
                    · rintro (⟨f', hf', heq⟩ | h)
                      · exact ⟨w, Sum.inl.inj heq ▸ hf', rfl⟩
                      · split_ifs at h <;> simp at h
                  | inr e' => cases e' with
                    | inl f =>
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                        Finset.mem_image, H2, Sym2.mem_map]
                      constructor
                      · rintro ⟨a, _, heq⟩; cases heq
                      · rintro (⟨_, _, heq⟩ | h)
                        · cases heq
                        · split_ifs at h <;> simp at h
                    | inr j =>
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                        Finset.mem_image, H2, Sym2.mem_iff]
                      constructor
                      · rintro (h | h)
                        · right; have hw : w = s := Sum.inl.inj h; simp [hw]
                        · cases h
                      · rintro (⟨_, _, heq⟩ | h)
                        · cases heq
                        · split_ifs at h with hws
                          · left; rw [hws]
                          · simp at h
                have hdisj : Disjoint ((Finset.univ.filter fun f : F => w ∈ H.ends f).image (Sum.inl : F → F ⊕ F ⊕ Fin k))
                    (if w = s then Finset.univ.image (fun j : Fin k => (Sum.inr (Sum.inr j) : F ⊕ F ⊕ Fin k)) else ∅) := by
                  rw [Finset.disjoint_left]; intro e h1 h2
                  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp h1
                  split_ifs at h2 <;> simp at h2
                rw [hsplit, Finset.card_union_of_disjoint hdisj,
                    Finset.card_image_of_injective _ Sum.inl_injective]
                have hdegH : (Finset.univ.filter fun f : F => w ∈ H.ends f).card = H.degree w := by
                  rw [H.degree_eq_card_filter w]
                rw [hdegH]
                by_cases hws : w = s
                · subst hws
                  simp only [↓reduceIte]
                  have hinj_k : Function.Injective (fun j : Fin k => (Sum.inr (Sum.inr j) : F ⊕ F ⊕ Fin k)) :=
                    fun _ _ h => Sum.inr.inj (Sum.inr.inj h)
                  rw [Finset.card_image_of_injective _ hinj_k, Finset.card_univ, Fintype.card_fin]
                  omega
                · simp only [hws, ↓reduceIte, Finset.card_empty, add_zero]
                  exact hother4 w hws
              | inr w =>
                have hsplit : (Finset.univ.filter fun e : F ⊕ F ⊕ Fin k => Sum.inr w ∈ H2.ends e) =
                    (Finset.univ.filter fun f : F => w ∈ H.ends f).image (fun f => Sum.inr (Sum.inl f)) ∪
                    (if w = s then Finset.univ.image (fun j : Fin k => Sum.inr (Sum.inr j)) else ∅) := by
                  ext e
                  cases e with
                  | inl f =>
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                      Finset.mem_image, H2, Sym2.mem_map]
                    constructor
                    · rintro ⟨a, _, heq⟩; cases heq
                    · rintro (⟨_, _, heq⟩ | h)
                      · cases heq
                      · split_ifs at h <;> simp at h
                  | inr e' => cases e' with
                    | inl f =>
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                        Finset.mem_image, H2, Sym2.mem_map]
                      constructor
                      · rintro ⟨a, ha, heq⟩; left; exact ⟨f, Sum.inr.inj heq ▸ ha, rfl⟩
                      · rintro (⟨f', hf', heq⟩ | h)
                        · exact ⟨w, Sum.inl.inj (Sum.inr.inj heq) ▸ hf', rfl⟩
                        · split_ifs at h <;> simp at h
                    | inr j =>
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                        Finset.mem_image, H2, Sym2.mem_iff]
                      constructor
                      · rintro (h | h)
                        · cases h
                        · right; have hw : w = s := Sum.inr.inj h; simp [hw]
                      · rintro (⟨_, _, heq⟩ | h)
                        · cases heq
                        · split_ifs at h with hws
                          · right; rw [hws]
                          · simp at h
                have hdisj : Disjoint ((Finset.univ.filter fun f : F => w ∈ H.ends f).image (fun f : F => (Sum.inr (Sum.inl f) : F ⊕ F ⊕ Fin k)))
                    (if w = s then Finset.univ.image (fun j : Fin k => (Sum.inr (Sum.inr j) : F ⊕ F ⊕ Fin k)) else ∅) := by
                  rw [Finset.disjoint_left]; intro e h1 h2
                  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp h1
                  split_ifs at h2 <;> simp at h2
                rw [hsplit, Finset.card_union_of_disjoint hdisj,
                    Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))]
                have hdegH : (Finset.univ.filter fun f : F => w ∈ H.ends f).card = H.degree w := by
                  rw [H.degree_eq_card_filter w]
                rw [hdegH]
                by_cases hws : w = s
                · subst hws
                  simp only [↓reduceIte]
                  have hinj_k : Function.Injective (fun j : Fin k => (Sum.inr (Sum.inr j) : F ⊕ F ⊕ Fin k)) :=
                    fun _ _ h => Sum.inr.inj (Sum.inr.inj h)
                  rw [Finset.card_image_of_injective _ hinj_k, Finset.card_univ, Fintype.card_fin]
                  omega
                · simp only [hws, ↓reduceIte, Finset.card_empty, add_zero]
                  exact hother4 w hws
            have hcol2 := totalColorable_six_of_four_regular H2 hH2_loop hH2_conn hH2_reg
            exact H.totalColorable_pullback Sum.inl Sum.inl Sum.inl_injective (fun _ => rfl) hcol2
  -- Now reduce any finite loopless multigraph `G` to connected components by strong induction on `|V|`.
  suffices hmain : ∀ (n : ℕ) {W : Type u_v} {F : Type u_e} [Fintype W] [Fintype F]
      [DecidableEq W] [DecidableEq F]
      (H : Multigraph W F) (hHloop : H.IsLoopless), H.MaxDegreeLE 4 → Fintype.card W = n →
      H.TotalColorable 6 by
    exact hmain (Fintype.card V) G hloop hΔ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W F _ _ _ _ H hHloop hHΔ hn
    by_cases hemp : IsEmpty W
    · exact ⟨fun v => (IsEmpty.false v).elim, fun _ => 0,
        fun _ u _ _ => (IsEmpty.false u).elim, fun _ _ _ ⟨v, _, _⟩ => (IsEmpty.false v).elim,
        fun v _ _ => (IsEmpty.false v).elim⟩
    · rw [not_isEmpty_iff] at hemp
      obtain ⟨v₀⟩ := hemp
      let S : Finset W := Finset.univ.filter fun v =>
        (H.toSimpleGraph hHloop).connectedComponentMk v =
        (H.toSimpleGraph hHloop).connectedComponentMk v₀
      have hv₀S : v₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hS_closed : ∀ e : F, ∀ u v, H.ends e = s(u, v) → (u ∈ S ↔ v ∈ S) := by
        intro e u v he
        have heq := SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable (G := H.toSimpleGraph hHloop) ⟨e, he⟩)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, heq]
      have hGS_loop : (H.induce S).IsLoopless := H.induce_isLoopless hHloop S
      have hGS_conn : ((H.induce S).toSimpleGraph hGS_loop).Connected := by
        have : Nonempty S := ⟨⟨v₀, hv₀S⟩⟩
        refine ⟨fun x y => ?_⟩
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp
          ((Finset.mem_filter.mp x.2).2.trans (Finset.mem_filter.mp y.2).2.symm)
        have hlift : ∀ {a b : W} (q : (H.toSimpleGraph hHloop).Walk a b) (ha : a ∈ S) (hb : b ∈ S),
            ((H.induce S).toSimpleGraph hGS_loop).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
          intro a b q
          induction q with
          | nil => intro ha hb; exact SimpleGraph.Reachable.refl (⟨_, ha⟩ : S)
          | @cons a b w hab _ ihq =>
            intro ha hw
            obtain ⟨e, he⟩ := hab
            have hb : b ∈ S := (hS_closed e a b he).mp ha
            have he_in : e ∈ H.inducedEdges S := (H.mem_inducedEdges_iff S e).mpr fun z hz => by
              rw [he, Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
            have hadj : ((H.induce S).toSimpleGraph hGS_loop).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
              refine ⟨⟨e, he_in⟩, ?_⟩
              apply Sym2.map.injective Subtype.val_injective
              rw [H.induce_ends_map S ⟨e, he_in⟩, he]; rfl
            exact hadj.reachable.trans (ihq hb hw)
        exact hlift p x.2 y.2
      have hcolS : (H.induce S).TotalColorable 6 :=
        hconn_thm _ (H.induce S) hGS_loop hGS_conn (fun v => (H.induce_degree_le S v).trans (hHΔ v.1)) rfl
      by_cases hSall : S = Finset.univ
      · exact H.totalColorable_pullback (fun v => ⟨v, hSall ▸ Finset.mem_univ v⟩)
          (fun e => ⟨e, (H.mem_inducedEdges_iff S e).mpr fun x _ => hSall ▸ Finset.mem_univ x⟩)
          (fun _ _ h => Subtype.mk.inj h)
          (fun e => by
            apply Sym2.map.injective Subtype.val_injective
            rw [H.induce_ends_map]; simp [Sym2.map_map]) hcolS
      · let T : Finset W := Finset.univ \ S
        have hT_lt : Fintype.card T < n := by
          rw [Fintype.card_coe, ← hn]
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
          exact ⟨v₀, Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp h).2 hv₀S⟩
        have hcolT : (H.induce T).TotalColorable 6 :=
          ih _ hT_lt (H.induce T) (H.induce_isLoopless hHloop T)
            (fun v => (H.induce_degree_le T v).trans (hHΔ v.1)) rfl
        obtain ⟨fvS, feS, hS1, hS2, hS3⟩ := hcolS
        obtain ⟨fvT, feT, hT1, hT2, hT3⟩ := hcolT
        have hlift_mem : ∀ (A : Finset W) (e : H.inducedEdges A) (v : W) (hvA : v ∈ A),
            v ∈ H.ends e.1 → (⟨v, hvA⟩ : A) ∈ (H.induce A).ends e := by
          intro A e v hvA hv
          have hm := H.induce_ends_map A e
          rw [← hm, Sym2.mem_map] at hv
          obtain ⟨x, hx, hxv⟩ := hv
          exact (Subtype.ext hxv : x = ⟨v, hvA⟩) ▸ hx
        have he_in_or : ∀ e : F, e ∈ H.inducedEdges S ∨ e ∈ H.inducedEdges T := by
          intro e
          induction h : H.ends e using Sym2.ind with
          | _ a b =>
            by_cases ha : a ∈ S
            · left; exact (H.mem_inducedEdges_iff S e).mpr fun x hx => by
                rw [h, Sym2.mem_iff] at hx; rcases hx with rfl | rfl; exact ha; exact (hS_closed e a x h).mp ha
            · right; exact (H.mem_inducedEdges_iff T e).mpr fun x hx => by
                rw [h, Sym2.mem_iff] at hx
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
                rcases hx with rfl | rfl; exact ha; exact fun hb => ha ((hS_closed e a x h).mpr hb)
        let fv (v : W) : Fin 6 := if hv : v ∈ S then fvS ⟨v, hv⟩ else fvT ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩
        let fe (e : F) : Fin 6 := if he : e ∈ H.inducedEdges S then feS ⟨e, he⟩ else feT ⟨e, (he_in_or e).resolve_left he⟩
        refine ⟨fv, fe, ?_, ?_, ?_⟩
        · intro e u v he
          dsimp only [fv]
          by_cases hu : u ∈ S
          · have hv : v ∈ S := (hS_closed e u v he).mp hu
            have heS : e ∈ H.inducedEdges S := (H.mem_inducedEdges_iff S e).mpr fun x hx => by
              rw [he, Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption
            rw [dite_eq_left_of_eq_true (eq_true hu), dite_eq_left_of_eq_true (eq_true hv)]
            have he' : (H.induce S).ends ⟨e, heS⟩ = s(⟨u, hu⟩, ⟨v, hv⟩) := by
              apply Sym2.map.injective Subtype.val_injective; rw [H.induce_ends_map, he]; rfl
            exact hS1 ⟨e, heS⟩ ⟨u, hu⟩ ⟨v, hv⟩ he'
          · have hv : v ∉ S := fun h => hu ((hS_closed e u v he).mpr h)
            have huT : u ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩
            have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
            have heT : e ∈ H.inducedEdges T := (H.mem_inducedEdges_iff T e).mpr fun x hx => by
              rw [he, Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption
            rw [dite_eq_right_of_eq_false (eq_false hu), dite_eq_right_of_eq_false (eq_false hv)]
            have he' : (H.induce T).ends ⟨e, heT⟩ = s(⟨u, huT⟩, ⟨v, hvT⟩) := by
              apply Sym2.map.injective Subtype.val_injective; rw [H.induce_ends_map, he]; rfl
            exact hT1 ⟨e, heT⟩ ⟨u, huT⟩ ⟨v, hvT⟩ he'
        · intro e₁ e₂ hne ⟨v, hv₁, hv₂⟩
          dsimp only [fe]
          by_cases hv : v ∈ S
          · have h1 : e₁ ∈ H.inducedEdges S := by
              obtain ⟨w, hw⟩ := H.ends_eq_otherEnd_any hv₁
              exact (H.mem_inducedEdges_iff S e₁).mpr fun x hx => by
                rw [hw, Sym2.mem_iff] at hx; rcases hx with rfl | rfl; exact hv; exact (hS_closed e₁ v x hw).mp hv
            have h2 : e₂ ∈ H.inducedEdges S := by
              obtain ⟨w, hw⟩ := H.ends_eq_otherEnd_any hv₂
              exact (H.mem_inducedEdges_iff S e₂).mpr fun x hx => by
                rw [hw, Sym2.mem_iff] at hx; rcases hx with rfl | rfl; exact hv; exact (hS_closed e₂ v x hw).mp hv
            rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
            exact hS2 ⟨e₁, h1⟩ ⟨e₂, h2⟩ (fun h => hne (Subtype.mk.inj h))
              ⟨⟨v, hv⟩, hlift_mem S ⟨e₁, h1⟩ v hv hv₁, hlift_mem S ⟨e₂, h2⟩ v hv hv₂⟩
          · have h1 : e₁ ∉ H.inducedEdges S := fun h => hv ((H.mem_inducedEdges_iff S e₁).mp h v hv₁)
            have h2 : e₂ ∉ H.inducedEdges S := fun h => hv ((H.mem_inducedEdges_iff S e₂).mp h v hv₂)
            have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
            rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
            exact hT2 ⟨e₁, (he_in_or e₁).resolve_left h1⟩ ⟨e₂, (he_in_or e₂).resolve_left h2⟩
              (fun h => hne (Subtype.mk.inj h))
              ⟨⟨v, hvT⟩, hlift_mem T _ v hvT hv₁, hlift_mem T _ v hvT hv₂⟩
        · intro v e hv
          dsimp only [fv, fe]
          by_cases hvS : v ∈ S
          · have heS : e ∈ H.inducedEdges S := by
              obtain ⟨w, hw⟩ := H.ends_eq_otherEnd_any hv
              exact (H.mem_inducedEdges_iff S e).mpr fun x hx => by
                rw [hw, Sym2.mem_iff] at hx; rcases hx with rfl | rfl; exact hvS; exact (hS_closed e v x hw).mp hvS
            rw [dite_eq_left_of_eq_true (eq_true hvS), dite_eq_left_of_eq_true (eq_true heS)]
            exact hS3 ⟨v, hvS⟩ ⟨e, heS⟩ (hlift_mem S ⟨e, heS⟩ v hvS hv)
          · have heS : e ∉ H.inducedEdges S := fun h => hvS ((H.mem_inducedEdges_iff S e).mp h v hv)
            have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvS⟩
            rw [dite_eq_right_of_eq_false (eq_false hvS), dite_eq_right_of_eq_false (eq_false heS)]
            exact hT3 ⟨v, hvT⟩ ⟨e, (he_in_or e).resolve_left heS⟩ (hlift_mem T _ v hvT hv)

end Theorem1

end Multigraph
