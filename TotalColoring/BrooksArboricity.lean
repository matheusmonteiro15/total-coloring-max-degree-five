module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Tactic.Push

/-!
# Brooks' Theorem and Borodin–Kronk–Mitchem Vertex Arboricity

We prove two foundational structural graph theory results needed in Kostochka's (1996)
proof of the Total Coloring Conjecture for multigraphs of maximum degree at most `5`:

1. **Brooks' Theorem (`brooks_theorem_cliqueFree`)**: For every `k ≥ 3`, every finite simple
   graph with maximum degree at most `k` and no `(k + 1)`-clique is `k`-colorable.
   In particular, `brooks_maxDegree_le_three` gives `3`-colorability of `K₄`-free subcubic
   graphs (used in Stage 2 of Kostochka's Theorem 2).
2. **Lovász Triple Existence (`exists_lovasz_triple`)**: Every `2`-connected finite `k`-regular
   non-complete simple graph (`k ≥ 3`) contains a triple `(r, x, y)` with `r ~ x`, `r ~ y`,
   `x ≠ y`, `x ≁ y`, and `G \ {x, y}` connected.
3. **Borodin (1976) / Kronk–Mitchem (1975) Vertex Arboricity Theorem
   (`borodin_kronk_mitchem_vertex_arboricity`)**: Every finite connected simple graph `G`
   with maximum degree at most `4` that is not `K₅` admits a vertex bipartition `S ⊔ Sᶜ`
   such that both `G.induce S` and `G.induce Sᶜ` are acyclic (used in Kostochka's Lemma 1).
-/

@[expose] public section

open SimpleGraph

namespace TotalColoring

/-! ### 1. Walk and Induced-Subgraph Connectivity Helpers -/

/-- If `A` is closed under adjacency inside `T`, then membership in `A` is invariant along any
walk whose support stays in `T`. -/
private lemma walk_stays {W : Type*} {H : SimpleGraph W} {A T : Set W}
    (hclosed : ∀ x ∈ T, ∀ y ∈ T, H.Adj x y → (x ∈ A ↔ y ∈ A))
    {u v : W} (p : H.Walk u v) (hp : ∀ z ∈ p.support, z ∈ T) :
    u ∈ A ↔ v ∈ A := by
  induction p with
  | nil => rfl
  | @cons a b _ hab q ih =>
    exact (hclosed a (hp a (by simp)) b (hp b (by simp)) hab).trans
      (ih fun z hz => hp z (by simp [hz]))

/-- If a walk `p : H.Walk u c` stays in `S` and visits `c` only once, and `C` has no edges to
`(S.erase c) \ C`, then every vertex `z ≠ c` on `p` agrees with `u` on membership in `C`. -/
private lemma walk_takeUntil_stays {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    {S C : Finset W} {c : W}
    (hclosed : ∀ x ∈ S.erase c, ∀ y ∈ S.erase c, H.Adj x y → (x ∈ C ↔ y ∈ C))
    {u : W} (p : H.Walk u c) (hp : ∀ z ∈ p.support, z ∈ S)
    (hc1 : p.support.count c = 1) :
    ∀ z ∈ p.support, z ≠ c → (u ∈ C ↔ z ∈ C) := by
  intro z hz hzc
  have hsub : ∀ w ∈ (p.takeUntil z hz).support, w ∈ S.erase c := by
    intro w hw
    refine Finset.mem_erase.mpr ⟨?_, hp w (p.support_takeUntil_subset_support hz hw)⟩
    intro hwc
    subst hwc
    have hspec := congrArg (fun q => q.support.count w) (p.take_spec hz)
    have h1 : 1 ≤ (p.takeUntil z hz).support.count w := List.count_pos_iff.mpr hw
    have htail : 1 ≤ (p.dropUntil z hz).support.tail.count w := by
      generalize hq : p.dropUntil z hz = d
      cases d with
      | nil => exact absurd rfl hzc
      | cons _ r =>
        simp only [Walk.support_cons, List.tail_cons]
        exact List.count_pos_iff.mpr (Walk.end_mem_support r)
    rw [Walk.support_append, List.count_append] at hspec
    omega
  exact walk_stays hclosed (p.takeUntil z hz) hsub

/-- Every non-trivial walk starts with an edge to a vertex in its support. -/
private lemma walk_first_adj {W : Type*} {H : SimpleGraph W} {a b : W} (p : H.Walk a b)
    (hab : a ≠ b) : ∃ x ∈ p.support, H.Adj a x := by
  cases p with
  | nil => exact absurd rfl hab
  | cons hadj _ => exact ⟨_, by simp, hadj⟩

/-- Any walk starting inside `A` and ending outside `A` crosses an edge from `A` to `Aᶜ`. -/
private lemma walk_exits {W : Type*} {H : SimpleGraph W} {A : Set W} {a b : W} (p : H.Walk a b)
    (ha : a ∈ A) (hb : b ∉ A) :
    ∃ x ∈ p.support, ∃ y ∈ p.support, x ∈ A ∧ y ∉ A ∧ H.Adj x y := by
  induction p with
  | nil => exact absurd ha hb
  | @cons v₁ v₂ _ hadj q ih =>
    by_cases hv₂ : v₂ ∈ A
    · obtain ⟨x, hx, y, hy, hxA, hyA, hxy⟩ := ih hv₂ hb
      exact ⟨x, by simp [hx], y, by simp [hy], hxA, hyA, hxy⟩
    · exact ⟨v₁, by simp, v₂, by simp, ha, hv₂, hadj⟩

/-- Any subset of `Fin k` of cardinality strictly less than `k` omits some color. -/
private lemma exists_color_avoiding {k : ℕ} (s : Finset (Fin k)) (hs : s.card < k) :
    ∃ col : Fin k, col ∉ s := by
  by_contra h
  push Not at h
  have hcard : k ≤ s.card := by
    simpa using Finset.card_le_card (fun x _ => h x : Finset.univ ⊆ s)
  omega

/-- Vertices in the support of a projected induced walk lift back to its support. -/
private lemma walk_induce_map_mem {W : Type*} {H : SimpleGraph W} {S : Set W}
    {x y : S} (q : (H.induce S).Walk x y) {z : W}
    (hz : z ∈ (q.map (Embedding.induce S).toHom).support) :
    ∃ u ∈ q.support, u.1 = z := by
  induction q with
  | @nil u =>
    simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton] at hz
    exact ⟨u, by simp, hz.symm⟩
  | @cons u v _ _ q' ih =>
    simp only [Walk.map_cons, Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact ⟨u, by simp, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := ih hz'
      exact ⟨t, by simp [ht], rfl⟩

/-- Reachability in an induced subgraph `H.induce S` is equivalent to the existence of a walk in
`H` whose support lies inside `S`. -/
lemma reachable_induce_iff {W : Type*} {H : SimpleGraph W} {S : Set W}
    {a b : W} (ha : a ∈ S) (hb : b ∈ S) :
    (H.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩ ↔
      ∃ p : H.Walk a b, ∀ z ∈ p.support, z ∈ S := by
  constructor
  · rintro ⟨p⟩
    refine ⟨p.map (Embedding.induce S).toHom, fun z hz => ?_⟩
    obtain ⟨u, _, rfl⟩ := walk_induce_map_mem p hz
    exact u.2
  · rintro ⟨p, hp⟩
    exact ⟨p.induce S hp⟩

/-- In a connected induced subgraph `H.induce U` with `r ∈ U` and `U ≠ {r}`, there exists a
vertex `w ∈ U`, `w ≠ r`, having at least one neighbor in `U` and such that `H.induce (U.erase w)`
remains connected. -/
private lemma exists_furthest_leaf {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (U : Finset W) (r : W) (hr : r ∈ U)
    (hU : (H.induce (U : Set W)).Connected) (hsing : U ≠ {r}) :
    ∃ w : {x : W // x ∈ U}, w.1 ≠ r ∧
      (∃ w' ∈ U, w' ≠ w.1 ∧ H.Adj w.1 w') ∧
      (H.induce ((U.erase w.1 : Finset W) : Set W)).Connected := by
  classical
  have hne : (Finset.univ : Finset (U : Set W)).Nonempty := ⟨⟨r, hr⟩, Finset.mem_univ _⟩
  obtain ⟨w, _, hwmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (U : Set W))
      (fun x => (H.induce (U : Set W)).dist ⟨r, hr⟩ x) hne
  have hwr : w.1 ≠ r := by
    intro heq
    have hother : ∃ x ∈ U, x ≠ r := by
      by_contra h
      push Not at h
      exact hsing (Finset.ext fun x => ⟨fun hx => by simp [h x hx], fun hx => by
        simp only [Finset.mem_singleton] at hx; exact hx ▸ hr⟩)
    obtain ⟨x, hxU, hxr⟩ := hother
    have hdist_pos : 0 < (H.induce (U : Set W)).dist ⟨r, hr⟩ ⟨x, hxU⟩ := by
      rw [Nat.pos_iff_ne_zero, SimpleGraph.dist_ne_zero_iff_ne_and_reachable]
      exact ⟨fun h => hxr (congrArg Subtype.val h).symm, hU ⟨r, hr⟩ ⟨x, hxU⟩⟩
    have hle := hwmax ⟨x, hxU⟩ (Finset.mem_univ _)
    have hweq : w = ⟨r, hr⟩ := Subtype.ext heq
    rw [hweq, SimpleGraph.dist_self] at hle
    omega
  obtain ⟨pw, _⟩ := hU.exists_walk_length_eq_dist ⟨r, hr⟩ w
  have hw_nb_in_U : ∃ w' ∈ U, w' ≠ w.1 ∧ H.Adj w.1 w' := by
    have hwne : w ≠ ⟨r, hr⟩ := fun h => hwr (congrArg Subtype.val h)
    obtain ⟨b, _, hadj⟩ := walk_first_adj pw.reverse hwne
    exact ⟨b.1, b.2, (H.ne_of_adj hadj).symm, hadj⟩
  have hU' : (H.induce ((U.erase w.1 : Finset W) : Set W)).Connected := by
    have hr' : r ∈ U.erase w.1 := Finset.mem_erase.mpr ⟨hwr.symm, hr⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨r, hr'⟩, fun ⟨x, hx⟩ => ?_⟩
    have hxU : x ∈ U := Finset.mem_of_mem_erase hx
    have hxw : x ≠ w.1 := (Finset.mem_erase.mp hx).1
    obtain ⟨px, hpx⟩ := hU.exists_walk_length_eq_dist ⟨r, hr⟩ ⟨x, hxU⟩
    have hw_not_mem : w ∉ px.support := by
      intro hwmem
      have hdist_le : (H.induce (U : Set W)).dist ⟨r, hr⟩ w ≤ (px.takeUntil w hwmem).length :=
        SimpleGraph.dist_le _
      have hlen_sum :
          (px.takeUntil w hwmem).length + (px.dropUntil w hwmem).length = px.length := by
        rw [← Walk.length_append, px.take_spec hwmem]
      have hdrop_pos : 1 ≤ (px.dropUntil w hwmem).length := by
        generalize hd : px.dropUntil w hwmem = d
        cases d with
        | nil => exact absurd rfl hxw.symm
        | cons _ _ => simp
      have hmax := hwmax ⟨x, hxU⟩ (Finset.mem_univ _)
      omega
    refine (reachable_induce_iff hr' hx).mpr ⟨px.map (Embedding.induce _).toHom, fun z hz => ?_⟩
    obtain ⟨y, hy, rfl⟩ := walk_induce_map_mem px hz
    exact Finset.mem_erase.mpr ⟨fun h => hw_not_mem (Subtype.ext h ▸ hy), y.2⟩
  exact ⟨w, hwr, hw_nb_in_U, hU'⟩

/-! ### 2. Lovász Triple Existence -/

/-- In a connected non-complete graph `H ≠ ⊤`, there exists a cherry `(r, x, y)` of three vertices
with `H.Adj r x`, `H.Adj r y`, `x ≠ y`, and `¬ H.Adj x y`. -/
lemma exists_cherry_of_ne_top {W : Type*} {H : SimpleGraph W}
    (hconn : H.Connected) (hnc : H ≠ ⊤) :
    ∃ r x y : W, H.Adj r x ∧ H.Adj r y ∧ x ≠ y ∧ ¬ H.Adj x y := by
  have hnonadj : ∃ a b : W, a ≠ b ∧ ¬ H.Adj a b := by
    by_contra h
    push Not at h
    apply hnc
    ext a b
    simp only [top_adj]
    exact ⟨H.ne_of_adj, h a b⟩
  obtain ⟨a, b, hab, hnadj⟩ := hnonadj
  obtain ⟨p, hplen⟩ := hconn.exists_walk_length_eq_dist a b
  cases p with
  | nil => exact absurd rfl hab
  | @cons _ r _ har q =>
    cases q with
    | nil => exact absurd har hnadj
    | @cons _ y _ hry q' =>
      have hay : ¬ H.Adj a y := by
        intro hay'
        let p' : H.Walk a b := Walk.cons hay' q'
        have hle : H.dist a b ≤ p'.length := SimpleGraph.dist_le p'
        simp only [Walk.length_cons, p'] at hplen hle
        omega
      have hne_ay : a ≠ y := by
        intro heq
        subst heq
        have hle : H.dist a b ≤ q'.length := SimpleGraph.dist_le q'
        simp only [Walk.length_cons] at hplen
        omega
      exact ⟨r, a, y, har.symm, hry, hne_ay, hay⟩

/-- **Lovász Triple Theorem (1975):** Every finite `2`-connected `k`-regular non-complete simple
graph with `k ≥ 3` admits a Lovász triple `(r, x, y)`: two distinct non-adjacent neighbors `x, y`
of `r` whose deletion leaves a connected graph. -/
theorem exists_lovasz_triple {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {k : ℕ} (hk : 3 ≤ k)
    (hconn : H.Connected) (hreg : H.IsRegularOfDegree k) (hnc : H ≠ ⊤)
    (h2conn : ∀ w : W, (H.induce ((Finset.univ.erase w : Finset W) : Set W)).Connected) :
    ∃ r x y : W, H.Adj r x ∧ H.Adj r y ∧ x ≠ y ∧ ¬ H.Adj x y ∧
      (H.induce (((Finset.univ.erase x).erase y : Finset W) : Set W)).Connected := by
  classical
  by_cases hcut2 : ∃ u c : W, c ∈ (Finset.univ.erase u : Finset W) ∧
      ¬ (H.induce ((((Finset.univ.erase u).erase c : Finset W) : Set W))).Connected
  · obtain ⟨u, c0, hc0S', hc0nc⟩ := hcut2
    let S' : Finset W := Finset.univ.erase u
    have hS'_conn : (H.induce (S' : Set W)).Connected := h2conn u
    let IsSep (c : W) (C : Finset W) : Prop :=
      c ∈ S' ∧ C.Nonempty ∧ C ⊆ S'.erase c ∧ (S'.erase c \ C).Nonempty ∧
        ∀ a ∈ C, ∀ b ∈ S'.erase c, H.Adj a b → b ∈ C
    have hsep_closed : ∀ c C, IsSep c C →
        ∀ x ∈ S'.erase c, ∀ y ∈ S'.erase c, H.Adj x y → (x ∈ C ↔ y ∈ C) := by
      intro c C hC x hx y hy hadj
      exact ⟨fun h => hC.2.2.2.2 x h y hy hadj, fun h => hC.2.2.2.2 y h x hx hadj.symm⟩
    have hsep_compl_conn :
        ∀ c C, IsSep c C → (H.induce ((S' \ C : Finset W) : Set W)).Connected := by
      intro c C hC
      have hc_in : c ∈ S' \ C :=
        Finset.mem_sdiff.mpr ⟨hC.1, fun h => (Finset.mem_erase.mp (hC.2.2.1 h)).1 rfl⟩
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨c, hc_in⟩, fun ⟨a, ha⟩ => ?_⟩
      have haS' : a ∈ S' := (Finset.mem_sdiff.mp ha).1
      have haC : a ∉ C := (Finset.mem_sdiff.mp ha).2
      obtain ⟨p, hp⟩ := (reachable_induce_iff haS' hC.1).mp (hS'_conn ⟨a, haS'⟩ ⟨c, hC.1⟩)
      let q := p.takeUntil c (Walk.end_mem_support p)
      have hqS' : ∀ z ∈ q.support, z ∈ S' :=
        fun z hz => hp z (p.support_takeUntil_subset_support _ hz)
      have hqC : ∀ z ∈ q.support, z ∈ S' \ C := by
        intro z hz
        refine Finset.mem_sdiff.mpr ⟨hqS' z hz, ?_⟩
        by_cases hzc : z = c
        · subst hzc; exact (Finset.mem_sdiff.mp hc_in).2
        · intro hzC
          exact haC ((walk_takeUntil_stays (hsep_closed c C hC) q hqS'
            (Walk.count_support_takeUntil_eq_one p _) z hz hzc).mpr hzC)
      exact ((reachable_induce_iff ha hc_in).mpr ⟨q, hqC⟩).symm
    have hex_sep_from_cut :
        ∀ c ∈ S', ¬ (H.induce ((S'.erase c : Finset W) : Set W)).Connected →
        ∃ C : Finset W, IsSep c C := by
      intro c hcS' hnc'
      by_cases hemp : (S'.erase c).Nonempty
      · let Gc := H.induce ((S'.erase c : Finset W) : Set W)
        obtain ⟨v0, hv0⟩ := hemp
        let K0 := Gc.connectedComponentMk ⟨v0, hv0⟩
        let C : Finset W := (S'.erase c).filter
          (fun v => ∃ h : v ∈ S'.erase c, Gc.connectedComponentMk ⟨v, h⟩ = K0)
        have hCsdiff : (S'.erase c \ C).Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
          apply hnc'
          rw [SimpleGraph.connected_iff_exists_forall_reachable]
          refine ⟨⟨v0, hv0⟩, fun ⟨x, hx⟩ => ?_⟩
          obtain ⟨_, _, hEq⟩ := Finset.mem_filter.mp (h hx)
          exact SimpleGraph.ConnectedComponent.eq.mp hEq.symm
        refine ⟨C, hcS', ⟨v0, Finset.mem_filter.mpr ⟨hv0, hv0, rfl⟩⟩, Finset.filter_subset _ _,
          hCsdiff, fun a ha b hb hadj => ?_⟩
        obtain ⟨ha', _, haK⟩ := Finset.mem_filter.mp ha
        have hEq : Gc.connectedComponentMk ⟨a, ha'⟩ = Gc.connectedComponentMk ⟨b, hb⟩ :=
          SimpleGraph.ConnectedComponent.eq.mpr ⟨Walk.cons (SimpleGraph.induce_adj.mpr hadj) .nil⟩
        exact Finset.mem_filter.mpr ⟨hb, hb, hEq.symm.trans haK⟩
      · exfalso
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hcard_er : (S'.erase c).card = 0 := by simp [hemp]
        have hcard_S'1 : S'.card ≤ 1 := by
          have := Finset.card_erase_add_one hcS'; omega
        have hle : k ≤ S'.card := by
          have hsub : H.neighborFinset u ⊆ S' := fun z hz =>
            Finset.mem_erase.mpr
              ⟨(H.ne_of_adj ((H.mem_neighborFinset u z).mp hz)).symm, Finset.mem_univ z⟩
          have := Finset.card_le_card hsub
          rwa [H.card_neighborFinset_eq_degree, hreg u] at this
        omega
    have hmin_no_cut : ∀ D : Finset W, ∀ c C, IsSep c C → C ⊆ D →
        (∀ c' C', IsSep c' C' → C' ⊆ D → C.card ≤ C'.card) →
        ∀ x ∈ C, (H.induce ((S'.erase x : Finset W) : Set W)).Connected := by
      intro D c C hC hCD hmin x hxC
      by_contra hnc'
      have hxS' : x ∈ S' := Finset.mem_of_mem_erase (hC.2.2.1 hxC)
      let Gx := H.induce ((S'.erase x : Finset W) : Set W)
      have hcomp_sub : S' \ C ⊆ S'.erase x := fun z hz =>
        Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ hxC), (Finset.mem_sdiff.mp hz).1⟩
      have hc_in : c ∈ S' \ C :=
        Finset.mem_sdiff.mpr ⟨hC.1, fun h => (Finset.mem_erase.mp (hC.2.2.1 h)).1 rfl⟩
      let K0 := Gx.connectedComponentMk ⟨c, hcomp_sub hc_in⟩
      have hex_other : ∃ y : (S'.erase x : Set W), Gx.connectedComponentMk y ≠ K0 := by
        by_contra h
        push Not at h
        apply hnc'
        rw [SimpleGraph.connected_iff_exists_forall_reachable]
        exact ⟨⟨c, hcomp_sub hc_in⟩, fun y => SimpleGraph.ConnectedComponent.eq.mp (h y).symm⟩
      obtain ⟨y, hyK⟩ := hex_other
      let C' : Finset W := (S'.erase x).filter (fun v =>
        ∃ h : v ∈ S'.erase x, Gx.connectedComponentMk ⟨v, h⟩ = Gx.connectedComponentMk y)
      have hC'sub_C : C' ⊆ C.erase x := by
        intro v hv
        obtain ⟨hv', _, hvK⟩ := Finset.mem_filter.mp hv
        refine Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv').1, ?_⟩
        by_contra hvC
        have hv_in : v ∈ S' \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hv', hvC⟩
        obtain ⟨p, hp⟩ := (reachable_induce_iff hc_in hv_in).mp
          (hsep_compl_conn c C hC ⟨c, hc_in⟩ ⟨v, hv_in⟩)
        have hreach : Gx.Reachable ⟨c, hcomp_sub hc_in⟩ ⟨v, hv'⟩ :=
          (reachable_induce_iff (hcomp_sub hc_in) hv').mpr ⟨p, fun z hz => hcomp_sub (hp z hz)⟩
        exact hyK (hvK.symm.trans (SimpleGraph.ConnectedComponent.eq.mpr hreach).symm)
      have hC'sep : IsSep x C' := by
        refine ⟨hxS', ⟨y.1, Finset.mem_filter.mpr ⟨y.2, y.2, rfl⟩⟩, Finset.filter_subset _ _,
          ⟨c, Finset.mem_sdiff.mpr ⟨hcomp_sub hc_in, fun hc' => by
            obtain ⟨_, _, hEq⟩ := Finset.mem_filter.mp hc'
            exact hyK hEq.symm⟩⟩,
          fun a ha b hb hadj => ?_⟩
        obtain ⟨ha', _, haK⟩ := Finset.mem_filter.mp ha
        have hEq : Gx.connectedComponentMk ⟨a, ha'⟩ = Gx.connectedComponentMk ⟨b, hb⟩ :=
          SimpleGraph.ConnectedComponent.eq.mpr ⟨Walk.cons (SimpleGraph.induce_adj.mpr hadj) .nil⟩
        exact Finset.mem_filter.mpr ⟨hb, hb, hEq.symm.trans haK⟩
      have hle := hmin x C' hC'sep (hC'sub_C.trans ((Finset.erase_subset x C).trans hCD))
      have hlt : C'.card < C.card :=
        (Finset.card_le_card hC'sub_C).trans_lt (Finset.card_erase_lt_of_mem hxC)
      omega
    have hu_adj_in : ∀ c C, IsSep c C → ∃ x ∈ C, H.Adj u x := by
      intro c C hC
      obtain ⟨a, haC⟩ := hC.2.1
      have hac : a ≠ c := (Finset.mem_erase.mp (hC.2.2.1 haC)).1
      have huc : u ≠ c := (Finset.mem_erase.mp hC.1).1.symm
      obtain ⟨p, hp⟩ := (reachable_induce_iff
        (Finset.mem_erase.mpr ⟨hac, Finset.mem_univ a⟩)
        (Finset.mem_erase.mpr ⟨huc, Finset.mem_univ u⟩)).mp
        (h2conn c ⟨a, Finset.mem_erase.mpr ⟨hac, Finset.mem_univ a⟩⟩
          ⟨u, Finset.mem_erase.mpr ⟨huc, Finset.mem_univ u⟩⟩)
      have huC : u ∉ C :=
        fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hC.2.2.1 h))).1 rfl
      obtain ⟨x, _, y, hy_sup, hxC, hyC, hxy⟩ := walk_exits (A := (C : Set W)) p haC huC
      by_cases hyu : y = u
      · subst hyu; exact ⟨x, hxC, hxy.symm⟩
      · exfalso
        have hyc : y ≠ c := (Finset.mem_erase.mp (hp y hy_sup)).1
        have hyS' : y ∈ S'.erase c := Finset.mem_erase.mpr
          ⟨hyc, Finset.mem_erase.mpr ⟨hyu, Finset.mem_univ y⟩⟩
        exact hyC (hC.2.2.2.2 x hxC y hyS' hxy)
    obtain ⟨C0, hC0⟩ := hex_sep_from_cut c0 hc0S' hc0nc
    let allSep := (Finset.univ : Finset (W × Finset W)).filter (fun p => IsSep p.1 p.2)
    have hall_ne : allSep.Nonempty := ⟨(c0, C0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC0⟩⟩
    obtain ⟨⟨c₁, C₁⟩, h1mem, h1min⟩ := Finset.exists_min_image allSep (fun p => p.2.card) hall_ne
    have hC₁ : IsSep c₁ C₁ := (Finset.mem_filter.mp h1mem).2
    let D : Finset W := S'.erase c₁ \ C₁
    let sepD := allSep.filter (fun p => p.2 ⊆ D)
    have hsepD_ne : sepD.Nonempty := by
      refine ⟨(c₁, D), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.Subset.refl _⟩⟩
      refine ⟨hC₁.1, hC₁.2.2.2.1, Finset.sdiff_subset, ?_, fun a ha b hb hadj => ?_⟩
      · obtain ⟨x, hx⟩ := hC₁.2.1
        exact ⟨x, Finset.mem_sdiff.mpr ⟨hC₁.2.2.1 hx, fun h => (Finset.mem_sdiff.mp h).2 hx⟩⟩
      · refine Finset.mem_sdiff.mpr ⟨hb, fun hbC₁ => ?_⟩
        exact (Finset.mem_sdiff.mp ha).2
          (hC₁.2.2.2.2 b hbC₁ a (Finset.mem_sdiff.mp ha).1 hadj.symm)
    obtain ⟨⟨c₂, C₂⟩, h2mem, h2min⟩ := Finset.exists_min_image sepD (fun p => p.2.card) hsepD_ne
    have hC₂ : IsSep c₂ C₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h2mem).1).2
    have hC₂D : C₂ ⊆ D := (Finset.mem_filter.mp h2mem).2
    obtain ⟨x, hxC₁, hux⟩ := hu_adj_in c₁ C₁ hC₁
    obtain ⟨y, hyC₂, huy⟩ := hu_adj_in c₂ C₂ hC₂
    have hyD : y ∈ D := hC₂D hyC₂
    have hxy : x ≠ y := fun h => (Finset.mem_sdiff.mp hyD).2 (h ▸ hxC₁)
    have hnxy : ¬ H.Adj x y := fun hadj =>
      (Finset.mem_sdiff.mp hyD).2 (hC₁.2.2.2.2 x hxC₁ y (Finset.mem_sdiff.mp hyD).1 hadj)
    have hx_nocut : (H.induce ((S'.erase x : Finset W) : Set W)).Connected :=
      hmin_no_cut S' c₁ C₁ hC₁ (hC₁.2.2.1.trans (Finset.erase_subset _ _))
        (fun c' C' h' _ => h1min (c', C') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)) x hxC₁
    have hy_nocut : (H.induce ((S'.erase y : Finset W) : Set W)).Connected :=
      hmin_no_cut D c₂ C₂ hC₂ hC₂D
        (fun c' C' h' hsub => h2min (c', C')
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩, hsub⟩)) y hyC₂
    have hU_conn : (H.induce (((Finset.univ.erase x).erase y : Finset W) : Set W)).Connected := by
      let U : Finset W := (Finset.univ.erase x).erase y
      have hc₁U : c₁ ∈ U := by
        have h1 : c₁ ≠ x := fun h => (Finset.mem_erase.mp (hC₁.2.2.1 hxC₁)).1 h.symm
        have h2 : c₁ ≠ y := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hyD).1).1 h.symm
        exact Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ c₁⟩⟩
      have hS'_to_c₁ : ∀ a ∈ S', ∀ (hax : a ≠ x) (hay : a ≠ y),
          (H.induce (U : Set W)).Reachable ⟨c₁, hc₁U⟩
            ⟨a, Finset.mem_erase.mpr ⟨hay, Finset.mem_erase.mpr ⟨hax, Finset.mem_univ a⟩⟩⟩ := by
        intro a haS' hax hay
        have haU : a ∈ U :=
          Finset.mem_erase.mpr ⟨hay, Finset.mem_erase.mpr ⟨hax, Finset.mem_univ a⟩⟩
        by_cases haC₁ : a ∈ C₁
        · have ha_er : a ∈ S'.erase x := Finset.mem_erase.mpr ⟨hax, haS'⟩
          have hc₁_er : c₁ ∈ S'.erase x :=
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (hC₁.2.2.1 hxC₁)).1 h.symm, hC₁.1⟩
          obtain ⟨p, hp⟩ := (reachable_induce_iff ha_er hc₁_er).mp (hx_nocut ⟨a, ha_er⟩ ⟨c₁, hc₁_er⟩)
          let q := p.takeUntil c₁ (Walk.end_mem_support p)
          have hqS' : ∀ z ∈ q.support, z ∈ S' :=
            fun z hz => Finset.mem_of_mem_erase (hp z (p.support_takeUntil_subset_support _ hz))
          have hqU : ∀ z ∈ q.support, z ∈ U := by
            intro z hz
            have hzx : z ≠ x :=
              (Finset.mem_erase.mp (hp z (p.support_takeUntil_subset_support _ hz))).1
            have hzy : z ≠ y := by
              intro heq; subst heq
              by_cases hzc : z = c₁
              · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hyD).1).1 hzc
              · have hzC₁ : z ∈ C₁ := (walk_takeUntil_stays (hsep_closed c₁ C₁ hC₁) q hqS'
                  (Walk.count_support_takeUntil_eq_one p _) z hz hzc).mp haC₁
                exact (Finset.mem_sdiff.mp hyD).2 hzC₁
            exact Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ z⟩⟩
          exact ((reachable_induce_iff haU hc₁U).mpr ⟨q, hqU⟩).symm
        · have ha_er : a ∈ S'.erase y := Finset.mem_erase.mpr ⟨hay, haS'⟩
          have hc₁_er : c₁ ∈ S'.erase y :=
            Finset.mem_erase.mpr
              ⟨fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hyD).1).1 h.symm, hC₁.1⟩
          obtain ⟨p, hp⟩ := (reachable_induce_iff ha_er hc₁_er).mp (hy_nocut ⟨a, ha_er⟩ ⟨c₁, hc₁_er⟩)
          let q := p.takeUntil c₁ (Walk.end_mem_support p)
          have hqS' : ∀ z ∈ q.support, z ∈ S' :=
            fun z hz => Finset.mem_of_mem_erase (hp z (p.support_takeUntil_subset_support _ hz))
          have hqU : ∀ z ∈ q.support, z ∈ U := by
            intro z hz
            have hzy : z ≠ y :=
              (Finset.mem_erase.mp (hp z (p.support_takeUntil_subset_support _ hz))).1
            have hzx : z ≠ x := by
              intro heq; subst heq
              by_cases hzc : z = c₁
              · exact (Finset.mem_erase.mp (hC₁.2.2.1 hxC₁)).1 hzc
              · have hzC₁ : z ∉ C₁ := fun h => haC₁ ((walk_takeUntil_stays (hsep_closed c₁ C₁ hC₁)
                  q hqS' (Walk.count_support_takeUntil_eq_one p _) z hz hzc).mpr h)
                exact hzC₁ hxC₁
            exact Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ z⟩⟩
          exact ((reachable_induce_iff haU hc₁U).mpr ⟨q, hqU⟩).symm
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨c₁, hc₁U⟩, fun ⟨a, ha⟩ => ?_⟩
      have hay : a ≠ y := (Finset.mem_erase.mp ha).1
      have hax : a ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
      by_cases hau : a = u
      · subst hau
        have hthird : ∃ z ∈ H.neighborFinset a, z ≠ x ∧ z ≠ y := by
          have hcard : 0 < (((H.neighborFinset a).erase x).erase y).card := by
            have h1 := Finset.card_erase_of_mem ((H.mem_neighborFinset a x).mpr hux)
            have h2 := Finset.card_erase_of_mem
              (Finset.mem_erase.mpr ⟨hxy.symm, (H.mem_neighborFinset a y).mpr huy⟩)
            have h3 : (H.neighborFinset a).card = k := by
              rw [H.card_neighborFinset_eq_degree, hreg a]
            omega
          obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard
          exact ⟨z, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz),
            (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1, (Finset.mem_erase.mp hz).1⟩
        obtain ⟨z, hznb, hzx, hzy⟩ := hthird
        have haz : H.Adj a z := (H.mem_neighborFinset a z).mp hznb
        have hzS' : z ∈ S' := Finset.mem_erase.mpr ⟨(H.ne_of_adj haz).symm, Finset.mem_univ z⟩
        exact (hS'_to_c₁ z hzS' hzx hzy).trans
          ⟨Walk.cons (SimpleGraph.induce_adj.mpr haz.symm) .nil⟩
      · exact hS'_to_c₁ a (Finset.mem_erase.mpr ⟨hau, Finset.mem_univ a⟩) hax hay
    exact ⟨u, x, y, hux, huy, hxy, hnxy, hU_conn⟩
  · push Not at hcut2
    obtain ⟨r, x, y, hrx, hry, hxy, hnxy⟩ := exists_cherry_of_ne_top hconn hnc
    have hy_er : y ∈ (Finset.univ.erase x : Finset W) :=
      Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
    exact ⟨r, x, y, hrx, hry, hxy, hnxy, hcut2 x y hy_er⟩

/-! ### 3. Cut-Vertex Component Decomposition Helper -/

open scoped Classical in
/-- When `w` is a cut vertex of a connected graph `H`, every component `K` of `H \ {w}`
has a vertex adjacent to `w`, `H.induce ({w} ∪ K)` is connected, and `w` has strictly smaller
degree in `H.induce ({w} ∪ K)` than in `H`. -/
private lemma cut_vertex_component_props {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hconn : H.Connected)
    (w : W) (hw : ¬ (H.induce ((Finset.univ.erase w : Finset W) : Set W)).Connected) :
    let Hw := H.induce ((Finset.univ.erase w : Finset W) : Set W)
    ∀ K : Hw.ConnectedComponent,
      let SK : Set W := {v | v = w ∨ ∃ h : v ≠ w,
        Hw.connectedComponentMk ⟨v, Finset.mem_erase.mpr ⟨h, Finset.mem_univ v⟩⟩ = K}
      (H.induce SK).Connected ∧
      (∀ z : SK, (H.induce SK).degree z ≤ H.degree z.1) ∧
      ((H.induce SK).degree ⟨w, Or.inl rfl⟩ < H.degree w) := by
  classical
  intro Hw K SK
  have hex_adj_w : ∀ K' : Hw.ConnectedComponent,
      ∃ v : {z : W // z ∈ (Finset.univ.erase w : Finset W)},
        Hw.connectedComponentMk v = K' ∧ H.Adj v.1 w := by
    intro K'
    obtain ⟨v0, hv0⟩ := K'.exists_rep
    obtain ⟨p⟩ := hconn v0.1 w
    let A : Set W := {z | ∃ h : z ≠ w,
      Hw.connectedComponentMk ⟨z, Finset.mem_erase.mpr ⟨h, Finset.mem_univ z⟩⟩ = K'}
    have hv0A : v0.1 ∈ A := ⟨(Finset.mem_erase.mp v0.2).1, hv0⟩
    have hwA : w ∉ A := fun ⟨h, _⟩ => h rfl
    obtain ⟨x, _, y, _, hxA, hyA, hxy⟩ := walk_exits p hv0A hwA
    obtain ⟨hxw, hxK⟩ := hxA
    by_cases hyw : y = w
    · subst hyw
      exact ⟨⟨x, Finset.mem_erase.mpr ⟨hxw, Finset.mem_univ x⟩⟩, hxK, hxy⟩
    · exfalso
      have hEq : Hw.connectedComponentMk ⟨x, Finset.mem_erase.mpr ⟨hxw, Finset.mem_univ x⟩⟩ =
          Hw.connectedComponentMk ⟨y, Finset.mem_erase.mpr ⟨hyw, Finset.mem_univ y⟩⟩ :=
        SimpleGraph.ConnectedComponent.eq.mpr ⟨Walk.cons (SimpleGraph.induce_adj.mpr hxy) .nil⟩
      exact hyA ⟨hyw, hEq.symm.trans hxK⟩
  have hwSK : w ∈ SK := Or.inl rfl
  have hK_conn : (H.induce SK).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨w, hwSK⟩, fun ⟨x, hx⟩ => ?_⟩
    rcases hx with rfl | ⟨hxw, hKx⟩
    · exact SimpleGraph.Reachable.refl _
    · obtain ⟨v, hvK, hvw⟩ := hex_adj_w K
      have hreach_v : Hw.Reachable v ⟨x, Finset.mem_erase.mpr ⟨hxw, Finset.mem_univ x⟩⟩ :=
        SimpleGraph.ConnectedComponent.eq.mp (hvK.trans hKx.symm)
      obtain ⟨p, hp⟩ :=
        (reachable_induce_iff v.2 (Finset.mem_erase.mpr ⟨hxw, Finset.mem_univ x⟩)).mp hreach_v
      have hpSK : ∀ z ∈ (Walk.cons hvw.symm p).support, z ∈ SK := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hwSK
        · have hz_ne : z ≠ w := (Finset.mem_erase.mp (hp z hz')).1
          have hzv : Hw.Reachable v ⟨z, hp z hz'⟩ :=
            (reachable_induce_iff v.2 (hp z hz')).mpr
              ⟨p.takeUntil z hz', fun a ha => hp a (p.support_takeUntil_subset_support hz' ha)⟩
          exact Or.inr ⟨hz_ne, (SimpleGraph.ConnectedComponent.eq.mpr hzv).symm.trans hvK⟩
      exact (reachable_induce_iff hwSK (Or.inr ⟨hxw, hKx⟩)).mpr ⟨Walk.cons hvw.symm p, hpSK⟩
  have hother_K : ∃ K' : Hw.ConnectedComponent, K' ≠ K := by
    by_contra h
    push Not at h
    apply hw
    obtain ⟨v0, _⟩ := K.exists_rep
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨v0, fun x => SimpleGraph.ConnectedComponent.eq.mp ?_⟩
    rw [h (Hw.connectedComponentMk v0), h (Hw.connectedComponentMk x)]
  obtain ⟨K', hK'ne⟩ := hother_K
  obtain ⟨v', hv'K', hv'w⟩ := hex_adj_w K'
  have hv'notSK : v'.1 ∉ SK := by
    rintro (heq | ⟨_, hK⟩)
    · exact (Finset.mem_erase.mp v'.2).1 heq
    · exact hK'ne (hv'K'.symm.trans hK)
  have hdeg_SK : ∀ z : SK, (H.induce SK).degree z ≤ H.degree z.1 := by
    intro z
    have hle : ((H.induce SK).neighborFinset z).card ≤ (H.neighborFinset z.1).card :=
      Finset.card_le_card_of_injOn Subtype.val
        (fun a ha =>
          (H.mem_neighborFinset _ _).mpr (((H.induce SK).mem_neighborFinset z a).mp ha))
        (fun _ _ _ _ h => Subtype.ext h)
    rwa [(H.induce SK).card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree] at hle
  have hdeg_w : (H.induce SK).degree ⟨w, hwSK⟩ < H.degree w := by
    have hle :
        ((H.induce SK).neighborFinset ⟨w, hwSK⟩).card ≤ ((H.neighborFinset w).erase v'.1).card :=
      Finset.card_le_card_of_injOn Subtype.val
        (fun a ha => Finset.mem_erase.mpr ⟨fun h => hv'notSK (h ▸ a.2),
          (H.mem_neighborFinset _ _).mpr
            (((H.induce SK).mem_neighborFinset ⟨w, hwSK⟩ a).mp ha)⟩)
        (fun _ _ _ _ h => Subtype.ext h)
    have hpos : 1 ≤ (H.neighborFinset w).card :=
      Finset.card_pos.mpr ⟨v'.1, (H.mem_neighborFinset w v'.1).mpr hv'w.symm⟩
    rw [(H.induce SK).card_neighborFinset_eq_degree,
      Finset.card_erase_of_mem ((H.mem_neighborFinset w v'.1).mpr hv'w.symm),
      H.card_neighborFinset_eq_degree] at hle
    rw [H.card_neighborFinset_eq_degree] at hpos
    omega
  exact ⟨hK_conn, hdeg_SK, hdeg_w⟩

/-! ### 4. Brooks' Theorem for `k ≥ 3` -/

/-- Greedy coloring extension from `Uᶜ` onto `U \ {r}` in a graph of maximum degree `≤ k`. -/
private lemma greedy_extend {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {k : ℕ} (hdeg : ∀ v, H.degree v ≤ k)
    (U : Finset W) (r : W) (hr : r ∈ U)
    (hU : (H.induce (U : Set W)).Connected)
    (c₀ : W → Fin k)
    (hc₀ : ∀ u ∉ U, ∀ v ∉ U, H.Adj u v → c₀ u ≠ c₀ v) :
    ∃ c : W → Fin k, (∀ v ∉ U, c v = c₀ v) ∧
      (∀ u ≠ r, ∀ v ≠ r, H.Adj u v → c u ≠ c v) := by
  classical
  induction hcard : U.card using Nat.strong_induction_on generalizing U c₀ with
  | ind n ih =>
    by_cases hsing : U = {r}
    · refine ⟨c₀, fun _ _ => rfl, fun u hu v hv hadj => ?_⟩
      exact hc₀ u (by simp [hsing, hu]) v (by simp [hsing, hv]) hadj
    · obtain ⟨w, hwr, hw_nb_in_U, hU'⟩ := exists_furthest_leaf H U r hr hU hsing
      have hnb_out_card : ((H.neighborFinset w.1).filter (· ∉ U)).card < k := by
        obtain ⟨w', hw'U, _, hadj⟩ := hw_nb_in_U
        have hsub : (H.neighborFinset w.1).filter (· ∉ U) ⊆ (H.neighborFinset w.1).erase w' := by
          intro z hz
          rw [Finset.mem_filter] at hz
          exact Finset.mem_erase.mpr ⟨fun h => hz.2 (h ▸ hw'U), hz.1⟩
        have h1 := Finset.card_le_card hsub
        have hpos : 1 ≤ (H.neighborFinset w.1).card :=
          Finset.card_pos.mpr ⟨w', (H.mem_neighborFinset w.1 w').mpr hadj⟩
        rw [Finset.card_erase_of_mem ((H.mem_neighborFinset w.1 w').mpr hadj),
          H.card_neighborFinset_eq_degree] at h1
        rw [H.card_neighborFinset_eq_degree] at hpos
        have := hdeg w.1
        omega
      obtain ⟨col, hcol⟩ := exists_color_avoiding
        (((H.neighborFinset w.1).filter (· ∉ U)).image c₀)
        (Finset.card_image_le.trans_lt hnb_out_card)
      let c₁ : W → Fin k := Function.update c₀ w.1 col
      have hc₁ : ∀ u ∉ U.erase w.1, ∀ v ∉ U.erase w.1, H.Adj u v → c₁ u ≠ c₁ v := by
        intro u hu v hv hadj
        have hu' : u = w.1 ∨ u ∉ U := by
          by_cases h : u = w.1
          · exact Or.inl h
          · exact Or.inr fun hU => hu (Finset.mem_erase.mpr ⟨h, hU⟩)
        have hv' : v = w.1 ∨ v ∉ U := by
          by_cases h : v = w.1
          · exact Or.inl h
          · exact Or.inr fun hU => hv (Finset.mem_erase.mpr ⟨h, hU⟩)
        rcases hu' with rfl | huU <;> rcases hv' with rfl | hvU
        · exact absurd rfl (H.ne_of_adj hadj)
        · simp only [c₁, Function.update_self, Function.update_of_ne (H.ne_of_adj hadj).symm]
          intro heq
          exact hcol (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
            ⟨(H.mem_neighborFinset _ _).mpr hadj, hvU⟩, heq.symm⟩)
        · simp only [c₁, Function.update_self, Function.update_of_ne (H.ne_of_adj hadj)]
          intro heq
          exact hcol (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
            ⟨(H.mem_neighborFinset _ _).mpr hadj.symm, huU⟩, heq⟩)
        · have huw : u ≠ w.1 := fun h => huU (h ▸ w.2)
          have hvw : v ≠ w.1 := fun h => hvU (h ▸ w.2)
          simp only [c₁, Function.update_of_ne huw, Function.update_of_ne hvw]
          exact hc₀ u huU v hvU hadj
      obtain ⟨c, hc_out, hc_prop⟩ := ih (U.erase w.1).card
        (hcard ▸ Finset.card_erase_lt_of_mem w.2) (U.erase w.1)
        (Finset.mem_erase.mpr ⟨hwr.symm, hr⟩) hU' c₁ hc₁ rfl
      refine ⟨c, fun v hv => ?_, hc_prop⟩
      have hvw : v ≠ w.1 := fun h => hv (h ▸ w.2)
      rw [hc_out v (fun h => hv (Finset.mem_of_mem_erase h))]
      simp [c₁, hvw]

private lemma colorable_of_exists_deg_lt {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {k : ℕ} (hk : 1 ≤ k) (hconn : H.Connected)
    (hdeg : ∀ v, H.degree v ≤ k) (r : W) (hr : H.degree r < k) :
    ∃ c : W → Fin k, ∀ u v, H.Adj u v → c u ≠ c v := by
  have hU : (H.induce ((Finset.univ : Finset W) : Set W)).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨r, Finset.mem_univ r⟩, fun ⟨x, hx⟩ => ?_⟩
    exact (reachable_induce_iff (Finset.mem_univ r) hx).mpr
      ⟨(hconn r x).some, fun z _ => Finset.mem_univ z⟩
  let col0 : Fin k := ⟨0, by omega⟩
  obtain ⟨c, _, hc⟩ := greedy_extend H hdeg Finset.univ r (Finset.mem_univ r) hU
    (fun _ => col0) (by simp)
  obtain ⟨col, hcol⟩ := exists_color_avoiding ((H.neighborFinset r).image c)
    (Finset.card_image_le.trans_lt (by rwa [H.card_neighborFinset_eq_degree]))
  refine ⟨Function.update c r col, fun u v hadj => ?_⟩
  by_cases hur : u = r
  · subst hur
    simp only [Function.update_self, Function.update_of_ne (H.ne_of_adj hadj).symm]
    intro h
    exact hcol (Finset.mem_image.mpr ⟨v, (H.mem_neighborFinset u v).mpr hadj, h.symm⟩)
  · by_cases hvr : v = r
    · subst hvr
      simp only [Function.update_self, Function.update_of_ne hur]
      intro h
      exact hcol (Finset.mem_image.mpr ⟨u, (H.mem_neighborFinset v u).mpr hadj.symm, h⟩)
    · simp only [Function.update_of_ne hur, Function.update_of_ne hvr]
      exact hc u hur v hvr hadj

private lemma colorable_of_lovasz_triple {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v, H.degree v ≤ k)
    {r x y : W} (hrx : H.Adj r x) (hry : H.Adj r y) (hxy : x ≠ y) (hnxy : ¬ H.Adj x y)
    (hU : (H.induce (((Finset.univ.erase x).erase y : Finset W) : Set W)).Connected) :
    ∃ c : W → Fin k, ∀ u v, H.Adj u v → c u ≠ c v := by
  let U : Finset W := (Finset.univ.erase x).erase y
  let col0 : Fin k := ⟨0, by omega⟩
  have hrU : r ∈ U := by simp [U, H.ne_of_adj hrx, H.ne_of_adj hry]
  have hc₀ : ∀ u ∉ U, ∀ v ∉ U, H.Adj u v → col0 ≠ col0 := by
    intro u hu v hv hadj
    have hu' : u = y ∨ u = x := by
      by_cases hy : u = y
      · exact Or.inl hy
      · by_cases hx : u = x
        · exact Or.inr hx
        · exact absurd (Finset.mem_erase.mpr ⟨hy, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ u⟩⟩) hu
    have hv' : v = y ∨ v = x := by
      by_cases hy : v = y
      · exact Or.inl hy
      · by_cases hx : v = x
        · exact Or.inr hx
        · exact absurd (Finset.mem_erase.mpr ⟨hy, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ v⟩⟩) hv
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact absurd rfl (H.ne_of_adj hadj)
    · exact absurd hadj.symm hnxy
    · exact absurd hadj hnxy
    · exact absurd rfl (H.ne_of_adj hadj)
  obtain ⟨c, hc_out, hc⟩ := greedy_extend H hdeg U r hrU hU (fun _ => col0) hc₀
  have hcx : c x = col0 := hc_out x (by simp [U])
  have hcy : c y = col0 := hc_out y (by simp [U])
  have himg_eq : (H.neighborFinset r).image c = ((H.neighborFinset r).erase x).image c := by
    refine Finset.Subset.antisymm (fun j hj => ?_)
      (Finset.image_subset_image (Finset.erase_subset _ _))
    rcases Finset.mem_image.mp hj with ⟨z, hz, rfl⟩
    by_cases hzx : z = x
    · subst hzx
      refine Finset.mem_image.mpr
        ⟨y, Finset.mem_erase.mpr ⟨hxy.symm, (H.mem_neighborFinset r y).mpr hry⟩, ?_⟩
      rw [hcx, hcy]
    · exact Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hzx, hz⟩, rfl⟩
  have himg_card : ((H.neighborFinset r).image c).card < k := by
    rw [himg_eq]
    have hle := Finset.card_image_le (f := c) (s := (H.neighborFinset r).erase x)
    have hpos : 1 ≤ (H.neighborFinset r).card :=
      Finset.card_pos.mpr ⟨x, (H.mem_neighborFinset r x).mpr hrx⟩
    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset r x).mpr hrx),
      H.card_neighborFinset_eq_degree] at hle
    rw [H.card_neighborFinset_eq_degree] at hpos
    have := hdeg r
    omega
  obtain ⟨col, hcol⟩ := exists_color_avoiding ((H.neighborFinset r).image c) himg_card
  refine ⟨Function.update c r col, fun u v hadj => ?_⟩
  by_cases hur : u = r
  · subst hur
    simp only [Function.update_self, Function.update_of_ne (H.ne_of_adj hadj).symm]
    intro h
    exact hcol (Finset.mem_image.mpr ⟨v, (H.mem_neighborFinset u v).mpr hadj, h.symm⟩)
  · by_cases hvr : v = r
    · subst hvr
      simp only [Function.update_self, Function.update_of_ne hur]
      intro h
      exact hcol (Finset.mem_image.mpr ⟨u, (H.mem_neighborFinset v u).mpr hadj.symm, h⟩)
    · simp only [Function.update_of_ne hur, Function.update_of_ne hvr]
      exact hc u hur v hvr hadj

/-- **Brooks' Theorem (1941)** for `k ≥ 3`: every finite simple graph with maximum degree
at most `k` and no `(k + 1)`-clique is `k`-colorable. -/
theorem brooks_theorem_cliqueFree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) (hdeg : ∀ v, G.degree v ≤ k)
    (hclique : G.CliqueFree (k + 1)) : G.Colorable k := by
  classical
  have hcomp : ∀ C : G.ConnectedComponent,
      ∃ f : C → Fin k, ∀ a b, C.toSimpleGraph.Adj a b → f a ≠ f b := by
    intro C
    have hdegC : ∀ x : C, C.toSimpleGraph.degree x ≤ k := by
      intro ⟨v, hv⟩
      have hcard : (C.toSimpleGraph.neighborFinset ⟨v, hv⟩).card = (G.neighborFinset v).card := by
        refine Finset.card_bij (fun a _ => a.1) (fun a ha => ?_)
          (fun a _ b _ h => Subtype.ext h) (fun b hb => ?_)
        · exact (G.mem_neighborFinset v a.1).mpr
            ((C.toSimpleGraph.mem_neighborFinset ⟨v, hv⟩ a).mp ha)
        · have hadj : G.Adj v b := (G.mem_neighborFinset v b).mp hb
          have hbC : b ∈ C.supp := SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp C hv hadj
          exact ⟨⟨b, hbC⟩, (C.toSimpleGraph.mem_neighborFinset ⟨v, hv⟩ ⟨b, hbC⟩).mpr hadj, rfl⟩
      rw [← C.toSimpleGraph.card_neighborFinset_eq_degree, hcard, G.card_neighborFinset_eq_degree]
      exact hdeg v
    by_cases htop : C.toSimpleGraph = ⊤
    · have hcardC : Fintype.card C ≤ k := by
        by_contra hgt
        push Not at hgt
        have hle : k + 1 ≤ (Finset.univ : Finset C).card := by rw [Finset.card_univ]; omega
        obtain ⟨s, hs⟩ := Finset.exists_subset_card_eq hle
        let sV : Finset V := s.image Subtype.val
        have hsV_card : sV.card = k + 1 := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective, hs.2]
        have hsV_clique : G.IsNClique (k + 1) sV := by
          refine ⟨fun a ha b hb hab => ?_, hsV_card⟩
          obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp hb
          have hne' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
          have hadjC : C.toSimpleGraph.Adj a' b' := by rw [htop]; exact hne'
          exact hadjC
        exact hclique sV hsV_clique
      let e := Fintype.equivFin C
      refine ⟨fun x => ⟨(e x).val, lt_of_lt_of_le (e x).isLt hcardC⟩, fun a b hab heq => ?_⟩
      have hne : a ≠ b := C.toSimpleGraph.ne_of_adj hab
      have hval : (e a).val = (e b).val := congrArg (Fin.val (n := k)) heq
      exact hne (e.injective (Fin.ext hval))
    · by_cases hregC : C.toSimpleGraph.IsRegularOfDegree k
      · by_cases hcut : ∃ w : C,
            ¬ (C.toSimpleGraph.induce ((Finset.univ.erase w : Finset C) : Set C)).Connected
        · obtain ⟨w, hw⟩ := hcut
          let H := C.toSimpleGraph
          let col0 : Fin k := ⟨0, by omega⟩
          let Hw := H.induce ((Finset.univ.erase w : Finset C) : Set C)
          have hcolor_comp : ∀ K : Hw.ConnectedComponent,
              ∃ cK : {v : C // v = w ∨ ∃ h : v ≠ w,
                Hw.connectedComponentMk ⟨v, Finset.mem_erase.mpr ⟨h, Finset.mem_univ v⟩⟩ = K} → Fin k,
                cK ⟨w, Or.inl rfl⟩ = col0 ∧
                ∀ a b, H.Adj a.1 b.1 → cK a ≠ cK b := by
            intro K
            obtain ⟨hK_conn, hdeg_SK, hdeg_w⟩ :=
              cut_vertex_component_props H C.connected_toSimpleGraph w hw K
            obtain ⟨c0, hc0⟩ := colorable_of_exists_deg_lt _ (by omega) hK_conn
              (fun z => (hdeg_SK z).trans (hdegC z.1)) ⟨w, Or.inl rfl⟩
              (lt_of_lt_of_le hdeg_w (hdegC w))
            let perm := Equiv.swap (c0 ⟨w, Or.inl rfl⟩) col0
            exact ⟨fun z => perm (c0 z), Equiv.swap_apply_left _ _, fun a b hadj heq =>
              hc0 a b hadj (perm.injective heq)⟩
          choose cK hcKw hcKprop using hcolor_comp
          have htrans : ∀ {K₁ K₂ : Hw.ConnectedComponent} (h : K₁ = K₂) (x : C)
              (hx₁ : x = w ∨ ∃ hx : x ≠ w,
                Hw.connectedComponentMk ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩ = K₁),
              cK K₁ ⟨x, hx₁⟩ = cK K₂ ⟨x, h ▸ hx₁⟩ := by
            rintro _ _ rfl _ _; rfl
          refine ⟨fun v => if h : v = w then col0 else
            cK (Hw.connectedComponentMk ⟨v, Finset.mem_erase.mpr ⟨h, Finset.mem_univ v⟩⟩)
              ⟨v, Or.inr ⟨h, rfl⟩⟩, fun u v hadj => ?_⟩
          by_cases huw : u = w
          · subst huw
            have hvw : v ≠ u := (H.ne_of_adj hadj).symm
            simp only [↓reduceDIte, hvw]
            let Kv := Hw.connectedComponentMk ⟨v, Finset.mem_erase.mpr ⟨hvw, Finset.mem_univ v⟩⟩
            rw [← hcKw Kv]
            exact hcKprop Kv ⟨u, Or.inl rfl⟩ ⟨v, Or.inr ⟨hvw, rfl⟩⟩ hadj
          · by_cases hvw : v = w
            · subst hvw
              simp only [↓reduceDIte, huw]
              let Ku := Hw.connectedComponentMk ⟨u, Finset.mem_erase.mpr ⟨huw, Finset.mem_univ u⟩⟩
              rw [← hcKw Ku]
              exact hcKprop Ku ⟨u, Or.inr ⟨huw, rfl⟩⟩ ⟨v, Or.inl rfl⟩ hadj
            · simp only [huw, hvw, ↓reduceDIte]
              have hEq : Hw.connectedComponentMk ⟨v, Finset.mem_erase.mpr ⟨hvw, Finset.mem_univ v⟩⟩ =
                  Hw.connectedComponentMk ⟨u, Finset.mem_erase.mpr ⟨huw, Finset.mem_univ u⟩⟩ :=
                SimpleGraph.ConnectedComponent.eq.mpr
                  ⟨Walk.cons (SimpleGraph.induce_adj.mpr hadj.symm) .nil⟩
              rw [htrans hEq v (Or.inr ⟨hvw, rfl⟩)]
              exact hcKprop _ ⟨u, Or.inr ⟨huw, rfl⟩⟩ ⟨v, hEq ▸ Or.inr ⟨hvw, rfl⟩⟩ hadj
        · push Not at hcut
          obtain ⟨r, x, y, hrx, hry, hxy, hnxy, hU⟩ :=
            exists_lovasz_triple C.toSimpleGraph hk C.connected_toSimpleGraph hregC htop hcut
          exact colorable_of_lovasz_triple C.toSimpleGraph (by omega) hdegC hrx hry hxy hnxy hU
      · have hlt : ∃ r : C, C.toSimpleGraph.degree r < k := by
          by_contra h
          push Not at h
          exact hregC fun v => le_antisymm (hdegC v) (h v)
        obtain ⟨r, hr⟩ := hlt
        exact colorable_of_exists_deg_lt C.toSimpleGraph (by omega)
          C.connected_toSimpleGraph hdegC r hr
  choose f hf using hcomp
  have htrans : ∀ {C₁ C₂ : G.ConnectedComponent} (h : C₁ = C₂) (x : V) (hx : x ∈ C₁.supp),
      f C₁ ⟨x, hx⟩ = f C₂ ⟨x, h ▸ hx⟩ := by
    rintro _ _ rfl _ _; rfl
  refine ⟨⟨fun v => f (G.connectedComponentMk v) ⟨v, rfl⟩, fun {u v} hadj => ?_⟩⟩
  have hEq : G.connectedComponentMk v = G.connectedComponentMk u :=
    SimpleGraph.ConnectedComponent.eq.mpr ⟨Walk.cons hadj.symm .nil⟩
  rw [htrans hEq v rfl]
  exact hf (G.connectedComponentMk u) ⟨u, rfl⟩
    ⟨v, hEq ▸ (rfl : v ∈ (G.connectedComponentMk v).supp)⟩ hadj

/-- Specialized Brooks' Theorem for `Δ ≤ 3`: every finite simple graph with maximum degree
at most `3` and no `K₄` subgraph is properly `3`-colorable. -/
theorem brooks_maxDegree_le_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 3) (hnoK4 : G.CliqueFree 4) :
    ∃ c : V → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v := by
  obtain ⟨col⟩ := brooks_theorem_cliqueFree G (le_refl 3) hdeg hnoK4
  exact ⟨col, fun _ _ h => col.valid h⟩

/-! ### 5. Acyclicity & Vertex-Arboricity Helpers -/

/-- Splitting a cycle based at `w` yields two distinct neighbors `a, b` of `w` joined by a walk
`p` avoiding `w` whose support contains every vertex of the cycle other than `w`. -/
private lemma cycle_at_split {W : Type*} {H : SimpleGraph W} {w : W}
    (c : H.Walk w w) (hc : c.IsCycle) :
    ∃ (a b : W) (p : H.Walk b a),
      H.Adj w a ∧ H.Adj w b ∧ a ≠ b ∧ w ∉ p.support ∧
      ∀ z ∈ c.support, z = w ∨ z ∈ p.support := by
  have h3 : 3 ≤ c.length := hc.three_le_length
  cases c with
  | nil => simp at h3
  | @cons _ a _ hwa q =>
    have hq_nodup : q.support.Nodup := hc.support_nodup
    have hq_len : 2 ≤ q.length := by simp only [Walk.length_cons] at h3; omega
    have hqr_nodup : q.reverse.support.Nodup := by
      rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hq_nodup
    have hqr_len : 2 ≤ q.reverse.length := by rwa [Walk.length_reverse]
    generalize hr_eq : q.reverse = qr at hqr_nodup hqr_len
    cases qr with
    | nil => simp at hqr_len
    | @cons _ b _ hwb p =>
      simp only [Walk.support_cons, List.nodup_cons] at hqr_nodup
      have hw_not_p : w ∉ p.support := hqr_nodup.1
      have hp_len : 1 ≤ p.length := by simp only [Walk.length_cons] at hqr_len; omega
      have hab : a ≠ b := by
        intro h
        subst h
        cases p with
        | nil => simp at hp_len
        | @cons _ x _ _ p' =>
          have hp_nodup := hqr_nodup.2
          simp only [Walk.support_cons, List.nodup_cons] at hp_nodup
          exact hp_nodup.1 (Walk.end_mem_support p')
      refine ⟨a, b, p, hwa, hwb, hab, hw_not_p, fun z hz => ?_⟩
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Or.inl rfl
      · have hzr : z ∈ q.reverse.support := by
          rw [Walk.support_reverse, List.mem_reverse]; exact hz
        rw [hr_eq, Walk.support_cons, List.mem_cons] at hzr
        exact hzr

private lemma walk_map_induce_eq {W : Type*} {H : SimpleGraph W} (A : Set W)
    {u v : W} (w : H.Walk u v) (hw : ∀ x ∈ w.support, x ∈ A) :
    (w.induce A hw).map (Embedding.induce A).toHom = w := by
  induction w with
  | nil => rfl
  | @cons a b c hab q ih =>
    simp only [Walk.induce_cons, Walk.map_cons]
    congr 1
    exact ih fun x hx => hw x (by simp [hx])

/-- A cycle in `H.induce B` whose support is contained in `A ⊆ B` contradicts `(H.induce A).IsAcyclic`. -/
private lemma not_cycle_in_acyclic_subset {W : Type*} {H : SimpleGraph W} {A B : Set W}
    (hA : (H.induce A).IsAcyclic) {v : B} (c : (H.induce B).Walk v v) (hc : c.IsCycle)
    (hsub : ∀ z ∈ c.support, z.1 ∈ A) : False := by
  let cH : H.Walk v.1 v.1 := c.map (Embedding.induce B).toHom
  have hcH_mem : ∀ x ∈ cH.support, x ∈ A := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := walk_induce_map_mem c hx
    exact hsub u hu
  let cA : (H.induce A).Walk ⟨v.1, hsub v (Walk.start_mem_support c)⟩
      ⟨v.1, hsub v (Walk.start_mem_support c)⟩ := cH.induce A hcH_mem
  have hmapA : cA.map (Embedding.induce A).toHom = cH := walk_map_induce_eq A cH hcH_mem
  have hmap_cyc : ∀ {S : Set W} {u : S} (w : (H.induce S).Walk u u),
      w.IsCycle ↔ (w.map (Embedding.induce S).toHom).IsCycle := by
    intro S u w
    constructor
    · exact fun h => h.map (Embedding.induce (G := H) S).injective
    · intro hm
      rw [Walk.isCycle_def] at hm ⊢
      refine ⟨?_, ?_, ?_⟩
      · rw [Walk.isTrail_def] at hm ⊢
        rw [Walk.edges_map] at hm
        exact List.Nodup.of_map _ hm.1
      · intro hnil
        exact hm.2.1 (by simp [hnil])
      · rw [Walk.support_map] at hm
        have htail : (List.map (⇑(Embedding.induce (G := H) S).toHom) w.support).tail =
            List.map (⇑(Embedding.induce (G := H) S).toHom) w.support.tail := by
          cases w.support <;> rfl
        rw [htail] at hm
        exact List.Nodup.of_map _ hm.2.2
  have hcH_cyc : cH.IsCycle := (hmap_cyc c).mp hc
  have hcA_cyc : cA.IsCycle := (hmap_cyc cA).mpr (hmapA.symm ▸ hcH_cyc)
  exact hA cA hcA_cyc

/-- Adding a vertex `w` with at most one neighbor in `A` preserves acyclicity of `H.induce A`. -/
private lemma isAcyclic_insert_of_le_one_nb {W : Type*} {H : SimpleGraph W}
    {A : Set W} (hA : (H.induce A).IsAcyclic) (w : W)
    (hle : ∀ a ∈ A, ∀ b ∈ A, H.Adj w a → H.Adj w b → a = b) :
    (H.induce (insert w A)).IsAcyclic := by
  classical
  intro v c hc
  let w₀ : ↥(insert w A) := ⟨w, Set.mem_insert w A⟩
  by_cases hw : w₀ ∈ c.support
  · let c' := c.rotate w₀ hw
    have hc' : c'.IsCycle := (Walk.isCycle_rotate hw).mpr hc
    obtain ⟨a, b, _, hwa, hwb, hab, _, _⟩ := cycle_at_split c' hc'
    have haA : a.1 ∈ A := by
      rcases a.2 with h | h
      · have hwa' : H.Adj w a.1 := hwa; rw [h] at hwa'; exact absurd hwa' (H.loopless.irrefl w)
      · exact h
    have hbA : b.1 ∈ A := by
      rcases b.2 with h | h
      · have hwb' : H.Adj w b.1 := hwb; rw [h] at hwb'; exact absurd hwb' (H.loopless.irrefl w)
      · exact h
    exact hab (Subtype.ext (hle a.1 haA b.1 hbA hwa hwb))
  · exact not_cycle_in_acyclic_subset hA c hc fun z hz => by
      rcases z.2 with h | h
      · have hzeq : z = w₀ := Subtype.ext h
        exact absurd (hzeq ▸ hz) hw
      · exact h

private lemma walk_first_step {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : 0 < p.length) :
    ∃ (b : V) (hub : G.Adj u b) (q : G.Walk b v), p = Walk.cons hub q := by
  cases p with
  | nil => simp at hp
  | @cons _ b _ hub q => exact ⟨b, hub, q, rfl⟩

/-- Adding a vertex `w ∉ A` with at most one neighbor in `A` cannot connect two vertices
`x, y ∈ A` that were previously in different connected components of `H.induce A`. -/
private lemma not_reachable_insert_of_le_one_nb {W : Type*} {H : SimpleGraph W}
    {A : Set W} {x y : W} (hxA : x ∈ A) (hyA : y ∈ A)
    (hnot : ¬ (H.induce A).Reachable ⟨x, hxA⟩ ⟨y, hyA⟩)
    (w : W) (hwA : w ∉ A)
    (hle : ∀ a ∈ A, ∀ b ∈ A, H.Adj w a → H.Adj w b → a = b) :
    ¬ (H.induce (insert w A)).Reachable ⟨x, Set.mem_insert_of_mem w hxA⟩
        ⟨y, Set.mem_insert_of_mem w hyA⟩ := by
  classical
  rintro ⟨p⟩
  let q := p.toPath
  have hq : q.1.IsPath := q.2
  let w₀ : ↥(insert w A) := ⟨w, Set.mem_insert w A⟩
  by_cases hw : w₀ ∈ q.1.support
  · let p₁ := q.1.takeUntil w₀ hw
    let p₂ := q.1.dropUntil w₀ hw
    have hxw : x ≠ w := fun h => hwA (h ▸ hxA)
    have hyw : y ≠ w := fun h => hwA (h ▸ hyA)
    have hspec := q.1.take_spec hw
    have hsup_eq : q.1.support = p₁.support ++ p₂.support.tail := by
      rw [← hspec, Walk.support_append]
    have hnodup : (p₁.support ++ p₂.support.tail).Nodup := hsup_eq ▸ hq.support_nodup
    have hp₁r_len : 0 < p₁.reverse.length := by
      rw [Walk.length_reverse]
      by_contra h0
      have hlen0 : p₁.length = 0 := by omega
      exact hxw (congrArg Subtype.val (Walk.eq_of_length_eq_zero hlen0))
    have hp₂_len : 0 < p₂.length := by
      by_contra h0
      have hlen0 : p₂.length = 0 := by omega
      exact hyw (congrArg Subtype.val (Walk.eq_of_length_eq_zero hlen0)).symm
    obtain ⟨a, hwa, r₁, h1_eq⟩ := walk_first_step p₁.reverse hp₁r_len
    obtain ⟨b, hwb, r₂, h2_eq⟩ := walk_first_step p₂ hp₂_len
    have haA : a.1 ∈ A := by
      rcases a.2 with h | h
      · have hwa' : H.Adj w a.1 := hwa; rw [h] at hwa'; exact absurd hwa' (H.loopless.irrefl w)
      · exact h
    have hbA : b.1 ∈ A := by
      rcases b.2 with h | h
      · have hwb' : H.Adj w b.1 := hwb; rw [h] at hwb'; exact absurd hwb' (H.loopless.irrefl w)
      · exact h
    have hab : a = b := Subtype.ext (hle a.1 haA b.1 hbA hwa hwb)
    have ha_in_p₁ : a ∈ p₁.support := by
      have : a ∈ p₁.reverse.support := by rw [h1_eq]; simp
      rwa [Walk.support_reverse, List.mem_reverse] at this
    have ha_in_p₂tail : a ∈ p₂.support.tail := by
      rw [h2_eq, Walk.support_cons, List.tail_cons, hab]
      exact Walk.start_mem_support r₂
    exact List.disjoint_of_nodup_append hnodup ha_in_p₁ ha_in_p₂tail
  · apply hnot
    refine (reachable_induce_iff hxA hyA).mpr ⟨q.1.map (Embedding.induce _).toHom, fun z hz => ?_⟩
    obtain ⟨u, hu, rfl⟩ := walk_induce_map_mem q.1 hz
    rcases u.2 with h | h
    · have hueq : u = w₀ := Subtype.ext h
      exact absurd (hueq ▸ hu) hw
    · exact h

/-- Adding a vertex `r ∉ V₁` whose neighbors in `V₁` are contained in `{x, y}` (where `x, y ∈ V₁`
are not reachable from each other in `H.induce V₁`) preserves acyclicity of `H.induce V₁`. -/
private lemma isAcyclic_insert_of_nonreachable_pair {W : Type*} {H : SimpleGraph W}
    {V₁ : Set W} (hV₁ : (H.induce V₁).IsAcyclic)
    {x y : W} (hx : x ∈ V₁) (hy : y ∈ V₁)
    (hnot : ¬ (H.induce V₁).Reachable ⟨x, hx⟩ ⟨y, hy⟩)
    (r : W) (hsub : ∀ z ∈ V₁, H.Adj r z → z = x ∨ z = y) :
    (H.induce (insert r V₁)).IsAcyclic := by
  classical
  intro v c hc
  let r₀ : ↥(insert r V₁) := ⟨r, Set.mem_insert r V₁⟩
  by_cases hr : r₀ ∈ c.support
  · let c' := c.rotate r₀ hr
    have hc' : c'.IsCycle := (Walk.isCycle_rotate hr).mpr hc
    obtain ⟨a, b, p, hra, hrb, hab, hr_not_p, _⟩ := cycle_at_split c' hc'
    have haV : a.1 ∈ V₁ := by
      rcases a.2 with h | h
      · have hra' : H.Adj r a.1 := hra; rw [h] at hra'; exact absurd hra' (H.loopless.irrefl r)
      · exact h
    have hbV : b.1 ∈ V₁ := by
      rcases b.2 with h | h
      · have hrb' : H.Adj r b.1 := hrb; rw [h] at hrb'; exact absurd hrb' (H.loopless.irrefl r)
      · exact h
    have hab_reach : (H.induce V₁).Reachable ⟨b.1, hbV⟩ ⟨a.1, haV⟩ := by
      refine (reachable_induce_iff hbV haV).mpr ⟨p.map (Embedding.induce _).toHom, fun z hz => ?_⟩
      obtain ⟨u, hu, rfl⟩ := walk_induce_map_mem p hz
      rcases u.2 with h | h
      · have hueq : u = r₀ := Subtype.ext h
        exact absurd (hueq ▸ hu) hr_not_p
      · exact h
    rcases hsub a.1 haV hra with ha_eq | ha_eq <;> rcases hsub b.1 hbV hrb with hb_eq | hb_eq
    · exact hab (Subtype.ext (ha_eq.trans hb_eq.symm))
    · have h1 : (⟨b.1, hbV⟩ : V₁) = ⟨y, hy⟩ := Subtype.ext hb_eq
      have h2 : (⟨a.1, haV⟩ : V₁) = ⟨x, hx⟩ := Subtype.ext ha_eq
      rw [h1, h2] at hab_reach
      exact hnot hab_reach.symm
    · have h1 : (⟨b.1, hbV⟩ : V₁) = ⟨x, hx⟩ := Subtype.ext hb_eq
      have h2 : (⟨a.1, haV⟩ : V₁) = ⟨y, hy⟩ := Subtype.ext ha_eq
      rw [h1, h2] at hab_reach
      exact hnot hab_reach
    · exact hab (Subtype.ext (ha_eq.trans hb_eq.symm))
  · exact not_cycle_in_acyclic_subset hV₁ c hc fun z hz => by
      rcases z.2 with h | h
      · have hzeq : z = r₀ := Subtype.ext h
        exact absurd (hzeq ▸ hz) hr
      · exact h

/-- Greedy vertex-arboricity extension on a connected subset `U` rooted at `r` in a graph of
maximum degree `≤ 4`: extends an acyclic bipartition `(A₀, B₀)` of `Uᶜ` to an acyclic bipartition
`(A, B)` of `V \ {r}` while preserving non-reachability of any given pair `(x, y)` in `A₀`. -/
private lemma greedy_extend_arboricity {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hdeg : ∀ v, H.degree v ≤ 4)
    (U : Finset W) (r : W) (hr : r ∈ U)
    (hU : (H.induce (U : Set W)).Connected)
    (A₀ B₀ : Finset W)
    (hdisj₀ : Disjoint A₀ B₀)
    (hcov₀ : ∀ v, v ∉ U ↔ v ∈ A₀ ∨ v ∈ B₀)
    (hA₀ : (H.induce (A₀ : Set W)).IsAcyclic)
    (hB₀ : (H.induce (B₀ : Set W)).IsAcyclic)
    (P : Finset W → Prop)
    (hP₀ : P A₀)
    (hP_step : ∀ (A : Finset W) (w : W), P A → w ∉ A →
      (∀ a ∈ A, ∀ b ∈ A, H.Adj w a → H.Adj w b → a = b) → P (insert w A)) :
    ∃ A B : Finset W,
      A₀ ⊆ A ∧ B₀ ⊆ B ∧ Disjoint A B ∧
      (∀ v, v ≠ r ↔ v ∈ A ∨ v ∈ B) ∧
      (H.induce (A : Set W)).IsAcyclic ∧
      (H.induce (B : Set W)).IsAcyclic ∧
      P A := by
  classical
  induction hcard : U.card using Nat.strong_induction_on generalizing U A₀ B₀ with
  | ind n ih =>
    by_cases hsing : U = {r}
    · refine ⟨A₀, B₀, Finset.Subset.refl _, Finset.Subset.refl _, hdisj₀, ?_, hA₀, hB₀, hP₀⟩
      intro v
      rw [← hcov₀ v, hsing, Finset.mem_singleton]
    · obtain ⟨w, hwr, hw_nb_in_U, hU'⟩ := exists_furthest_leaf H U r hr hU hsing
      have hw_notA : w.1 ∉ A₀ := fun h => ((hcov₀ w.1).mpr (Or.inl h)) w.2
      have hw_notB : w.1 ∉ B₀ := fun h => ((hcov₀ w.1).mpr (Or.inr h)) w.2
      have hnb_out_le : ((H.neighborFinset w.1).filter (· ∉ U)).card ≤ 3 := by
        obtain ⟨w', hw'U, _, hadj⟩ := hw_nb_in_U
        have hsub : (H.neighborFinset w.1).filter (· ∉ U) ⊆ (H.neighborFinset w.1).erase w' := by
          intro z hz
          rw [Finset.mem_filter] at hz
          exact Finset.mem_erase.mpr ⟨fun h => hz.2 (h ▸ hw'U), hz.1⟩
        have h1 := Finset.card_le_card hsub
        have hpos : 1 ≤ (H.neighborFinset w.1).card :=
          Finset.card_pos.mpr ⟨w', (H.mem_neighborFinset w.1 w').mpr hadj⟩
        rw [Finset.card_erase_of_mem ((H.mem_neighborFinset w.1 w').mpr hadj),
          H.card_neighborFinset_eq_degree] at h1
        rw [H.card_neighborFinset_eq_degree] at hpos
        have := hdeg w.1
        omega
      let nbA := (H.neighborFinset w.1).filter (· ∈ A₀)
      let nbB := (H.neighborFinset w.1).filter (· ∈ B₀)
      have hnb_sum : nbA.card + nbB.card ≤ 3 := by
        have hdisj_nb : Disjoint nbA nbB := by
          rw [Finset.disjoint_left]
          intro z hzA hzB
          exact Finset.disjoint_left.mp hdisj₀ (Finset.mem_filter.mp hzA).2
            (Finset.mem_filter.mp hzB).2
        have hsub : nbA ∪ nbB ⊆ (H.neighborFinset w.1).filter (· ∉ U) := by
          intro z hz
          rcases Finset.mem_union.mp hz with hzA | hzB
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzA).1,
              (hcov₀ z).mpr (Or.inl (Finset.mem_filter.mp hzA).2)⟩
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzB).1,
              (hcov₀ z).mpr (Or.inr (Finset.mem_filter.mp hzB).2)⟩
        rw [← Finset.card_union_of_disjoint hdisj_nb]
        exact (Finset.card_le_card hsub).trans hnb_out_le
      by_cases hA1 : nbA.card ≤ 1
      · have hleA : ∀ a ∈ A₀, ∀ b ∈ A₀, H.Adj w.1 a → H.Adj w.1 b → a = b := by
          intro a ha b hb hwa hwb
          exact Finset.card_le_one.mp hA1 a
            (Finset.mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr hwa, ha⟩) b
            (Finset.mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr hwb, hb⟩)
        have hA₁ : (H.induce ((insert w.1 A₀ : Finset W) : Set W)).IsAcyclic := by
          rw [Finset.coe_insert]
          exact isAcyclic_insert_of_le_one_nb hA₀ w.1 fun a ha b hb => hleA a ha b hb
        have hcov₁ : ∀ v, v ∉ U.erase w.1 ↔ v ∈ insert w.1 A₀ ∨ v ∈ B₀ := by
          intro v
          simp only [Finset.mem_erase, not_and, Finset.mem_insert]
          by_cases hvw : v = w.1
          · subst hvw; simp
          · simp [hvw, hcov₀ v]
        obtain ⟨A, B, hAsub, hBsub, hdisj, hcov, hA, hB, hPA⟩ := ih (U.erase w.1).card
          (hcard ▸ Finset.card_erase_lt_of_mem w.2) (U.erase w.1)
          (Finset.mem_erase.mpr ⟨hwr.symm, hr⟩) hU' (insert w.1 A₀) B₀
          (Finset.disjoint_insert_left.mpr ⟨hw_notB, hdisj₀⟩) hcov₁ hA₁ hB₀
          (hP_step A₀ w.1 hP₀ hw_notA hleA) rfl
        exact ⟨A, B, (Finset.subset_insert _ _).trans hAsub, hBsub, hdisj, hcov, hA, hB, hPA⟩
      · have hB1 : nbB.card ≤ 1 := by omega
        have hleB : ∀ a ∈ B₀, ∀ b ∈ B₀, H.Adj w.1 a → H.Adj w.1 b → a = b := by
          intro a ha b hb hwa hwb
          exact Finset.card_le_one.mp hB1 a
            (Finset.mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr hwa, ha⟩) b
            (Finset.mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr hwb, hb⟩)
        have hB₁ : (H.induce ((insert w.1 B₀ : Finset W) : Set W)).IsAcyclic := by
          rw [Finset.coe_insert]
          exact isAcyclic_insert_of_le_one_nb hB₀ w.1 fun a ha b hb => hleB a ha b hb
        have hcov₁ : ∀ v, v ∉ U.erase w.1 ↔ v ∈ A₀ ∨ v ∈ insert w.1 B₀ := by
          intro v
          simp only [Finset.mem_erase, not_and, Finset.mem_insert]
          by_cases hvw : v = w.1
          · subst hvw; simp
          · simp [hvw, hcov₀ v]
        obtain ⟨A, B, hAsub, hBsub, hdisj, hcov, hA, hB, hPA⟩ := ih (U.erase w.1).card
          (hcard ▸ Finset.card_erase_lt_of_mem w.2) (U.erase w.1)
          (Finset.mem_erase.mpr ⟨hwr.symm, hr⟩) hU' A₀ (insert w.1 B₀)
          (Finset.disjoint_insert_right.mpr ⟨hw_notA, hdisj₀⟩) hcov₁ hA₀ hB₁ hP₀ rfl
        exact ⟨A, B, hAsub, (Finset.subset_insert _ _).trans hBsub, hdisj, hcov, hA, hB, hPA⟩

/-- Convert a disjoint cover `A ⊔ B = univ` with acyclic induced subgraphs into the `S / Sᶜ`
formulation. -/
private lemma arboricity_of_finset_partition {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (A B : Finset W) (hdisj : Disjoint A B) (hcov : ∀ v : W, v ∈ A ∨ v ∈ B)
    (hA : (H.induce (A : Set W)).IsAcyclic) (hB : (H.induce (B : Set W)).IsAcyclic) :
    ∃ S : Set W, (H.induce S).IsAcyclic ∧ (H.induce Sᶜ).IsAcyclic := by
  have hcompl : ((A : Set W)ᶜ) = (B : Set W) := by
    ext v
    simp only [Set.mem_compl_iff, Finset.mem_coe]
    constructor
    · intro hv; exact (hcov v).resolve_left hv
    · intro hvB hvA; exact Finset.disjoint_left.mp hdisj hvA hvB
  exact ⟨(A : Set W), hA, hcompl ▸ hB⟩

/-- Connected graph with `Δ ≤ 4` and at least one vertex `r` of degree `≤ 3` has vertex
arboricity at most `2`. -/
private lemma arboricity_of_exists_deg_lt {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hconn : H.Connected)
    (hdeg : ∀ v, H.degree v ≤ 4) (r : W) (hr : H.degree r ≤ 3) :
    ∃ S : Set W, (H.induce S).IsAcyclic ∧ (H.induce Sᶜ).IsAcyclic := by
  classical
  have hU : (H.induce ((Finset.univ : Finset W) : Set W)).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨r, Finset.mem_univ r⟩, fun ⟨x, hx⟩ => ?_⟩
    exact (reachable_induce_iff (Finset.mem_univ r) hx).mpr
      ⟨(hconn r x).some, fun z _ => Finset.mem_univ z⟩
  have hemp : (H.induce ((∅ : Finset W) : Set W)).IsAcyclic := by
    intro v _ _; exact (Finset.notMem_empty v.1 v.2).elim
  obtain ⟨A, B, _, _, hdisj, hcov, hA, hB, _⟩ := greedy_extend_arboricity H hdeg
    Finset.univ r (Finset.mem_univ r) hU ∅ ∅ (Finset.disjoint_empty_left _)
    (by simp) hemp hemp (fun _ => True) trivial (fun _ _ _ _ _ => trivial)
  have hrA : r ∉ A := fun h => ((hcov r).mpr (Or.inl h)) rfl
  have hrB : r ∉ B := fun h => ((hcov r).mpr (Or.inr h)) rfl
  let nbA := (H.neighborFinset r).filter (· ∈ A)
  let nbB := (H.neighborFinset r).filter (· ∈ B)
  have hsum : nbA.card + nbB.card ≤ 3 := by
    have hdisj_nb : Disjoint nbA nbB := by
      rw [Finset.disjoint_left]
      intro z hzA hzB
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hzA).2 (Finset.mem_filter.mp hzB).2
    rw [← Finset.card_union_of_disjoint hdisj_nb]
    calc (nbA ∪ nbB).card ≤ (H.neighborFinset r).card :=
          Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      _ = H.degree r := H.card_neighborFinset_eq_degree r
      _ ≤ 3 := hr
  by_cases hA1 : nbA.card ≤ 1
  · have hA' : (H.induce ((insert r A : Finset W) : Set W)).IsAcyclic := by
      rw [Finset.coe_insert]
      refine isAcyclic_insert_of_le_one_nb hA r fun a ha b hb hra hrb => ?_
      exact Finset.card_le_one.mp hA1 a
        (Finset.mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr hra, ha⟩) b
        (Finset.mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr hrb, hb⟩)
    exact arboricity_of_finset_partition (insert r A) B
      (Finset.disjoint_insert_left.mpr ⟨hrB, hdisj⟩)
      (fun v => if h : v = r then Or.inl (h ▸ Finset.mem_insert_self r A)
        else (hcov v).mp h |>.imp (Finset.mem_insert_of_mem) id)
      hA' hB
  · have hB1 : nbB.card ≤ 1 := by omega
    have hB' : (H.induce ((insert r B : Finset W) : Set W)).IsAcyclic := by
      rw [Finset.coe_insert]
      refine isAcyclic_insert_of_le_one_nb hB r fun a ha b hb hra hrb => ?_
      exact Finset.card_le_one.mp hB1 a
        (Finset.mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr hra, ha⟩) b
        (Finset.mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr hrb, hb⟩)
    exact arboricity_of_finset_partition A (insert r B)
      (Finset.disjoint_insert_right.mpr ⟨hrA, hdisj⟩)
      (fun v => if h : v = r then Or.inr (h ▸ Finset.mem_insert_self r B)
        else (hcov v).mp h |>.imp id (Finset.mem_insert_of_mem))
      hA hB'

/-- **Borodin (1976) / Kronk–Mitchem (1975) Vertex Arboricity Theorem:**
Every finite connected simple graph `G` with maximum degree at most `4` that is not `K₅`
(`¬ (G = ⊤ ∧ Fintype.card V = 5)`) can be vertex-partitioned into two induced forests. -/
theorem borodin_kronk_mitchem_vertex_arboricity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ 4)
    (hnotK5 : ¬ (G = ⊤ ∧ Fintype.card V = 5)) :
    ∃ S : Set V, (G.induce S).IsAcyclic ∧ (G.induce Sᶜ).IsAcyclic := by
  classical
  by_cases hreg : G.IsRegularOfDegree 4
  · have hnc : G ≠ ⊤ := by
      intro htop
      apply hnotK5
      refine ⟨htop, ?_⟩
      obtain ⟨v₀⟩ := hconn.nonempty
      have hd := hreg v₀
      rw [← G.card_neighborFinset_eq_degree] at hd
      have hnb : G.neighborFinset v₀ = Finset.univ.erase v₀ := by
        ext u
        simp only [G.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
        rw [htop, top_adj]
        exact ne_comm
      rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at hd
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
      omega
    by_cases hcut : ∃ w : V, ¬ (G.induce ((Finset.univ.erase w : Finset V) : Set V)).Connected
    · obtain ⟨w, hw⟩ := hcut
      let Gw := G.induce ((Finset.univ.erase w : Finset V) : Set V)
      have hpart_comp : ∀ K : Gw.ConnectedComponent,
          ∃ SK_A : Set {v : V // v = w ∨ ∃ h : v ≠ w,
            Gw.connectedComponentMk ⟨v, Finset.mem_erase.mpr ⟨h, Finset.mem_univ v⟩⟩ = K},
            ⟨w, Or.inl rfl⟩ ∈ SK_A ∧
            ((G.induce {v : V | v = w ∨ ∃ h : v ≠ w,
              Gw.connectedComponentMk ⟨v, Finset.mem_erase.mpr ⟨h, Finset.mem_univ v⟩⟩ = K}).induce SK_A).IsAcyclic ∧
            ((G.induce {v : V | v = w ∨ ∃ h : v ≠ w,
              Gw.connectedComponentMk ⟨v, Finset.mem_erase.mpr ⟨h, Finset.mem_univ v⟩⟩ = K}).induce SK_Aᶜ).IsAcyclic := by
        intro K
        let SK : Set V := {v | v = w ∨ ∃ h : v ≠ w,
          Gw.connectedComponentMk ⟨v, Finset.mem_erase.mpr ⟨h, Finset.mem_univ v⟩⟩ = K}
        obtain ⟨hK_conn, hdeg_SK, hdeg_w⟩ := cut_vertex_component_props G hconn w hw K
        have hdeg_w' : (G.induce SK).degree ⟨w, Or.inl rfl⟩ < G.degree w := hdeg_w
        have hw3 : (G.induce SK).degree ⟨w, Or.inl rfl⟩ ≤ 3 := by
          have := hdeg w; omega
        obtain ⟨S0, hS0, hS0c⟩ := arboricity_of_exists_deg_lt (G.induce SK) hK_conn
          (fun z => (hdeg_SK z).trans (hdeg z.1)) ⟨w, Or.inl rfl⟩ hw3
        by_cases hmem : (⟨w, Or.inl rfl⟩ : SK) ∈ S0
        · exact ⟨S0, hmem, hS0, hS0c⟩
        · exact ⟨S0ᶜ, hmem, hS0c, by rw [compl_compl]; exact hS0⟩
      choose Scomp hSw hSA hSB using hpart_comp
      let S : Set V := {v | v = w ∨ ∃ h : v ≠ w,
        ⟨v, Or.inr ⟨h, rfl⟩⟩ ∈ Scomp (Gw.connectedComponentMk
          ⟨v, Finset.mem_erase.mpr ⟨h, Finset.mem_univ v⟩⟩)}
      have hS_acyc : (G.induce S).IsAcyclic := by
        intro v c hc
        let wS : S := ⟨w, Or.inl rfl⟩
        by_cases hwc : wS ∈ c.support
        · let c' := c.rotate wS hwc
          have hc' : c'.IsCycle := (Walk.isCycle_rotate hwc).mpr hc
          obtain ⟨a, b, p, hwa, _, _, hw_not_p, hcov_sup⟩ := cycle_at_split c' hc'
          have haw : a.1 ≠ w := (G.ne_of_adj hwa).symm
          let K := Gw.connectedComponentMk ⟨a.1, Finset.mem_erase.mpr ⟨haw, Finset.mem_univ a.1⟩⟩
          let SK : Set V := {u | u = w ∨ ∃ h : u ≠ w,
            Gw.connectedComponentMk ⟨u, Finset.mem_erase.mpr ⟨h, Finset.mem_univ u⟩⟩ = K}
          have hp_in_K : ∀ u ∈ p.support, ∃ h : u.1 ≠ w,
              Gw.connectedComponentMk ⟨u.1, Finset.mem_erase.mpr ⟨h, Finset.mem_univ u.1⟩⟩ = K := by
            intro u hu
            have huw : u.1 ≠ w := fun h =>
              hw_not_p ((show u = wS from Subtype.ext h) ▸ hu)
            refine ⟨huw, SimpleGraph.ConnectedComponent.eq.mpr ?_⟩
            have hq_sub : ∀ x ∈ (p.dropUntil u hu).support, x.1 ≠ w := by
              intro x hx hxw
              exact hw_not_p ((show x = wS from Subtype.ext hxw) ▸
                p.support_dropUntil_subset_support hu hx)
            refine (reachable_induce_iff
              (Finset.mem_erase.mpr ⟨huw, Finset.mem_univ u.1⟩)
              (Finset.mem_erase.mpr ⟨haw, Finset.mem_univ a.1⟩)).mpr
              ⟨(p.dropUntil u hu).map (Embedding.induce S).toHom, fun z hz => ?_⟩
            obtain ⟨x, hx, rfl⟩ := walk_induce_map_mem (p.dropUntil u hu) hz
            exact Finset.mem_erase.mpr ⟨hq_sub x hx, Finset.mem_univ x.1⟩
          have hc'_in_SK : ∀ z ∈ c'.support, z.1 ∈ SK := by
            intro z hz
            rcases hcov_sup z hz with rfl | hzp
            · exact Or.inl rfl
            · exact Or.inr (hp_in_K z hzp)
          let AK : Set V := {u | ∃ hu : u ∈ SK, ⟨u, hu⟩ ∈ Scomp K}
          have hAK_acyc : (G.induce AK).IsAcyclic := by
            let f : G.induce AK ↪g (G.induce SK).induce (Scomp K) :=
              { toFun := fun u => ⟨⟨u.1, u.2.1⟩, u.2.2⟩
                inj' := fun _ _ h => Subtype.ext (congrArg (fun t => t.1.1) h)
                map_rel_iff' := Iff.rfl }
            exact (hSA K).embedding f
          refine not_cycle_in_acyclic_subset hAK_acyc c' hc' fun z hz => ?_
          have hzSK : z.1 ∈ SK := hc'_in_SK z hz
          refine ⟨hzSK, ?_⟩
          by_cases hzw : z.1 = w
          · have : (⟨z.1, hzSK⟩ : SK) = ⟨w, Or.inl rfl⟩ := Subtype.ext hzw
            rw [this]; exact hSw K
          · rcases z.2 with h | ⟨h', hmem⟩
            · exact absurd h hzw
            · rcases hzSK with h | ⟨_, hEq⟩
              · exact absurd h hzw
              · have htrans : ∀ {K₁ K₂ : Gw.ConnectedComponent} (he : K₁ = K₂)
                    (hx : z.1 = w ∨ ∃ h : z.1 ≠ w,
                      Gw.connectedComponentMk ⟨z.1, Finset.mem_erase.mpr ⟨h, Finset.mem_univ z.1⟩⟩ = K₁),
                    ⟨z.1, hx⟩ ∈ Scomp K₁ → ⟨z.1, he ▸ hx⟩ ∈ Scomp K₂ := by
                  rintro _ _ rfl _ h; exact h
                exact htrans hEq (Or.inr ⟨h', rfl⟩) hmem
        · have hvw : v.1 ≠ w := fun h =>
            hwc ((show v = wS from Subtype.ext h) ▸ Walk.start_mem_support c)
          let K := Gw.connectedComponentMk ⟨v.1, Finset.mem_erase.mpr ⟨hvw, Finset.mem_univ v.1⟩⟩
          let SK : Set V := {u | u = w ∨ ∃ h : u ≠ w,
            Gw.connectedComponentMk ⟨u, Finset.mem_erase.mpr ⟨h, Finset.mem_univ u⟩⟩ = K}
          let AK : Set V := {u | ∃ hu : u ∈ SK, ⟨u, hu⟩ ∈ Scomp K}
          have hAK_acyc : (G.induce AK).IsAcyclic := by
            let f : G.induce AK ↪g (G.induce SK).induce (Scomp K) :=
              { toFun := fun u => ⟨⟨u.1, u.2.1⟩, u.2.2⟩
                inj' := fun _ _ h => Subtype.ext (congrArg (fun t => t.1.1) h)
                map_rel_iff' := Iff.rfl }
            exact (hSA K).embedding f
          refine not_cycle_in_acyclic_subset hAK_acyc c hc fun z hz => ?_
          have hzw : z.1 ≠ w := fun h => hwc ((show z = wS from Subtype.ext h) ▸ hz)
          have hEq : Gw.connectedComponentMk ⟨z.1, Finset.mem_erase.mpr ⟨hzw, Finset.mem_univ z.1⟩⟩ = K := by
            refine SimpleGraph.ConnectedComponent.eq.mpr ?_
            refine (reachable_induce_iff
              (Finset.mem_erase.mpr ⟨hzw, Finset.mem_univ z.1⟩)
              (Finset.mem_erase.mpr ⟨hvw, Finset.mem_univ v.1⟩)).mpr
              ⟨(c.dropUntil z hz).map (Embedding.induce S).toHom, fun x hx => ?_⟩
            obtain ⟨u, hu, rfl⟩ := walk_induce_map_mem (c.dropUntil z hz) hx
            exact Finset.mem_erase.mpr
              ⟨fun h => hwc ((show u = wS from Subtype.ext h) ▸
                c.support_dropUntil_subset_support hz hu), Finset.mem_univ u.1⟩
          refine ⟨Or.inr ⟨hzw, hEq⟩, ?_⟩
          rcases z.2 with h | ⟨h', hmem⟩
          · exact absurd h hzw
          · have htrans : ∀ {K₁ K₂ : Gw.ConnectedComponent} (he : K₁ = K₂)
                (hx : z.1 = w ∨ ∃ h : z.1 ≠ w,
                  Gw.connectedComponentMk ⟨z.1, Finset.mem_erase.mpr ⟨h, Finset.mem_univ z.1⟩⟩ = K₁),
                ⟨z.1, hx⟩ ∈ Scomp K₁ → ⟨z.1, he ▸ hx⟩ ∈ Scomp K₂ := by
              rintro _ _ rfl _ h; exact h
            exact htrans hEq (Or.inr ⟨h', rfl⟩) hmem
      have hSc_acyc : (G.induce Sᶜ).IsAcyclic := by
        intro v c hc
        have hvw : v.1 ≠ w := fun h => v.2 (Or.inl h)
        let K := Gw.connectedComponentMk ⟨v.1, Finset.mem_erase.mpr ⟨hvw, Finset.mem_univ v.1⟩⟩
        let SK : Set V := {u | u = w ∨ ∃ h : u ≠ w,
          Gw.connectedComponentMk ⟨u, Finset.mem_erase.mpr ⟨h, Finset.mem_univ u⟩⟩ = K}
        let BK : Set V := {u | ∃ hu : u ∈ SK, ⟨u, hu⟩ ∈ (Scomp K)ᶜ}
        have hBK_acyc : (G.induce BK).IsAcyclic := by
          let f : G.induce BK ↪g (G.induce SK).induce (Scomp K)ᶜ :=
            { toFun := fun u => ⟨⟨u.1, u.2.1⟩, u.2.2⟩
              inj' := fun _ _ h => Subtype.ext (congrArg (fun t => t.1.1) h)
              map_rel_iff' := Iff.rfl }
          exact (hSB K).embedding f
        refine not_cycle_in_acyclic_subset hBK_acyc c hc fun z hz => ?_
        have hzw : z.1 ≠ w := fun h => z.2 (Or.inl h)
        have hEq : Gw.connectedComponentMk ⟨z.1, Finset.mem_erase.mpr ⟨hzw, Finset.mem_univ z.1⟩⟩ = K := by
          refine SimpleGraph.ConnectedComponent.eq.mpr ?_
          refine (reachable_induce_iff
            (Finset.mem_erase.mpr ⟨hzw, Finset.mem_univ z.1⟩)
            (Finset.mem_erase.mpr ⟨hvw, Finset.mem_univ v.1⟩)).mpr
            ⟨(c.dropUntil z hz).map (Embedding.induce Sᶜ).toHom, fun x hx => ?_⟩
          obtain ⟨u, _, rfl⟩ := walk_induce_map_mem (c.dropUntil z hz) hx
          exact Finset.mem_erase.mpr ⟨fun h => u.2 (Or.inl h), Finset.mem_univ u.1⟩
        refine ⟨Or.inr ⟨hzw, hEq⟩, ?_⟩
        intro hmem
        have htrans : ∀ {K₁ K₂ : Gw.ConnectedComponent} (he : K₁ = K₂)
            (hx : z.1 = w ∨ ∃ h : z.1 ≠ w,
              Gw.connectedComponentMk ⟨z.1, Finset.mem_erase.mpr ⟨h, Finset.mem_univ z.1⟩⟩ = K₁),
            ⟨z.1, hx⟩ ∈ Scomp K₁ → ⟨z.1, he ▸ hx⟩ ∈ Scomp K₂ := by
          rintro _ _ rfl _ h; exact h
        exact z.2 (Or.inr ⟨hzw, htrans hEq.symm (Or.inr ⟨hzw, hEq⟩) hmem⟩)
      exact ⟨S, hS_acyc, hSc_acyc⟩
    · -- `2`-connected `4`-regular non-complete: apply Lovász triple!
      push Not at hcut
      obtain ⟨r, x, y, hrx, hry, hxy, hnxy, hU⟩ :=
        exists_lovasz_triple G (by omega) hconn hreg hnc hcut
      let U : Finset V := (Finset.univ.erase x).erase y
      have hrU : r ∈ U := by simp [U, G.ne_of_adj hrx, G.ne_of_adj hry]
      let A₀ : Finset V := {x, y}
      have hxA₀ : x ∈ (A₀ : Set V) := by simp [A₀]
      have hyA₀ : y ∈ (A₀ : Set V) := by simp [A₀]
      have hA₀_acyc : (G.induce (A₀ : Set V)).IsAcyclic := by
        intro v c hc
        have h3 := hc.three_le_length
        have hnodup := hc.support_nodup
        have hlen_le : c.support.tail.length ≤ Fintype.card (A₀ : Set V) :=
          hnodup.length_le_card
        have hcardA : Fintype.card (A₀ : Set V) = 2 := by
          rw [Fintype.card_subtype]
          have hfilt : (Finset.univ.filter fun v : V => v ∈ (A₀ : Set V)) = A₀ := by
            ext v; simp
          rw [hfilt]
          exact Finset.card_pair hxy
        have htail_len : c.support.tail.length = c.length := by
          rw [List.length_tail, Walk.length_support]; omega
        omega
      have hB₀_acyc : (G.induce ((∅ : Finset V) : Set V)).IsAcyclic := by
        intro v _ _; exact (Finset.notMem_empty v.1 v.2).elim
      have hnot_reach₀ : ¬ (G.induce (A₀ : Set V)).Reachable ⟨x, hxA₀⟩ ⟨y, hyA₀⟩ := by
        rintro ⟨p⟩
        generalize hu : (⟨x, hxA₀⟩ : (A₀ : Set V)) = u at p
        generalize hv : (⟨y, hyA₀⟩ : (A₀ : Set V)) = v at p
        cases p with
        | nil => exact hxy (congrArg Subtype.val (hu.trans hv.symm))
        | @cons _ z _ hxz _ =>
          have hux : u.1 = x := congrArg Subtype.val hu.symm
          have hxz' : G.Adj u.1 z.1 := hxz
          have hz : z.1 = x ∨ z.1 = y := by simpa [A₀] using z.2
          rcases hz with hzx | hzy
          · rw [hux, hzx] at hxz'; exact G.loopless.irrefl x hxz'
          · rw [hux, hzy] at hxz'; exact hnxy hxz'
      let P (A : Finset V) : Prop :=
        ∃ (hxA : x ∈ (A : Set V)) (hyA : y ∈ (A : Set V)),
          ¬ (G.induce (A : Set V)).Reachable ⟨x, hxA⟩ ⟨y, hyA⟩
      have hcov₀ : ∀ v, v ∉ U ↔ v ∈ A₀ ∨ v ∈ (∅ : Finset V) := by
        intro v
        by_cases h1 : v = x <;> by_cases h2 : v = y <;> simp [U, A₀, h1, h2]
      obtain ⟨A, B, hA₀A, _, hdisj, hcov, hA, hB, ⟨hxA, hyA, hnot_xy⟩⟩ :=
        greedy_extend_arboricity G hdeg U r hrU hU A₀ ∅ (Finset.disjoint_empty_right _)
          hcov₀ hA₀_acyc hB₀_acyc P ⟨hxA₀, hyA₀, hnot_reach₀⟩
          (fun A w ⟨hx, hy, hnr⟩ hwA hle => by
            refine ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx),
                    Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy), ?_⟩
            intro hreach
            apply not_reachable_insert_of_le_one_nb hx hy hnr w hwA
              (fun a ha b hb => hle a ha b hb)
            obtain ⟨q, hq⟩ := (reachable_induce_iff _ _).mp hreach
            exact (reachable_induce_iff _ _).mpr ⟨q, fun z hz => by
              simpa [Finset.coe_insert] using hq z hz⟩)
      have hrA : r ∉ A := fun h => ((hcov r).mpr (Or.inl h)) rfl
      have hrB : r ∉ B := fun h => ((hcov r).mpr (Or.inr h)) rfl
      let nbA := (G.neighborFinset r).filter (· ∈ A)
      let nbB := (G.neighborFinset r).filter (· ∈ B)
      by_cases hB1 : nbB.card ≤ 1
      · have hB' : (G.induce ((insert r B : Finset V) : Set V)).IsAcyclic := by
          rw [Finset.coe_insert]
          refine isAcyclic_insert_of_le_one_nb hB r fun a ha b hb hra hrb => ?_
          exact Finset.card_le_one.mp hB1 a
            (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hra, ha⟩) b
            (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hrb, hb⟩)
        exact arboricity_of_finset_partition A (insert r B)
          (Finset.disjoint_insert_right.mpr ⟨hrA, hdisj⟩)
          (fun v => if h : v = r then Or.inr (h ▸ Finset.mem_insert_self r B)
            else (hcov v).mp h |>.imp id (Finset.mem_insert_of_mem))
          hA hB'
      · have hdisj_nb : Disjoint nbA nbB := by
          rw [Finset.disjoint_left]
          intro z hzA hzB
          exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hzA).2
            (Finset.mem_filter.mp hzB).2
        have hsum4 : nbA.card + nbB.card ≤ 4 := by
          rw [← Finset.card_union_of_disjoint hdisj_nb]
          calc (nbA ∪ nbB).card ≤ (G.neighborFinset r).card :=
                Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
                  (Finset.filter_subset _ _))
            _ = G.degree r := G.card_neighborFinset_eq_degree r
            _ ≤ 4 := hdeg r
        have hxy_sub : ({x, y} : Finset V) ⊆ nbA := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hrx, hxA⟩
          · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hry, hyA⟩
        have hnbA_eq : nbA = {x, y} := by
          refine (Finset.eq_of_subset_of_card_le hxy_sub ?_).symm
          rw [Finset.card_pair hxy]
          omega
        have hA' : (G.induce ((insert r A : Finset V) : Set V)).IsAcyclic := by
          rw [Finset.coe_insert]
          refine isAcyclic_insert_of_nonreachable_pair hA hxA hyA hnot_xy r fun z hz hrz => ?_
          have hz_in : z ∈ nbA :=
            Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hrz, hz⟩
          rw [hnbA_eq, Finset.mem_insert, Finset.mem_singleton] at hz_in
          exact hz_in
        exact arboricity_of_finset_partition (insert r A) B
          (Finset.disjoint_insert_left.mpr ⟨hrB, hdisj⟩)
          (fun v => if h : v = r then Or.inl (h ▸ Finset.mem_insert_self r A)
            else (hcov v).mp h |>.imp (Finset.mem_insert_of_mem) id)
          hA' hB
  · have hlt : ∃ r : V, G.degree r ≤ 3 := by
      by_contra h
      push Not at h
      exact hreg fun v => le_antisymm (hdeg v) (h v)
    obtain ⟨r, hr⟩ := hlt
    exact arboricity_of_exists_deg_lt G hconn hdeg r hr

end TotalColoring
