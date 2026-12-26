module

public import TotalColoring.Defs
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.FinCases

/-!
# Total Coloring for Small Maximum Degree ($\Delta \le 3$)

Proves:
1. König's bipartite edge-coloring theorem (`konig_bipartite_edge_coloring`) via alternating
   Kempe-path swaps.
2. Explicit path/cycle enumeration for connected finite simple graphs of maximum degree $\le 2$.
3. Total colorability of simple graphs with $\Delta = 0, 1, 2$ using $\Delta + 2$ colors.
4. Rosenfeld (1971) / Vijayaditya (1971): every finite simple graph with $\Delta(G) \le 3$ is
   totally $5$-colorable (`rosenfeld_vijayaditya_maxDegree_le_three`).
-/

@[expose] public section

open SimpleGraph

namespace TotalColoring

/-! ### 0. Induced-Graph Edge Lifting & Component Connectedness Helpers -/

private noncomputable def liftInduceEdge {V : Type*} {G : SimpleGraph V} {S : Set V}
    (e : G.edgeSet) (hS : ∀ v ∈ (e : Sym2 V), v ∈ S) : (G.induce S).edgeSet :=
  ⟨sym2Subtype e.1 hS, by
    have hmap : (sym2Subtype e.1 hS).map Subtype.val = e.1 := sym2Subtype_map_val e.1 hS
    induction hs : sym2Subtype e.1 hS using Sym2.ind with
    | _ x y =>
      rw [hs] at hmap
      have hxy : s(x.1, y.1) = e.1 := by simpa using hmap
      exact G.mem_edgeSet.mp (hxy ▸ e.2)⟩

private lemma liftInduceEdge_map {V : Type*} {G : SimpleGraph V} {S : Set V}
    (e : G.edgeSet) (hS : ∀ v ∈ (e : Sym2 V), v ∈ S) :
    ((liftInduceEdge e hS : (G.induce S).edgeSet) : Sym2 S).map Subtype.val = e.1 :=
  sym2Subtype_map_val e.1 hS

private lemma mem_liftInduceEdge {V : Type*} {G : SimpleGraph V} {S : Set V}
    (e : G.edgeSet) (hS : ∀ v ∈ (e : Sym2 V), v ∈ S) {v : V} (hv : v ∈ (e : Sym2 V))
    (hvS : v ∈ S) :
    (⟨v, hvS⟩ : S) ∈ ((liftInduceEdge e hS : (G.induce S).edgeSet) : Sym2 S) := by
  have hm := liftInduceEdge_map e hS
  rw [← hm, Sym2.mem_map] at hv
  obtain ⟨x, hx, hxv⟩ := hv
  have hx_eq : x = ⟨v, hvS⟩ := Subtype.ext hxv
  exact hx_eq ▸ hx

private lemma liftInduceEdge_injective {V : Type*} {G : SimpleGraph V} {S : Set V}
    {e₁ e₂ : G.edgeSet} (hS₁ : ∀ v ∈ (e₁ : Sym2 V), v ∈ S)
    (hS₂ : ∀ v ∈ (e₂ : Sym2 V), v ∈ S)
    (heq : liftInduceEdge e₁ hS₁ = liftInduceEdge e₂ hS₂) : e₁ = e₂ := by
  apply Subtype.ext
  have hm1 := liftInduceEdge_map e₁ hS₁
  have hm2 := liftInduceEdge_map e₂ hS₂
  have hval : ((liftInduceEdge e₁ hS₁ : (G.induce S).edgeSet) : Sym2 S) =
      ((liftInduceEdge e₂ hS₂ : (G.induce S).edgeSet) : Sym2 S) := congrArg Subtype.val heq
  exact hm1.symm.trans ((congrArg (Sym2.map Subtype.val) hval).trans hm2)

private lemma connected_induce_supp {V : Type*} (G : SimpleGraph V) (c : G.ConnectedComponent) :
    (G.induce c.supp).Connected := by
  classical
  have hne : Nonempty c.supp := by
    obtain ⟨v, rfl⟩ := c.exists_rep
    exact ⟨⟨v, rfl⟩⟩
  refine ⟨fun x y => ?_⟩
  have hreach : G.Reachable x.1 y.1 :=
    SimpleGraph.ConnectedComponent.eq.mp (x.2.trans y.2.symm)
  obtain ⟨p⟩ := hreach
  have hp_mem : ∀ z ∈ p.support, z ∈ c.supp := by
    intro z hz
    have hxz : G.Reachable x.1 z := (p.takeUntil z hz).reachable
    exact (SimpleGraph.ConnectedComponent.eq.mpr hxz.symm).trans x.2
  have hlift : ∀ {a b : V} (q : G.Walk a b) (ha : a ∈ c.supp) (hb : b ∈ c.supp),
      (∀ z ∈ q.support, z ∈ c.supp) → (G.induce c.supp).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b q
    induction q with
    | @nil u => intro ha hb _; exact SimpleGraph.Reachable.refl (⟨u, ha⟩ : c.supp)
    | @cons u v w huv q' ih =>
      intro hu hw hsupp
      have hv : v ∈ c.supp := hsupp v (by simp)
      have hstep : (G.induce c.supp).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
      exact hstep.reachable.trans (ih hv hw fun z hz => hsupp z (by simp [hz]))
  exact hlift p x.2 y.2 hp_mem

private lemma induce_degree_le_simple {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj]
    (v : S) : (G.induce S).degree v ≤ G.degree v.1 := by
  classical
  rw [← (G.induce S).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
  intro w hw
  have hw' : w ∈ (G.induce S).neighborFinset v := hw
  exact (G.mem_neighborFinset v.1 w.1).mpr (((G.induce S).mem_neighborFinset v w).mp hw')

/-! ### 1. König's Bipartite Edge-Coloring Theorem -/

/-- A proper `k`-edge-coloring of a simple graph `G` assigns colors to edges so that
distinct incident edges receive distinct colors. -/
def IsProperEdgeColoring {V : Type*} (G : SimpleGraph V) (k : ℕ) (c : G.edgeSet → Fin k) : Prop :=
  ∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ → (∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) → c e₁ ≠ c e₂

private lemma exists_missing_color {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (c : G.edgeSet → Fin k)
    (v : V) (hdeg : G.degree v < k) :
    ∃ a : Fin k, ∀ e : G.edgeSet, v ∈ (e : Sym2 V) → c e ≠ a := by
  classical
  let inc : Finset G.edgeSet := Finset.univ.filter fun e => v ∈ (e : Sym2 V)
  have hcard_inc : inc.card = G.degree v := by
    rw [← G.toMultigraph_degree_eq v, G.toMultigraph.degree_eq_card_filter v]
    rfl
  have himg_lt : (inc.image c).card < (Finset.univ : Finset (Fin k)).card := by
    calc (inc.image c).card ≤ inc.card := Finset.card_image_le
      _ = G.degree v := hcard_inc
      _ < k := hdeg
      _ = (Finset.univ : Finset (Fin k)).card := by simp
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card himg_lt
  refine ⟨a, fun e hv hce => ha ?_⟩
  exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hv⟩, hce⟩

private lemma bool_ne_chain {a b c : Bool} (hab : a ≠ b) (hbc : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- **König's Line Coloring Theorem (Bipartite Edge Coloring):**
Every finite simple bipartite graph of maximum degree at most `k` admits a proper `k`-edge-coloring. -/
theorem konig_bipartite_edge_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (part : V → Bool) (hbip : ∀ u v, G.Adj u v → part u ≠ part v)
    {k : ℕ} (hdeg : ∀ v, G.degree v ≤ k) :
    ∃ c : G.edgeSet → Fin k, IsProperEdgeColoring G k c := by
  classical
  suffices ∀ m : ℕ, ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.edgeFinset.card = m →
      (∀ u v, H.Adj u v → part u ≠ part v) →
      (∀ v, H.degree v ≤ k) →
      ∃ c : H.edgeSet → Fin k, IsProperEdgeColoring H k c from
    this G.edgeFinset.card G rfl hbip hdeg
  intro m
  induction m with
  | zero =>
    intro H _ hcard _ _
    have hempty : H.edgeFinset = ∅ := Finset.card_eq_zero.mp hcard
    refine ⟨fun e => absurd (H.mem_edgeFinset.mpr e.2) (by rw [hempty]; simp), ?_⟩
    intro e _ _ _
    exact absurd (H.mem_edgeFinset.mpr e.2) (by rw [hempty]; simp)
  | succ m ih =>
    intro H _ hcard hbipH hdegH
    have hne : H.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e₀, he₀_fin⟩ := hne
    have he₀ : e₀ ∈ H.edgeSet := H.mem_edgeFinset.mp he₀_fin
    induction he₀_eq : e₀ using Sym2.ind with
    | _ u v =>
      have huv : H.Adj u v := H.mem_edgeSet.mp (he₀_eq ▸ he₀)
      have hne_uv : u ≠ v := H.ne_of_adj huv
      let H' : SimpleGraph V := H.deleteEdges {s(u, v)}
      have hH'_le : H' ≤ H := SimpleGraph.deleteEdges_le _
      have hcard' : H'.edgeFinset.card = m := by
        have hsub : H'.edgeFinset = H.edgeFinset.erase s(u, v) := by
          ext e
          simp [H', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, and_comm]
        rw [hsub, Finset.card_erase_of_mem (he₀_eq ▸ he₀_fin), hcard]
        omega
      have hbip' : ∀ x y, H'.Adj x y → part x ≠ part y := fun x y h => hbipH x y (hH'_le h)
      have hdeg'_le : ∀ x, H'.degree x ≤ H.degree x := fun x =>
        SimpleGraph.degree_le_of_le hH'_le
      have hdeg'_u : H'.degree u < k := by
        have hlt : H'.degree u < H.degree u := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨v, (H.mem_neighborFinset u v).mpr huv, ?_⟩
            simp [H', SimpleGraph.mem_neighborFinset]
          · intro w hw
            exact (H.mem_neighborFinset u w).mpr (hH'_le ((H'.mem_neighborFinset u w).mp hw))
        exact lt_of_lt_of_le hlt (hdegH u)
      have hdeg'_v : H'.degree v < k := by
        have hlt : H'.degree v < H.degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨u, (H.mem_neighborFinset v u).mpr huv.symm, ?_⟩
            simp [H', SimpleGraph.mem_neighborFinset, Sym2.eq_swap]
          · intro w hw
            exact (H.mem_neighborFinset v w).mpr (hH'_le ((H'.mem_neighborFinset v w).mp hw))
        exact lt_of_lt_of_le hlt (hdegH v)
      obtain ⟨c', hc'⟩ := ih H' hcard' hbip' (fun x => (hdeg'_le x).trans (hdegH x))
      obtain ⟨a, ha⟩ := exists_missing_color H' c' u hdeg'_u
      obtain ⟨b, hb⟩ := exists_missing_color H' c' v hdeg'_v
      have extend_with : ∀ (col : Fin k) (c₁ : H'.edgeSet → Fin k),
          IsProperEdgeColoring H' k c₁ →
          (∀ e : H'.edgeSet, u ∈ (e : Sym2 V) → c₁ e ≠ col) →
          (∀ e : H'.edgeSet, v ∈ (e : Sym2 V) → c₁ e ≠ col) →
          ∃ c : H.edgeSet → Fin k, IsProperEdgeColoring H k c := by
        intro col c₁ hc₁ hcu hcv
        let c : H.edgeSet → Fin k := fun e =>
          if he : (e : Sym2 V) = s(u, v) then col
          else c₁ ⟨e.1, by simp [H', SimpleGraph.edgeSet_deleteEdges, e.2, he]⟩
        refine ⟨c, ?_⟩
        intro e₁ e₂ hne ⟨w, hw₁, hw₂⟩
        by_cases h1 : (e₁ : Sym2 V) = s(u, v) <;> by_cases h2 : (e₂ : Sym2 V) = s(u, v)
        · exact absurd (Subtype.ext (h1.trans h2.symm)) hne
        · simp only [c, h1, h2, ↓reduceDIte]
          rw [h1, Sym2.mem_iff] at hw₁
          rcases hw₁ with rfl | rfl
          · exact (hcu _ hw₂).symm
          · exact (hcv _ hw₂).symm
        · simp only [c, h1, h2, ↓reduceDIte]
          rw [h2, Sym2.mem_iff] at hw₂
          rcases hw₂ with rfl | rfl
          · exact hcu _ hw₁
          · exact hcv _ hw₁
        · simp only [c, h1, h2, ↓reduceDIte]
          exact hc₁ _ _ (fun h => hne (Subtype.ext (congrArg (Subtype.val : H'.edgeSet → Sym2 V) h)))
            ⟨w, hw₁, hw₂⟩
      by_cases hab : a = b
      · subst hab
        exact extend_with a c' hc' ha hb
      · let K : SimpleGraph V :=
          { Adj := fun x y => ∃ h : H'.Adj x y,
              c' ⟨s(x, y), H'.mem_edgeSet.mpr h⟩ = a ∨ c' ⟨s(x, y), H'.mem_edgeSet.mpr h⟩ = b
            symm := ⟨by
              rintro x y ⟨h, hcol⟩
              refine ⟨h.symm, ?_⟩
              have heq : (⟨s(y, x), H'.mem_edgeSet.mpr h.symm⟩ : H'.edgeSet) =
                  ⟨s(x, y), H'.mem_edgeSet.mpr h⟩ := Subtype.ext Sym2.eq_swap
              rw [heq]; exact hcol⟩
            loopless := ⟨by rintro x ⟨h, _⟩; exact H'.loopless.irrefl x h⟩ }
        have hK_not_reach : ¬ K.Reachable u v := by
          rintro ⟨p⟩
          let q := p.toPath
          have hq_path : q.1.IsPath := q.2
          have hrev : ∀ (n : ℕ) {w : V} (r : K.Walk w u), r.length = n → r.IsPath →
              (r.length % 2 = 0 → part w = part u) ∧
              (r.length % 2 = 1 → part w ≠ part u) ∧
              (∀ (x : V) (hxw : K.Adj x w), (Walk.cons hxw r).IsPath →
                (r.length % 2 = 0 → c' ⟨s(x, w), H'.mem_edgeSet.mpr hxw.1⟩ = b) ∧
                (r.length % 2 = 1 → c' ⟨s(x, w), H'.mem_edgeSet.mpr hxw.1⟩ = a)) := by
            intro n
            induction n with
            | zero =>
              intro w r hlen _
              cases r with
              | nil =>
                refine ⟨fun _ => rfl, fun h => by simp at h, fun x hxw _ => ?_⟩
                refine ⟨fun _ => ?_, fun h => by simp at h⟩
                rcases hxw.2 with ha' | hb'
                · exact absurd ha' (ha ⟨s(x, u), H'.mem_edgeSet.mpr hxw.1⟩ (Sym2.mem_mk_right x u))
                · exact hb'
              | cons _ _ => simp at hlen
            | succ n ih =>
              intro w r hlen hr
              cases r with
              | nil => simp at hlen
              | @cons _ z _ hyz r₀ =>
                have hr₀_len : r₀.length = n := by simp only [Walk.length_cons] at hlen; omega
                have hr₀_path : r₀.IsPath := hr.of_cons
                obtain ⟨heven, hodd, hstep⟩ := ih r₀ hr₀_len hr₀_path
                have hcol_yz := hstep w hyz hr
                have hpyz : part w ≠ part z := hbip' w z hyz.1
                refine ⟨?_, ?_, ?_⟩
                · intro h0
                  have h1 : r₀.length % 2 = 1 := by simp only [Walk.length_cons] at h0; omega
                  exact bool_ne_chain hpyz (hodd h1)
                · intro h1
                  have h0 : r₀.length % 2 = 0 := by simp only [Walk.length_cons] at h1; omega
                  rw [heven h0] at hpyz; exact hpyz
                · intro x hxy hr'path
                  have hxz_ne : x ≠ z := by
                    intro hxz
                    subst hxz
                    have hmem : x ∈ (Walk.cons hyz r₀).support := by simp
                    exact ((Walk.cons_isPath_iff _ _).mp hr'path).2 hmem
                  have he_ne : (⟨s(x, w), H'.mem_edgeSet.mpr hxy.1⟩ : H'.edgeSet) ≠
                      ⟨s(w, z), H'.mem_edgeSet.mpr hyz.1⟩ := by
                    intro heq
                    have hsym : s(x, w) = s(w, z) := congrArg (Subtype.val : H'.edgeSet → Sym2 V) heq
                    rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact H'.loopless.irrefl w (h1 ▸ hxy.1)
                    · exact hxz_ne h1
                  have hdiff : c' ⟨s(x, w), H'.mem_edgeSet.mpr hxy.1⟩ ≠
                      c' ⟨s(w, z), H'.mem_edgeSet.mpr hyz.1⟩ :=
                    hc' _ _ he_ne ⟨w, Sym2.mem_mk_right x w, Sym2.mem_mk_left w z⟩
                  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
                  · have hr₀1 : r₀.length % 2 = 1 := by simp only [Walk.length_cons] at h0; omega
                    have hyz_a : c' ⟨s(w, z), H'.mem_edgeSet.mpr hyz.1⟩ = a := hcol_yz.2 hr₀1
                    rcases hxy.2 with ha' | hb'
                    · exact absurd (ha'.trans hyz_a.symm) hdiff
                    · exact hb'
                  · have hr₀0 : r₀.length % 2 = 0 := by simp only [Walk.length_cons] at h1; omega
                    have hyz_b : c' ⟨s(w, z), H'.mem_edgeSet.mpr hyz.1⟩ = b := hcol_yz.1 hr₀0
                    rcases hxy.2 with ha' | hb'
                    · exact ha'
                    · exact absurd (hb'.trans hyz_b.symm) hdiff
          have hqrev_path : q.1.reverse.IsPath := hq_path.reverse
          generalize hrev_eq : q.1.reverse = rev at hqrev_path
          cases rev with
          | nil =>
            exact hne_uv.symm rfl
          | @cons _ w _ hvw r₀ =>
            have hr₀_path : r₀.IsPath := hqrev_path.of_cons
            obtain ⟨_, hodd, hstep⟩ := hrev r₀.length r₀ rfl hr₀_path
            have hpuv : part v ≠ part u := (hbipH u v huv).symm
            have hpar : r₀.length % 2 = 0 := by
              by_contra hne0
              have h1 : r₀.length % 2 = 1 := by omega
              exact hpuv (bool_ne_chain (hbip' v w hvw.1) (hodd h1))
            have hcol_b : c' ⟨s(v, w), H'.mem_edgeSet.mpr hvw.1⟩ = b :=
              (hstep v hvw hqrev_path).1 hpar
            exact hb ⟨s(v, w), H'.mem_edgeSet.mpr hvw.1⟩ (Sym2.mem_mk_left v w) hcol_b
        let inComp (x : V) : Prop := K.Reachable u x
        let swap (col : Fin k) : Fin k := if col = a then b else if col = b then a else col
        have hswap_inv : ∀ c, swap (swap c) = c := by
          intro c; dsimp only [swap]
          by_cases hca : c = a
          · subst hca; simp only [↓reduceIte, Ne.symm hab]
          · by_cases hcb : c = b
            · subst hcb; simp only [hca, ↓reduceIte]
            · simp only [hca, hcb, ↓reduceIte]
        have hswap_inj : Function.Injective swap := Function.LeftInverse.injective hswap_inv
        let c₁ : H'.edgeSet → Fin k := fun e =>
          if ∃ x ∈ (e : Sym2 V), inComp x then swap (c' e) else c' e
        have hcomp_iff : ∀ (e : H'.edgeSet) (x y : V), (e : Sym2 V) = s(x, y) →
            (c' e = a ∨ c' e = b) → (inComp x ↔ inComp y) := by
          intro e x y he hcol
          have hadjH' : H'.Adj x y := H'.mem_edgeSet.mp (he ▸ e.2)
          have hadjK : K.Adj x y := by
            refine ⟨hadjH', ?_⟩
            have he' : (⟨s(x, y), H'.mem_edgeSet.mpr hadjH'⟩ : H'.edgeSet) = e :=
              Subtype.ext he.symm
            rw [he']; exact hcol
          exact ⟨fun hx => hx.trans hadjK.reachable, fun hy => hy.trans hadjK.symm.reachable⟩
        have hc₁_eq : ∀ (e : H'.edgeSet) (x : V), x ∈ (e : Sym2 V) →
            (c' e = a ∨ c' e = b) →
            c₁ e = if inComp x then swap (c' e) else c' e := by
          intro e x hx hcol
          induction he : (e : Sym2 V) using Sym2.ind with
          | _ p q =>
            have hiff := hcomp_iff e p q he hcol
            have hex : (∃ z ∈ (e : Sym2 V), inComp z) ↔ inComp x := by
              rw [he] at hx ⊢
              simp only [Sym2.mem_iff] at hx ⊢
              rcases hx with rfl | rfl
              · exact ⟨fun ⟨z, hz, hzc⟩ => by rcases hz with rfl | rfl; exact hzc; exact hiff.mpr hzc,
                  fun h => ⟨x, Or.inl rfl, h⟩⟩
              · exact ⟨fun ⟨z, hz, hzc⟩ => by rcases hz with rfl | rfl; exact hiff.mp hzc; exact hzc,
                  fun h => ⟨x, Or.inr rfl, h⟩⟩
            dsimp only [c₁]
            by_cases h : inComp x
            · rw [ite_eq_left_of_eq_true _ _ (eq_true (hex.mpr h)),
                  ite_eq_left_of_eq_true _ _ (eq_true h)]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h (hex.mp h')),
                  ite_eq_right_of_eq_false _ _ (eq_false h)]
        have hc₁_other : ∀ (e : H'.edgeSet), c' e ≠ a → c' e ≠ b → c₁ e = c' e := by
          intro e hna hnb
          dsimp only [c₁]
          split_ifs
          · dsimp only [swap]; simp [hna, hnb]
          · rfl
        have hc₁_proper : IsProperEdgeColoring H' k c₁ := by
          intro e₁ e₂ hne ⟨w, hw₁, hw₂⟩
          by_cases h1 : c' e₁ = a ∨ c' e₁ = b <;> by_cases h2 : c' e₂ = a ∨ c' e₂ = b
          · rw [hc₁_eq e₁ w hw₁ h1, hc₁_eq e₂ w hw₂ h2]
            split_ifs
            · exact hswap_inj.ne (hc' e₁ e₂ hne ⟨w, hw₁, hw₂⟩)
            · exact hc' e₁ e₂ hne ⟨w, hw₁, hw₂⟩
          · push Not at h2
            rw [hc₁_eq e₁ w hw₁ h1, hc₁_other e₂ h2.1 h2.2]
            split_ifs
            · rcases h1 with h1a | h1b
              · simp [swap, h1a, h2.2.symm]
              · simp [swap, h1b, Ne.symm hab, h2.1.symm]
            · rcases h1 with h1a | h1b
              · rw [h1a]; exact h2.1.symm
              · rw [h1b]; exact h2.2.symm
          · push Not at h1
            rw [hc₁_other e₁ h1.1 h1.2, hc₁_eq e₂ w hw₂ h2]
            split_ifs
            · rcases h2 with h2a | h2b
              · simp [swap, h2a, h1.2]
              · simp [swap, h2b, Ne.symm hab, h1.1]
            · rcases h2 with h2a | h2b
              · rw [h2a]; exact h1.1
              · rw [h2b]; exact h1.2
          · push Not at h1 h2
            rw [hc₁_other e₁ h1.1 h1.2, hc₁_other e₂ h2.1 h2.2]
            exact hc' e₁ e₂ hne ⟨w, hw₁, hw₂⟩
        have hc₁_u : ∀ e : H'.edgeSet, u ∈ (e : Sym2 V) → c₁ e ≠ b := by
          intro e hu
          by_cases hcol : c' e = a ∨ c' e = b
          · rw [hc₁_eq e u hu hcol]
            simp only [inComp, SimpleGraph.Reachable.refl u, ↓reduceIte]
            rcases hcol with hca | hcb
            · exact absurd hca (ha e hu)
            · simp [swap, hcb, Ne.symm hab, hab]
          · push Not at hcol
            rw [hc₁_other e hcol.1 hcol.2]
            exact hcol.2
        have hc₁_v : ∀ e : H'.edgeSet, v ∈ (e : Sym2 V) → c₁ e ≠ b := by
          intro e hv
          by_cases hcol : c' e = a ∨ c' e = b
          · rw [hc₁_eq e v hv hcol]
            simp only [inComp, hK_not_reach, ↓reduceIte]
            exact hb e hv
          · push Not at hcol
            rw [hc₁_other e hcol.1 hcol.2]
            exact hcol.2
        exact extend_with b c₁ hc₁_proper hc₁_u hc₁_v

/-! ### 2. Connected Graphs of Maximum Degree ≤ 2: Path / Cycle Decomposition -/

/-- A connected finite simple graph with `Δ ≤ 2` is either an isolated vertex, a path
on `m ≥ 2` vertices, or a cycle on `m ≥ 3` vertices. -/
theorem connected_maxDegree_le_two_structure {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ 2) :
    (Fintype.card V = 1) ∨
    (∃ (m : ℕ) (_ : 2 ≤ m) (p : Fin m ≃ V),
      ∀ i j : Fin m, G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∨
    (∃ (m : ℕ) (_ : 3 ≤ m) (p : Fin m ≃ V),
      ∀ i j : Fin m, G.Adj (p i) (p j) ↔
        (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) := by
  classical
  have hneV : Nonempty V := hconn.nonempty
  by_cases hcard1 : Fintype.card V = 1
  · exact Or.inl hcard1
  have hcard2 : 2 ≤ Fintype.card V := by
    have hpos := Fintype.card_pos (α := V)
    omega
  have hdeg_pos : ∀ v : V, 1 ≤ G.degree v := by
    intro v
    obtain ⟨w, hw⟩ : ∃ w : V, w ≠ v := by
      by_contra h; push Not at h
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => (h a).trans (h b).symm
      omega
    obtain ⟨p⟩ := hconn v w
    cases p with
    | nil => exact absurd rfl hw
    | @cons _ u _ hvu _ =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hvu⟩
  let IsChain (L : List V) : Prop :=
    L.Nodup ∧ L.IsChain G.Adj
  have hchain_len_le : ∀ L : List V, IsChain L → L.length ≤ Fintype.card V := fun L hL =>
    hL.1.length_le_card
  let validLens : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun l =>
    ∃ L : List V, IsChain L ∧ L.length = l
  have hvalid_ne : validLens.Nonempty := by
    obtain ⟨v₀⟩ := hneV
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), [v₀], ?_, rfl⟩⟩
    exact ⟨List.nodup_singleton v₀, List.isChain_singleton v₀⟩
  let m := validLens.max' hvalid_ne
  have hm_mem : m ∈ validLens := Finset.max'_mem validLens hvalid_ne
  obtain ⟨L, ⟨hL_nodup, hL_chain⟩, hL_len⟩ := (Finset.mem_filter.mp hm_mem).2
  have hm_max : ∀ L' : List V, IsChain L' → L'.length ≤ m := by
    intro L' hL'
    have hle := hchain_len_le L' hL'
    exact Finset.le_max' validLens L'.length
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), L', hL', rfl⟩)
  have hm_ge2 : 2 ≤ m := by
    obtain ⟨v₀⟩ := hneV
    have hd := hdeg_pos v₀
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hd
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hd
    have hadj : G.Adj v₀ w₀ := (G.mem_neighborFinset v₀ w₀).mp hw₀
    have h2 : IsChain [v₀, w₀] := ⟨by simp [G.ne_of_adj hadj], by simp [hadj]⟩
    exact hm_max [v₀, w₀] h2
  let f : Fin m → V := fun i => L.get (i.cast hL_len.symm)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hcast := List.nodup_iff_injective_get.mp hL_nodup hij
    exact Fin.ext (congrArg (Fin.val : Fin L.length → ℕ) hcast)
  have hf_adj_succ : ∀ (i : Fin m) (hi : i.val + 1 < m),
      G.Adj (f i) (f ⟨i.val + 1, hi⟩) := by
    intro i hi
    have h1 := List.isChain_iff_getElem.mp hL_chain i.val (by omega)
    simpa [f] using h1
  have hnb_head : ∀ w, G.Adj (f ⟨0, by omega⟩) w → w ∈ L := by
    intro w hadj
    by_contra hwL
    have hcons : IsChain (w :: L) := by
      refine ⟨List.nodup_cons.mpr ⟨hwL, hL_nodup⟩, ?_⟩
      cases hL_eq : L with
      | nil => simp [hL_eq] at hL_len; omega
      | cons a tl =>
        rw [List.isChain_cons_cons]
        have ha : a = f ⟨0, by omega⟩ := by simp [f, hL_eq]
        exact ⟨ha ▸ hadj.symm, hL_eq ▸ hL_chain⟩
    have hle := hm_max (w :: L) hcons
    simp [hL_len] at hle
  have hnb_last : ∀ w, G.Adj (f ⟨m - 1, by omega⟩) w → w ∈ L := by
    intro w hadj
    by_contra hwL
    have hsnoc : IsChain (L ++ [w]) := by
      refine ⟨?_, ?_⟩
      · rw [List.nodup_append]
        exact ⟨hL_nodup, List.nodup_singleton w, fun x hx y hy => by
          rw [List.mem_singleton.mp hy]; intro h; exact hwL (h ▸ hx)⟩
      · rw [List.isChain_iff_getElem]
        intro i hi
        simp only [List.length_append, List.length_singleton, hL_len] at hi
        by_cases hlt : i + 1 < m
        · have hget1 : (L ++ [w])[i] = L[i]'(by omega) := List.getElem_append_left (by omega)
          have hget2 : (L ++ [w])[i + 1] = L[i + 1]'(by omega) := List.getElem_append_left (by omega)
          rw [hget1, hget2]
          exact List.isChain_iff_getElem.mp hL_chain i (by omega)
        · have hi_eq : i = m - 1 := by omega
          have hget1 : (L ++ [w])[i] = f ⟨m - 1, by omega⟩ := by
            rw [List.getElem_append_left (by omega)]
            simp [f, hi_eq]
          have hget2 : (L ++ [w])[i + 1] = w := by
            have hidx : i + 1 = L.length := by omega
            simp [hidx]
          rw [hget1, hget2]
          exact hadj
    have hle := hm_max (L ++ [w]) hsnoc
    simp [hL_len] at hle
  have hmid_nbs : ∀ (i : Fin m), 0 < i.val → (him : i.val + 1 < m) →
      G.neighborFinset (f i) =
        {f ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩, f ⟨i.val + 1, him⟩} := by
    intro i hi0 him
    have hi_lt : i.val < m := i.isLt
    have h1 : G.Adj (f i) (f ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) := by
      have hstep := hf_adj_succ ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ (by dsimp; omega)
      have heq : (⟨(⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin m).val + 1, by dsimp; omega⟩ : Fin m) = i :=
        Fin.ext (by dsimp; omega)
      rw [heq] at hstep
      exact hstep.symm
    have h2 : G.Adj (f i) (f ⟨i.val + 1, him⟩) := hf_adj_succ i him
    have hne : f ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ ≠ f ⟨i.val + 1, him⟩ :=
      hf_inj.ne (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    have hsub : ({f ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩, f ⟨i.val + 1, him⟩} : Finset V) ⊆
        G.neighborFinset (f i) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [G.mem_neighborFinset]
      rcases hx with rfl | rfl
      · exact h1
      · exact h2
    have hcard_le : (G.neighborFinset (f i)).card ≤
        ({f ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩, f ⟨i.val + 1, him⟩} : Finset V).card := by
      rw [G.card_neighborFinset_eq_degree, Finset.card_pair hne]
      exact hdeg (f i)
    exact (Finset.eq_of_subset_of_card_le hsub hcard_le).symm
  have hwalk_in_L : ∀ {a b : V} (p : G.Walk a b), a ∈ L → b ∈ L := by
    have hclosed : ∀ x y, x ∈ L → G.Adj x y → y ∈ L := by
      intro x y hxL hxy
      obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hxL
      let i : Fin m := idx.cast hL_len
      have hi_lt : i.val < m := i.isLt
      have hfx : L.get idx = f i := by simp [f, i]
      rw [hfx] at hxy
      by_cases hi0 : i.val = 0
      · have hfi : f i = f ⟨0, by omega⟩ := congrArg f (Fin.ext hi0)
        exact hnb_head y (hfi ▸ hxy)
      · by_cases him : i.val + 1 = m
        · have hfi : f i = f ⟨m - 1, by omega⟩ := congrArg f (Fin.ext (by simp; omega))
          exact hnb_last y (hfi ▸ hxy)
        · have hy := (G.mem_neighborFinset (f i) y).mpr hxy
          rw [hmid_nbs i (by omega) (by omega)] at hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> exact List.get_mem L _
    intro a b p
    induction p with
    | nil => exact id
    | @cons x y z hxy _ ih => exact fun hx => ih (hclosed x y hx hxy)
  have hf_surj : Function.Surjective f := by
    intro v
    obtain ⟨p⟩ := hconn (f ⟨0, by omega⟩) v
    have hvL : v ∈ L := hwalk_in_L p (List.get_mem L _)
    obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hvL
    exact ⟨idx.cast hL_len, by simp [f]⟩
  let e : Fin m ≃ V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have head_nbs_sub : ∀ j : Fin m, G.Adj (f ⟨0, by omega⟩) (f j) →
      j.val = 1 ∨ j.val = m - 1 := by
    intro j hadj
    have hj_lt := j.isLt
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      exact absurd (hj_eq ▸ hadj) (G.loopless.irrefl _)
    · by_cases hjm : j.val + 1 = m
      · exact Or.inr (by omega)
      · have h0mem : f ⟨0, by omega⟩ ∈ G.neighborFinset (f j) :=
          (G.mem_neighborFinset _ _).mpr hadj.symm
        rw [hmid_nbs j (by omega) (by omega)] at h0mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at h0mem
        rcases h0mem with h | h
        · have hv := congrArg Fin.val (hf_inj h); simp at hv; exact Or.inl (by omega)
        · have hv := congrArg Fin.val (hf_inj h); simp at hv
  have last_nbs_sub : ∀ j : Fin m, G.Adj (f ⟨m - 1, by omega⟩) (f j) →
      j.val = m - 2 ∨ j.val = 0 := by
    intro j hadj
    have hj_lt := j.isLt
    by_cases hjm : j.val = m - 1
    · have hj_eq : j = ⟨m - 1, by omega⟩ := Fin.ext hjm
      exact absurd (hj_eq ▸ hadj) (G.loopless.irrefl _)
    · by_cases hj0 : j.val = 0
      · exact Or.inr hj0
      · have hmem : f ⟨m - 1, by omega⟩ ∈ G.neighborFinset (f j) :=
          (G.mem_neighborFinset _ _).mpr hadj.symm
        rw [hmid_nbs j (by omega) (by omega)] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · have hv := congrArg Fin.val (hf_inj h); simp at hv; omega
        · have hv := congrArg Fin.val (hf_inj h); simp at hv; exact Or.inl (by omega)
  by_cases hcyc : G.Adj (f ⟨0, by omega⟩) (f ⟨m - 1, by omega⟩) ∧ 3 ≤ m
  · refine Or.inr (Or.inr ⟨m, hcyc.2, e, ?_⟩)
    intro i j
    change G.Adj (f i) (f j) ↔ _
    have hi_lt := i.isLt; have hj_lt := j.isLt
    constructor
    · intro hadj
      by_cases hi0 : i.val = 0
      · have hfi : f i = f ⟨0, by omega⟩ := congrArg f (Fin.ext hi0)
        rcases head_nbs_sub j (hfi ▸ hadj) with hj1 | hjm
        · left; rw [hi0, hj1]; exact Nat.mod_eq_of_lt (by omega)
        · right
          rw [hi0, hjm]
          have hadd : m - 1 + 1 = m := by omega
          rw [hadd, Nat.mod_self]
      · by_cases him : i.val + 1 = m
        · have hfi : f i = f ⟨m - 1, by omega⟩ := congrArg f (Fin.ext (by simp; omega))
          rcases last_nbs_sub j (hfi ▸ hadj) with hjm2 | hj0
          · right; rw [hjm2, Nat.mod_eq_of_lt (by omega)]; omega
          · left; rw [him, hj0, Nat.mod_self]
        · have hjmem : f j ∈ G.neighborFinset (f i) := (G.mem_neighborFinset _ _).mpr hadj
          rw [hmid_nbs i (by omega) (by omega)] at hjmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hjmem
          rcases hjmem with h | h
          · right
            have hv := congrArg Fin.val (hf_inj h); simp at hv
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          · left
            have hv := congrArg Fin.val (hf_inj h); simp at hv
            rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rintro (h | h)
      · by_cases hi : i.val + 1 < m
        · rw [Nat.mod_eq_of_lt hi] at h
          have hj : j = ⟨i.val + 1, hi⟩ := Fin.ext h.symm
          rw [hj]; exact hf_adj_succ i hi
        · have him : i.val + 1 = m := by omega
          rw [him, Nat.mod_self] at h
          have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext (by simp; omega)
          have hj_eq : j = ⟨0, by omega⟩ := Fin.ext h.symm
          rw [hi_eq, hj_eq]; exact hcyc.1.symm
      · by_cases hj : j.val + 1 < m
        · rw [Nat.mod_eq_of_lt hj] at h
          have hi : i = ⟨j.val + 1, hj⟩ := Fin.ext h.symm
          rw [hi]; exact (hf_adj_succ j hj).symm
        · have hjm : j.val + 1 = m := by omega
          rw [hjm, Nat.mod_self] at h
          have hm0 : 0 < m := by omega
          have hml : m - 1 < m := by omega
          have hj_eq : j = ⟨m - 1, hml⟩ := Fin.ext (by dsimp; omega)
          have hi_eq : i = ⟨0, hm0⟩ := Fin.ext h.symm
          rw [hi_eq, hj_eq]
          exact hcyc.1
  · refine Or.inr (Or.inl ⟨m, hm_ge2, e, ?_⟩)
    intro i j
    change G.Adj (f i) (f j) ↔ _
    have hi_lt := i.isLt; have hj_lt := j.isLt
    constructor
    · intro hadj
      by_cases hi0 : i.val = 0
      · have hfi : f i = f ⟨0, by omega⟩ := congrArg f (Fin.ext hi0)
        rcases head_nbs_sub j (hfi ▸ hadj) with hj1 | hjm
        · left; omega
        · by_cases hm2 : m = 2
          · left; omega
          · exfalso; apply hcyc
            refine ⟨?_, by omega⟩
            have hj_eq : j = ⟨m - 1, by omega⟩ := Fin.ext hjm
            rw [← hj_eq, ← hfi]; exact hadj
      · by_cases him : i.val + 1 = m
        · have hfi : f i = f ⟨m - 1, by omega⟩ := congrArg f (Fin.ext (by simp; omega))
          rcases last_nbs_sub j (hfi ▸ hadj) with hjm2 | hj0
          · right; omega
          · by_cases hm2 : m = 2
            · right; omega
            · exfalso; apply hcyc
              refine ⟨?_, by omega⟩
              have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
              rw [← hj_eq, ← hfi]; exact hadj.symm
        · have hjmem : f j ∈ G.neighborFinset (f i) := (G.mem_neighborFinset _ _).mpr hadj
          rw [hmid_nbs i (by omega) (by omega)] at hjmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hjmem
          rcases hjmem with h | h
          · right; have hv := congrArg Fin.val (hf_inj h); simp at hv; omega
          · left; have hv := congrArg Fin.val (hf_inj h); simp at hv; omega
    · rintro (h | h)
      · have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext h.symm
        rw [hj]; exact hf_adj_succ i (by omega)
      · have hi : i = ⟨j.val + 1, by omega⟩ := Fin.ext h.symm
        rw [hi]; exact (hf_adj_succ j (by omega)).symm

/-! ### 3. Total Coloring for Δ = 0, 1, 2 -/

/-- Any simple graph with `maxDegree = 0` is totally 2-colorable. -/
theorem totalColorable_maxDegree_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : G.maxDegree = 0) :
    G.TotalColorable 2 := by
  have hno : ∀ u v, ¬ G.Adj u v := by
    intro u v huv
    have hd : 1 ≤ G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
    have hle := G.degree_le_maxDegree u
    omega
  refine ⟨fun _ => 0, ?_, ?_, ?_⟩
  · intro u v huv; exact absurd huv (hno u v)
  · intro e _ _ _
    induction he : (e : Sym2 V) using Sym2.ind with
    | _ u v => exact absurd (G.mem_edgeSet.mp (he ▸ e.2)) (hno u v)
  · intro _ e _
    induction he : (e : Sym2 V) using Sym2.ind with
    | _ u v => exact absurd (G.mem_edgeSet.mp (he ▸ e.2)) (hno u v)

/-- Any simple graph with `maxDegree ≤ 1` is totally 3-colorable. -/
theorem totalColorable_maxDegree_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 1) :
    G.TotalColorable 3 := by
  classical
  let indepSets := (Finset.univ : Finset (Finset V)).filter fun I =>
    ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v
  have hne : indepSets.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image indepSets Finset.card hne
  have hI_ind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v := (Finset.mem_filter.mp hI_mem).2
  have hI_dom : ∀ u, u ∉ I → ∃ w ∈ I, G.Adj u w := by
    intro u hu
    by_contra h
    push Not at h
    have hI' : insert u I ∈ indepSets := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro x hx y hy
      simp only [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact G.loopless.irrefl _
      · exact h y hy
      · exact fun hadj => h x hx hadj.symm
      · exact hI_ind x hx y hy
    have hle := hI_max (insert u I) hI'
    rw [Finset.card_insert_of_notMem hu] at hle
    omega
  refine ⟨Sum.elim (fun v => if v ∈ I then (0 : Fin 3) else 1) (fun _ => (2 : Fin 3)), ?_, ?_, ?_⟩
  · intro u v huv
    dsimp only [Sum.elim_inl]
    by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
    · exact absurd huv (hI_ind u hu v hv)
    · simp [hu, hv]
    · simp [hu, hv]
    · obtain ⟨w, hwI, huw⟩ := hI_dom u hu
      have hwv : w ≠ v := fun h => hv (h ▸ hwI)
      have h2 : 2 ≤ G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]
        have hsub : ({w, v} : Finset V) ⊆ G.neighborFinset u := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [G.mem_neighborFinset]; rcases hx with rfl | rfl; exact huw; exact huv
        calc 2 = ({w, v} : Finset V).card := (Finset.card_pair hwv).symm
          _ ≤ (G.neighborFinset u).card := Finset.card_le_card hsub
      have := G.degree_le_maxDegree u
      omega
  · intro e f hef ⟨v, hv₁, hv₂⟩
    exfalso
    have h1 := G.toMultigraph_degree_eq v
    have hle : G.toMultigraph.degree v ≤ 1 := by
      rw [h1]; exact (G.degree_le_maxDegree v).trans hΔ
    rw [G.toMultigraph.degree_eq_card_filter v] at hle
    have hsub : ({e, f} : Finset G.edgeSet) ⊆
        Finset.univ.filter fun x : G.edgeSet => v ∈ G.toMultigraph.ends x := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hx with rfl | rfl <;> assumption
    have h2 : 2 ≤ ({e, f} : Finset G.edgeSet).card := by rw [Finset.card_pair hef]
    exact absurd (h2.trans (Finset.card_le_card hsub)) (by omega)
  · intro v _ _
    dsimp only [Sum.elim_inl, Sum.elim_inr]
    split_ifs <;> decide

/-- If every connected component `c` of a simple graph `G` induces a totally `k`-colorable
graph, then `G` is totally `k`-colorable. -/
theorem simpleGraph_totalColorable_of_components {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hcomp : ∀ c : G.ConnectedComponent, (G.induce c.supp).TotalColorable k) :
    G.TotalColorable k := by
  classical
  choose fC hfC using hcomp
  have hfC_congr_v : ∀ {c₁ c₂ : G.ConnectedComponent} (_ : c₁ = c₂) (v : V)
      (hv₁ : v ∈ c₁.supp) (hv₂ : v ∈ c₂.supp),
      fC c₁ (Sum.inl ⟨v, hv₁⟩) = fC c₂ (Sum.inl ⟨v, hv₂⟩) := by
    rintro c _ rfl v _ _; rfl
  have hfC_congr_e : ∀ {c₁ c₂ : G.ConnectedComponent} (_ : c₁ = c₂)
      (e₁ : (G.induce c₁.supp).edgeSet) (e₂ : (G.induce c₂.supp).edgeSet)
      (_ : (e₁ : Sym2 c₁.supp).map Subtype.val = (e₂ : Sym2 c₂.supp).map Subtype.val),
      fC c₁ (Sum.inr e₁) = fC c₂ (Sum.inr e₂) := by
    rintro c _ rfl e₁ e₂ hmap
    have heq : e₁ = e₂ := Subtype.ext (Sym2.map.injective Subtype.val_injective hmap)
    rw [heq]
  have hv_mem : ∀ v : V, v ∈ (G.connectedComponentMk v).supp := fun _ => rfl
  let edgeComp (e : G.edgeSet) : G.ConnectedComponent := G.connectedComponentMk e.1.out.1
  have hedge_in : ∀ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) → v ∈ (edgeComp e).supp := by
    intro e v hv
    set a := e.1.out.1
    set b := e.1.out.2
    have hq : s(a, b) = e.1 := Quot.out_eq e.1
    have hab : G.Adj a b := G.mem_edgeSet.mp (hq ▸ e.2)
    rw [← hq, Sym2.mem_iff] at hv
    change G.connectedComponentMk v = G.connectedComponentMk a
    rcases hv with rfl | rfl
    · rfl
    · exact SimpleGraph.ConnectedComponent.eq.mpr hab.symm.reachable
  let fv : V → Fin k := fun v => fC (G.connectedComponentMk v) (Sum.inl ⟨v, hv_mem v⟩)
  let fe : G.edgeSet → Fin k := fun e =>
    fC (edgeComp e) (Sum.inr (liftInduceEdge e (hedge_in e)))
  refine ⟨Sum.elim fv fe, ?_, ?_, ?_⟩
  · intro u v huv
    dsimp only [Sum.elim_inl, fv]
    have hc : G.connectedComponentMk u = G.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.eq.mpr huv.reachable
    have hv' : v ∈ (G.connectedComponentMk u).supp := hc.symm
    have hne := (hfC (G.connectedComponentMk u)).1 ⟨u, hv_mem u⟩ ⟨v, hv'⟩ huv
    rw [hfC_congr_v hc v hv' (hv_mem v)] at hne
    exact hne
  · intro e₁ e₂ hne ⟨v, hv₁, hv₂⟩
    dsimp only [Sum.elim_inr, fe]
    have hc₁ : G.connectedComponentMk v = edgeComp e₁ := hedge_in e₁ v hv₁
    have hc₂ : G.connectedComponentMk v = edgeComp e₂ := hedge_in e₂ v hv₂
    have hc : edgeComp e₁ = edgeComp e₂ := hc₁.symm.trans hc₂
    let hS₂ : ∀ x ∈ (e₂ : Sym2 V), x ∈ (edgeComp e₁).supp := fun x hx => hc ▸ hedge_in e₂ x hx
    let e₁' := liftInduceEdge e₁ (hedge_in e₁)
    let e₂' := liftInduceEdge e₂ hS₂
    have hne' : e₁' ≠ e₂' := fun heq => hne (liftInduceEdge_injective _ _ heq)
    have hdiff := (hfC (edgeComp e₁)).2.1 e₁' e₂' hne'
      ⟨⟨v, hc₁⟩, mem_liftInduceEdge e₁ _ hv₁ hc₁, mem_liftInduceEdge e₂ hS₂ hv₂ hc₁⟩
    rw [hfC_congr_e hc e₂' (liftInduceEdge e₂ (hedge_in e₂))
      ((liftInduceEdge_map _ _).trans (liftInduceEdge_map _ _).symm)] at hdiff
    exact hdiff
  · intro v e hv
    dsimp only [Sum.elim_inl, Sum.elim_inr, fv, fe]
    have hc : G.connectedComponentMk v = edgeComp e := hedge_in e v hv
    have hdiff := (hfC (edgeComp e)).2.2 ⟨v, hc⟩ (liftInduceEdge e (hedge_in e))
      (mem_liftInduceEdge e (hedge_in e) hv hc)
    rw [hfC_congr_v hc.symm v hc (hv_mem v)] at hdiff
    exact hdiff

/-- Helper: verify a cycle total coloring from index functions `fv_idx` and `fe_dir`. -/
private lemma cycle_totalColoring_of_dir {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {m k : ℕ} (hm : 3 ≤ m) (p : Fin m ≃ W)
    (hcyc : ∀ i j : Fin m, H.Adj (p i) (p j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val)
    (fv_idx : Fin m → Fin k) (fe_dir : Fin m → Fin k)
    (hvv : ∀ i j : Fin m, (i.val + 1) % m = j.val → fv_idx i ≠ fv_idx j)
    (hee : ∀ i j : Fin m, (i.val + 1) % m = j.val → fe_dir i ≠ fe_dir j)
    (hvo : ∀ i : Fin m, fv_idx i ≠ fe_dir i)
    (hvi : ∀ i j : Fin m, (i.val + 1) % m = j.val → fv_idx j ≠ fe_dir i) :
    ∃ fe : H.edgeSet → Fin k,
      H.IsTotalColoring (Sum.elim (fun w => fv_idx (p.symm w)) fe) ∧
      (∀ (v : W) (e : H.edgeSet), v ∈ (e : Sym2 W) →
        ∃ (i j : Fin m), (i.val + 1) % m = j.val ∧ (i = p.symm v ∨ j = p.symm v) ∧ fe e = fe_dir i) := by
  classical
  have hnotboth : ∀ i j : Fin m, ¬ ((i.val + 1) % m = j.val ∧ (j.val + 1) % m = i.val) := by
    intro i j ⟨h1, h2⟩
    have hlt1 := i.isLt; have hlt2 := j.isLt
    by_cases hi : i.val + 1 < m <;> by_cases hj : j.val + 1 < m
    · rw [Nat.mod_eq_of_lt hi] at h1; rw [Nat.mod_eq_of_lt hj] at h2; omega
    · have : j.val + 1 = m := by omega
      rw [this, Nat.mod_self] at h2; rw [Nat.mod_eq_of_lt hi] at h1; omega
    · have : i.val + 1 = m := by omega
      rw [this, Nat.mod_self] at h1; rw [Nat.mod_eq_of_lt hj] at h2; omega
    · have hi_eq : i.val + 1 = m := by omega
      rw [hi_eq, Nat.mod_self] at h1
      have hj_eq : j.val + 1 = m := by omega
      omega
  have hpos : 0 < k := by
    by_contra hk0
    have hk : k = 0 := by omega
    exact Fin.elim0 (hk ▸ fv_idx ⟨0, by omega⟩)
  let fe_sym (i j : Fin m) : Fin k :=
    if (i.val + 1) % m = j.val ∧ (j.val + 1) % m ≠ i.val then fe_dir i
    else if (j.val + 1) % m = i.val ∧ (i.val + 1) % m ≠ j.val then fe_dir j
    else ⟨0, hpos⟩
  have hsym : ∀ i j, fe_sym i j = fe_sym j i := fun i j => by
    dsimp only [fe_sym]; split_ifs <;> tauto
  let fe : H.edgeSet → Fin k := fun e =>
    Sym2.lift ⟨fun u v => fe_sym (p.symm u) (p.symm v), fun u v => hsym _ _⟩ e.1
  have hfe_mk : ∀ (u v : W) (h : H.Adj u v),
      fe ⟨s(u, v), H.mem_edgeSet.mpr h⟩ = fe_sym (p.symm u) (p.symm v) := fun _ _ _ => rfl
  have hcanon : ∀ (v : W) (e : H.edgeSet), v ∈ (e : Sym2 W) →
      ∃ (i j : Fin m), (i.val + 1) % m = j.val ∧ (i = p.symm v ∨ j = p.symm v) ∧
        (e : Sym2 W) = s(p i, p j) ∧ fe e = fe_dir i := by
    intro v e hve
    induction he : (e : Sym2 W) using Sym2.ind with
    | _ x y =>
      have hxy : H.Adj x y := H.mem_edgeSet.mp (he ▸ e.2)
      have he_eq : e = ⟨s(x, y), H.mem_edgeSet.mpr hxy⟩ := Subtype.ext he
      have hfe_val : fe e = fe_sym (p.symm x) (p.symm y) := by rw [he_eq, hfe_mk x y hxy]
      have hc := (hcyc (p.symm x) (p.symm y)).mp (by simpa using hxy)
      rw [he, Sym2.mem_iff] at hve
      rcases hc with hxy' | hyx'
      · refine ⟨p.symm x, p.symm y, hxy', ?_, by simp, ?_⟩
        · rcases hve with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
        · rw [hfe_val]; dsimp only [fe_sym]
          have hnb := fun h => hnotboth (p.symm x) (p.symm y) ⟨hxy', h⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hxy', hnb⟩)]
      · refine ⟨p.symm y, p.symm x, hyx', ?_, by simp [Sym2.eq_swap], ?_⟩
        · rcases hve with rfl | rfl; exact Or.inr rfl; exact Or.inl rfl
        · rw [hfe_val, hsym]; dsimp only [fe_sym]
          have hnb := fun h => hnotboth (p.symm y) (p.symm x) ⟨hyx', h⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hyx', hnb⟩)]
  refine ⟨fe, ⟨?_, ?_, ?_⟩, fun v e hv => ?_⟩
  · intro u v huv
    dsimp only [Sum.elim_inl]
    rcases (hcyc (p.symm u) (p.symm v)).mp (by simpa using huv) with h | h
    · exact hvv _ _ h
    · exact (hvv _ _ h).symm
  · intro e₁ e₂ hne ⟨v, hv₁, hv₂⟩
    dsimp only [Sum.elim_inr]
    obtain ⟨i₁, j₁, hstep₁, hiv₁, hs₁, hfe₁⟩ := hcanon v e₁ hv₁
    obtain ⟨i₂, j₂, hstep₂, hiv₂, hs₂, hfe₂⟩ := hcanon v e₂ hv₂
    rw [hfe₁, hfe₂]
    rcases hiv₁ with hi₁ | hj₁ <;> rcases hiv₂ with hi₂ | hj₂
    · exfalso
      have hi : i₁ = i₂ := hi₁.trans hi₂.symm
      have hj : j₁ = j₂ := Fin.ext (hstep₁.symm.trans (by rw [hi]; exact hstep₂))
      exact hne (Subtype.ext (hs₁.trans (by rw [hi, hj, ← hs₂])))
    · rw [hj₂, ← hi₁] at hstep₂; exact (hee i₂ i₁ hstep₂).symm
    · rw [hj₁, ← hi₂] at hstep₁; exact hee i₁ i₂ hstep₁
    · exfalso
      have hj : j₁ = j₂ := hj₁.trans hj₂.symm
      have hi : i₁ = i₂ := by
        have h1' := i₁.isLt; have h2' := i₂.isLt
        have hjeq : j₁.val = j₂.val := congrArg Fin.val hj
        apply Fin.ext
        by_cases ha1 : i₁.val + 1 < m <;> by_cases ha2 : i₂.val + 1 < m
        · rw [Nat.mod_eq_of_lt ha1] at hstep₁; rw [Nat.mod_eq_of_lt ha2] at hstep₂; omega
        · have : i₂.val + 1 = m := by omega
          rw [this, Nat.mod_self] at hstep₂; rw [Nat.mod_eq_of_lt ha1] at hstep₁; omega
        · have : i₁.val + 1 = m := by omega
          rw [this, Nat.mod_self] at hstep₁; rw [Nat.mod_eq_of_lt ha2] at hstep₂; omega
        · omega
      exact hne (Subtype.ext (hs₁.trans (by rw [hi, hj, ← hs₂])))
  · intro v e hv
    dsimp only [Sum.elim_inl, Sum.elim_inr]
    obtain ⟨i, j, hstep, hiv, _, hfe⟩ := hcanon v e hv
    rw [hfe]
    rcases hiv with hi | hj
    · rw [← hi]; exact hvo i
    · rw [← hj]; exact hvi i j hstep
  · obtain ⟨i, j, hstep, hiv, _, hfe⟩ := hcanon v e hv
    exact ⟨i, j, hstep, hiv, hfe⟩

/-- Explicit 4-total-coloring of any connected simple graph of maximum degree ≤ 2. -/
private lemma totalColorable_connected_maxDegree_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ 2) :
    G.TotalColorable 4 := by
  classical
  rcases connected_maxDegree_le_two_structure G hconn hdeg with
      h1 | ⟨m, hm, p, hpath⟩ | ⟨m, hm, p, hcyc⟩
  · have hno : ∀ u v, ¬ G.Adj u v := fun u v huv =>
      G.ne_of_adj huv (Fintype.card_le_one_iff.mp h1.le u v)
    refine ⟨fun _ => 0, fun u v h => absurd h (hno u v), fun e _ _ _ => ?_, fun _ e _ => ?_⟩
    · induction he : (e : Sym2 V) using Sym2.ind with
      | _ u v => exact absurd (G.mem_edgeSet.mp (he ▸ e.2)) (hno u v)
    · induction he : (e : Sym2 V) using Sym2.ind with
      | _ u v => exact absurd (G.mem_edgeSet.mp (he ▸ e.2)) (hno u v)
  · let fv : V → Fin 4 := fun v => ⟨(p.symm v).val % 3, by omega⟩
    let fe_pair (i j : Fin m) : Fin 4 := ⟨(min i.val j.val + 2) % 3, by omega⟩
    have hfe_symm : ∀ i j, fe_pair i j = fe_pair j i := fun i j => by simp [fe_pair, min_comm]
    let fe : G.edgeSet → Fin 4 := fun e =>
      Sym2.lift ⟨fun u v => fe_pair (p.symm u) (p.symm v), fun u v => hfe_symm _ _⟩ e.1
    have hfe_mk : ∀ u v (h : G.Adj u v), fe ⟨s(u, v), G.mem_edgeSet.mpr h⟩ =
        fe_pair (p.symm u) (p.symm v) := fun _ _ _ => rfl
    refine ⟨Sum.elim fv fe, ?_, ?_, ?_⟩
    · intro u v huv
      have hadj := (hpath (p.symm u) (p.symm v)).mp (by simpa using huv)
      dsimp only [Sum.elim_inl, fv]
      intro heq
      have hv := congrArg Fin.val heq; dsimp only at hv
      omega
    · intro e₁ e₂ hne ⟨v, hv₁, hv₂⟩
      induction h1 : (e₁ : Sym2 V) using Sym2.ind with
      | _ a b =>
        induction h2 : (e₂ : Sym2 V) using Sym2.ind with
        | _ c d =>
          have hab : G.Adj a b := G.mem_edgeSet.mp (h1 ▸ e₁.2)
          have hcd : G.Adj c d := G.mem_edgeSet.mp (h2 ▸ e₂.2)
          have he₁_eq : e₁ = ⟨s(a, b), G.mem_edgeSet.mpr hab⟩ := Subtype.ext h1
          have he₂_eq : e₂ = ⟨s(c, d), G.mem_edgeSet.mpr hcd⟩ := Subtype.ext h2
          dsimp only [Sum.elim_inr]
          rw [he₁_eq, he₂_eq, hfe_mk a b hab, hfe_mk c d hcd]
          have hp1 := (hpath (p.symm a) (p.symm b)).mp (by simpa using hab)
          have hp2 := (hpath (p.symm c) (p.symm d)).mp (by simpa using hcd)
          rw [h1, Sym2.mem_iff] at hv₁
          rw [h2, Sym2.mem_iff] at hv₂
          have hne_s : s(a, b) ≠ s(c, d) := fun h => hne (Subtype.ext (h1.trans (h.trans h2.symm)))
          have hneq_v : ∀ {x y : V}, s(v, x) ≠ s(v, y) → (p.symm x).val ≠ (p.symm y).val := by
            intro x y hxy heq
            exact hxy (by rw [p.symm.injective (Fin.ext heq)])
          have hmins : min (p.symm a).val (p.symm b).val + 1 = min (p.symm c).val (p.symm d).val ∨
              min (p.symm c).val (p.symm d).val + 1 = min (p.symm a).val (p.symm b).val := by
            rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl
            · have := hneq_v hne_s; omega
            · have := hneq_v (by rwa [Sym2.eq_swap (a := c)] at hne_s); omega
            · have := hneq_v (by rwa [Sym2.eq_swap (a := a)] at hne_s); omega
            · have := hneq_v (by rwa [Sym2.eq_swap (a := a), Sym2.eq_swap (a := c)] at hne_s); omega
          intro heq
          have hv := congrArg Fin.val heq; simp only [fe_pair] at hv
          omega
    · intro v e hv
      induction h1 : (e : Sym2 V) using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := G.mem_edgeSet.mp (h1 ▸ e.2)
        have he_eq : e = ⟨s(a, b), G.mem_edgeSet.mpr hab⟩ := Subtype.ext h1
        dsimp only [Sum.elim_inl, Sum.elim_inr]
        rw [he_eq, hfe_mk a b hab]
        have hp1 := (hpath (p.symm a) (p.symm b)).mp (by simpa using hab)
        rw [h1, Sym2.mem_iff] at hv
        intro heq
        have hval := congrArg Fin.val heq; simp only [fv, fe_pair] at hval
        rcases hv with rfl | rfl <;> omega
  · let fv_nat (i : Fin m) : ℕ :=
      if m % 3 = 0 then i.val % 3
      else if m % 3 = 1 then
        if i.val = m - 1 then 3 else i.val % 3
      else
        if i.val = m - 2 then 3
        else if i.val = m - 1 then 1
        else i.val % 3
    let fe_nat (i : Fin m) : ℕ :=
      if m % 3 = 0 then (i.val + 2) % 3
      else if m % 3 = 1 then
        if i.val = m - 3 then 3
        else if i.val = m - 2 then 0
        else if i.val = m - 1 then 1
        else (i.val + 2) % 3
      else
        if i.val = m - 3 then 1
        else if i.val = m - 2 then 2
        else if i.val = m - 1 then 3
        else (i.val + 2) % 3
    have hfv_lt : ∀ i, fv_nat i < 4 := fun i => by dsimp only [fv_nat]; split_ifs <;> omega
    have hfe_lt : ∀ i, fe_nat i < 4 := fun i => by dsimp only [fe_nat]; split_ifs <;> omega
    let fv_idx (i : Fin m) : Fin 4 := ⟨fv_nat i, hfv_lt i⟩
    let fe_dir (i : Fin m) : Fin 4 := ⟨fe_nat i, hfe_lt i⟩
    have hstep_dich : ∀ i j : Fin m, (i.val + 1) % m = j.val →
        (i.val + 1 < m ∧ j.val = i.val + 1) ∨ (i.val = m - 1 ∧ j.val = 0) := by
      intro i j h1; have hi := i.isLt
      by_cases hlt : i.val + 1 < m
      · left; exact ⟨hlt, ((Nat.mod_eq_of_lt hlt).symm.trans h1).symm⟩
      · right; have : i.val + 1 = m := by omega
        rw [this, Nat.mod_self] at h1; exact ⟨by omega, h1.symm⟩
    obtain ⟨fe, hcol, _⟩ := cycle_totalColoring_of_dir hm p hcyc fv_idx fe_dir
      (by
        intro i j h1 heq
        have hv : fv_nat i = fv_nat j := congrArg Fin.val heq
        have hi := i.isLt; have hj := j.isLt; have hstep := hstep_dich i j h1
        dsimp only [fv_nat] at hv
        split_ifs at hv <;> (rcases hstep with ⟨_, _⟩ | ⟨_, _⟩ <;> omega))
      (by
        intro i j h1 heq
        have hv : fe_nat i = fe_nat j := congrArg Fin.val heq
        have hi := i.isLt; have hj := j.isLt; have hstep := hstep_dich i j h1
        dsimp only [fe_nat] at hv
        split_ifs at hv <;> (rcases hstep with ⟨_, _⟩ | ⟨_, _⟩ <;> omega))
      (by
        intro i heq
        have hv : fv_nat i = fe_nat i := congrArg Fin.val heq
        have hi := i.isLt
        dsimp only [fv_nat, fe_nat] at hv
        split_ifs at hv <;> omega)
      (by
        intro i j h1 heq
        have hv : fv_nat j = fe_nat i := congrArg Fin.val heq
        have hi := i.isLt; have hj := j.isLt; have hstep := hstep_dich i j h1
        dsimp only [fv_nat, fe_nat] at hv
        split_ifs at hv <;> (rcases hstep with ⟨_, _⟩ | ⟨_, _⟩ <;> omega))
    exact ⟨Sum.elim (fun v => fv_idx (p.symm v)) fe, hcol⟩

/-- Any finite simple graph with `maxDegree ≤ 2` is totally 4-colorable. -/
theorem totalColorable_maxDegree_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 2) :
    G.TotalColorable 4 := by
  classical
  apply simpleGraph_totalColorable_of_components
  intro c
  exact totalColorable_connected_maxDegree_le_two (G.induce c.supp) (connected_induce_supp G c)
    (fun v => (induce_degree_le_simple G c.supp v).trans ((G.degree_le_maxDegree v.1).trans hΔ))

/-! ### 4. Rosenfeld–Vijayaditya (1971): Δ ≤ 3 → Totally 5-Colorable -/

private def pickAvoid2 (x y : Fin 3) : Fin 3 :=
  if (0 : Fin 3) ≠ x ∧ (0 : Fin 3) ≠ y then 0
  else if (1 : Fin 3) ≠ x ∧ (1 : Fin 3) ≠ y then 1
  else 2

private lemma pickAvoid2_ne (x y : Fin 3) : pickAvoid2 x y ≠ x ∧ pickAvoid2 x y ≠ y := by
  fin_cases x <;> fin_cases y <;> decide

/-- 2-choosability of even cycles `Fin (2 * k)` (`k ≥ 2`) with lists `Fin 3 \ {b i}`. -/
private lemma even_cycle_list_color_fin3 {k : ℕ} (hk : 2 ≤ k) (b : Fin (2 * k) → Fin 3) :
    ∃ fv : Fin (2 * k) → Fin 3,
      (∀ i, fv i ≠ b i) ∧
      (∀ i : Fin (2 * k), fv i ≠ fv ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) := by
  classical
  by_cases hall : ∀ i : Fin (2 * k), b i = b ⟨0, by omega⟩
  · let c₀ := b ⟨0, by omega⟩
    let c₁ : Fin 3 := ⟨(c₀.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
    let c₂ : Fin 3 := ⟨(c₀.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
    have hc12 : c₁ ≠ c₂ := by
      intro h; have := congrArg Fin.val h; simp only [c₁, c₂] at this; omega
    have hc10 : c₁ ≠ c₀ := by
      intro h; have := congrArg Fin.val h; simp only [c₁] at this; omega
    have hc20 : c₂ ≠ c₀ := by
      intro h; have := congrArg Fin.val h; simp only [c₂] at this; omega
    refine ⟨fun i => if i.val % 2 = 0 then c₁ else c₂, ?_, ?_⟩
    · intro i
      dsimp only
      rw [hall i]
      split_ifs
      · exact hc10
      · exact hc20
    · intro i
      dsimp only
      have hi := i.isLt
      by_cases hlt : i.val + 1 < 2 * k
      · simp only [Nat.mod_eq_of_lt hlt]
        by_cases hp : i.val % 2 = 0
        · have hp' : (i.val + 1) % 2 ≠ 0 := by omega
          simp only [hp, hp', ↓reduceIte]; exact hc12
        · have hp' : (i.val + 1) % 2 = 0 := by omega
          simp only [hp, hp', ↓reduceIte]; exact hc12.symm
      · have hlast : i.val + 1 = 2 * k := by omega
        have hp : i.val % 2 ≠ 0 := by omega
        simp only [hlast, Nat.mod_self, hp, Nat.zero_mod, ↓reduceIte]
        exact hc12.symm
  · have hex : ∃ r : Fin (2 * k),
        b r ≠ b ⟨(r.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
      by_contra h
      push Not at h
      apply hall
      intro i
      have hwalk : ∀ t : ℕ, (ht : t < 2 * k) → b ⟨t, ht⟩ = b ⟨0, by omega⟩ := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ t ih =>
          intro ht
          have hprev := h ⟨t, by omega⟩
          have hmod : (t + 1) % (2 * k) = t + 1 := Nat.mod_eq_of_lt ht
          have heq : (⟨(t + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = ⟨t + 1, ht⟩ :=
            Fin.ext hmod
          rw [← heq, ← hprev]
          exact ih (by omega)
      exact hwalk i.val i.isLt
    obtain ⟨r, hr⟩ := hex
    let idx (t : ℕ) : Fin (2 * k) := ⟨(r.val + 1 + t) % (2 * k), Nat.mod_lt _ (by omega)⟩
    let col : ℕ → Fin 3 := Nat.rec (b r) (fun t prev => pickAvoid2 (b (idx (t + 1))) prev)
    have hcol_ne_b : ∀ t : ℕ, t < 2 * k → col t ≠ b (idx t) := by
      intro t _
      cases t with
      | zero =>
        change b r ≠ b ⟨(r.val + 1 + 0) % (2 * k), _⟩
        simpa using hr
      | succ t =>
        exact (pickAvoid2_ne _ _).1
    have hcol_ne_prev : ∀ t : ℕ, col (t + 1) ≠ col t := fun t => (pickAvoid2_ne _ _).2
    have hidx_last : idx (2 * k - 1) = r := by
      apply Fin.ext
      dsimp only [idx]
      have : r.val + 1 + (2 * k - 1) = r.val + 2 * k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
    let tOf (i : Fin (2 * k)) : ℕ := (i.val + 2 * k - (r.val + 1) % (2 * k)) % (2 * k)
    have htOf_lt : ∀ i, tOf i < 2 * k := fun i => Nat.mod_lt _ (by omega)
    have hidx_tOf : ∀ i, idx (tOf i) = i := by
      intro i
      apply Fin.ext
      dsimp only [idx, tOf]
      have h1 : (r.val + 1) % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
      calc (r.val + 1 + (i.val + 2 * k - (r.val + 1) % (2 * k)) % (2 * k)) % (2 * k)
          = (r.val + 1 + (i.val + 2 * k - (r.val + 1) % (2 * k))) % (2 * k) :=
            Nat.add_mod_mod _ _ _
        _ = ((r.val + 1) % (2 * k) + (i.val + 2 * k - (r.val + 1) % (2 * k))) % (2 * k) :=
            (Nat.mod_add_mod _ _ _).symm
        _ = (i.val + 2 * k) % (2 * k) := by congr 1; omega
        _ = i.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    refine ⟨fun i => col (tOf i), ?_, ?_⟩
    · intro i
      have h := hcol_ne_b (tOf i) (htOf_lt i)
      rwa [hidx_tOf i] at h
    · intro i
      set j : Fin (2 * k) := ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
      have htj : tOf j = (tOf i + 1) % (2 * k) := by
        dsimp only [tOf, j]
        have h1 : (r.val + 1) % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
        have hi := i.isLt
        by_cases hlt : i.val + 1 < 2 * k
        · rw [Nat.mod_eq_of_lt hlt]
          have hstep : i.val + 1 + 2 * k - (r.val + 1) % (2 * k) =
              (i.val + 2 * k - (r.val + 1) % (2 * k)) + 1 := by omega
          rw [hstep, ← Nat.mod_add_mod]
        · have hlast : i.val + 1 = 2 * k := by omega
          rw [hlast, Nat.mod_self]
          have hstep : (i.val + 2 * k - (r.val + 1) % (2 * k)) + 1 =
              (0 + 2 * k - (r.val + 1) % (2 * k)) + 2 * k := by omega
          calc (0 + 2 * k - (r.val + 1) % (2 * k)) % (2 * k)
              = ((0 + 2 * k - (r.val + 1) % (2 * k)) + 2 * k) % (2 * k) := (Nat.add_mod_right _ _).symm
            _ = ((i.val + 2 * k - (r.val + 1) % (2 * k)) + 1) % (2 * k) := by rw [← hstep]
            _ = ((i.val + 2 * k - (r.val + 1) % (2 * k)) % (2 * k) + 1) % (2 * k) :=
                (Nat.mod_add_mod _ _ _).symm
      change col (tOf i) ≠ col (tOf j)
      rw [htj]
      by_cases hlast : tOf i + 1 < 2 * k
      · rw [Nat.mod_eq_of_lt hlast]
        exact (hcol_ne_prev (tOf i)).symm
      · have hti : tOf i = 2 * k - 1 := by have := htOf_lt i; omega
        rw [hti]
        have hmod : (2 * k - 1 + 1) % (2 * k) = 0 := by
          have : 2 * k - 1 + 1 = 2 * k := by omega
          rw [this, Nat.mod_self]
        rw [hmod]
        have h := hcol_ne_b (2 * k - 1) (by omega)
        rw [hidx_last] at h
        exact h

/-- Color a connected component `H` of `G - I` (`Δ(H) ≤ 2`), where each vertex `u` has a forbidden
set `forb u ⊆ {0, 1, 2}` of size `|forb u| ≤ 3 - H.degree u`, using colors in `Fin 5` such that:
`fv u ≠ 4`, `fv u ∉ forb u`, and `fe e ∉ forb u` for incident `u ∈ e`. -/
private lemma color_subcubic_component {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hconn : H.Connected)
    (hdeg2 : ∀ u : W, H.degree u ≤ 2)
    (forb : W → Finset (Fin 3))
    (hforb : ∀ u : W, (forb u).card + H.degree u ≤ 3) :
    ∃ (fv : W → Fin 5) (fe : H.edgeSet → Fin 5),
      H.IsTotalColoring (Sum.elim fv fe) ∧
      (∀ u : W, fv u ≠ 4) ∧
      (∀ u : W, ∀ c ∈ forb u, fv u ≠ Fin.castLE (by omega) c) ∧
      (∀ (u : W) (e : H.edgeSet), u ∈ (e : Sym2 W) → ∀ c ∈ forb u, fe e ≠ Fin.castLE (by omega) c) := by
  classical
  have hcast_ne3 : ∀ (c : Fin 3), (Fin.castLE (by omega : 3 ≤ 5) c : Fin 5) ≠ 3 := by
    intro c h; have := congrArg Fin.val h; simp at this; omega
  have hcast_ne4 : ∀ (c : Fin 3), (Fin.castLE (by omega : 3 ≤ 5) c : Fin 5) ≠ 4 := by
    intro c h; have := congrArg Fin.val h; simp at this; omega
  rcases connected_maxDegree_le_two_structure H hconn hdeg2 with
      h1 | ⟨m, hm, p, hpath⟩ | ⟨m, hm, p, hcyc⟩
  · have hno : ∀ u v, ¬ H.Adj u v := fun u v huv =>
      H.ne_of_adj huv (Fintype.card_le_one_iff.mp h1.le u v)
    refine ⟨fun _ => 3, fun _ => 0, ⟨fun u v h => absurd h (hno u v),
      fun e _ _ _ => by
        induction he : (e : Sym2 W) using Sym2.ind with
        | _ u v => exact absurd (H.mem_edgeSet.mp (he ▸ e.2)) (hno u v),
      fun _ e _ => by
        induction he : (e : Sym2 W) using Sym2.ind with
        | _ u v => exact absurd (H.mem_edgeSet.mp (he ▸ e.2)) (hno u v)⟩,
      fun _ => by change (3 : Fin 5) ≠ 4; decide,
      fun _ c _ => (hcast_ne3 c).symm,
      fun _ e _ _ _ => by
        induction he : (e : Sym2 W) using Sym2.ind with
        | _ u v => exact absurd (H.mem_edgeSet.mp (he ▸ e.2)) (hno u v)⟩
  · -- Path on `m ≥ 2` vertices.
    have hdeg_end0 : H.degree (p ⟨0, by omega⟩) = 1 := by
      rw [← H.card_neighborFinset_eq_degree]
      have heq : H.neighborFinset (p ⟨0, by omega⟩) = {p ⟨1, by omega⟩} := by
        ext w
        rw [H.mem_neighborFinset, Finset.mem_singleton]
        have hw : w = p (p.symm w) := (p.apply_symm_apply w).symm
        rw [hw, hpath]
        constructor
        · rintro (h | h)
          · dsimp only at h; exact congrArg p (Fin.ext (by simp; omega))
          · dsimp only at h; omega
        · intro h
          have hv := congrArg (fun x => (p.symm x).val) h
          simp only [Equiv.symm_apply_apply] at hv
          left; dsimp only; omega
      rw [heq, Finset.card_singleton]
    have hdeg_endm : H.degree (p ⟨m - 1, by omega⟩) = 1 := by
      rw [← H.card_neighborFinset_eq_degree]
      have heq : H.neighborFinset (p ⟨m - 1, by omega⟩) = {p ⟨m - 2, by omega⟩} := by
        ext w
        rw [H.mem_neighborFinset, Finset.mem_singleton]
        have hw : w = p (p.symm w) := (p.apply_symm_apply w).symm
        rw [hw, hpath]
        have hlt := (p.symm w).isLt
        constructor
        · rintro (h | h)
          · dsimp only at h; omega
          · dsimp only at h; exact congrArg p (Fin.ext (by simp; omega))
        · intro h
          have hv := congrArg (fun x => (p.symm x).val) h
          simp only [Equiv.symm_apply_apply] at hv
          right; dsimp only; omega
      rw [heq, Finset.card_singleton]
    have hdeg_mid : ∀ i : Fin m, 0 < i.val → i.val + 1 < m → H.degree (p i) = 2 := by
      intro i hi0 him
      rw [← H.card_neighborFinset_eq_degree]
      have heq : H.neighborFinset (p i) = {p ⟨i.val - 1, by omega⟩, p ⟨i.val + 1, by omega⟩} := by
        ext w
        rw [H.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        have hw : w = p (p.symm w) := (p.apply_symm_apply w).symm
        rw [hw, hpath]
        constructor
        · rintro (h | h)
          · right; exact congrArg p (Fin.ext (by simp; omega))
          · left; exact congrArg p (Fin.ext (by simp; omega))
        · rintro (h | h)
          · have hv := congrArg (fun x => (p.symm x).val) h
            simp only [Equiv.symm_apply_apply] at hv; right; omega
          · have hv := congrArg (fun x => (p.symm x).val) h
            simp only [Equiv.symm_apply_apply] at hv; left; omega
      rw [heq, Finset.card_pair (p.injective.ne (by intro h; have := congrArg Fin.val h; dsimp only at this; omega))]
    let fe_pair (i j : Fin m) : Fin 5 := if min i.val j.val % 2 = 0 then 4 else 3
    have hfe_symm : ∀ i j, fe_pair i j = fe_pair j i := fun i j => by simp [fe_pair, min_comm]
    let fe : H.edgeSet → Fin 5 := fun e =>
      Sym2.lift ⟨fun u v => fe_pair (p.symm u) (p.symm v), fun u v => hfe_symm _ _⟩ e.1
    have hfe_mk : ∀ u v (h : H.Adj u v), fe ⟨s(u, v), H.mem_edgeSet.mpr h⟩ =
        fe_pair (p.symm u) (p.symm v) := fun _ _ _ => rfl
    let forb5 (i : Fin m) : Finset (Fin 5) := (forb (p i)).image (Fin.castLE (by omega))
    have hcard_forb5 : ∀ i : Fin m, (forb5 i).card = (forb (p i)).card := fun i =>
      Finset.card_image_of_injective _ (Fin.castLE_injective (by omega))
    let avail (i : Fin m) : Finset (Fin 5) :=
      if i.val = 0 then ({0, 1, 2, 3} : Finset (Fin 5)) \ forb5 i
      else ({0, 1, 2} : Finset (Fin 5)) \ forb5 i
    have havail_card_last : 1 ≤ (avail ⟨m - 1, by omega⟩).card := by
      dsimp only [avail]
      have hne0 : (⟨m - 1, by omega⟩ : Fin m).val ≠ 0 := by simp; omega
      simp only [hne0, ↓reduceIte]
      have hf := hforb (p ⟨m - 1, by omega⟩)
      rw [hdeg_endm] at hf
      have hc := Finset.le_card_sdiff (forb5 ⟨m - 1, by omega⟩) ({0, 1, 2} : Finset (Fin 5))
      rw [hcard_forb5] at hc
      have h3 : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by decide
      omega
    have havail_card_lt : ∀ i : Fin m, i.val + 1 < m → 2 ≤ (avail i).card := by
      intro i him
      dsimp only [avail]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceIte]
        have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq]
        have hf := hforb (p ⟨0, by omega⟩)
        rw [hdeg_end0] at hf
        have hc := Finset.le_card_sdiff (forb5 ⟨0, by omega⟩) ({0, 1, 2, 3} : Finset (Fin 5))
        rw [hcard_forb5] at hc
        have h4 : ({0, 1, 2, 3} : Finset (Fin 5)).card = 4 := by decide
        omega
      · simp only [hi0, ↓reduceIte]
        have hf := hforb (p i)
        rw [hdeg_mid i (by omega) him] at hf
        have hc := Finset.le_card_sdiff (forb5 i) ({0, 1, 2} : Finset (Fin 5))
        rw [hcard_forb5] at hc
        have h3 : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by decide
        omega
    -- Noncomputable backwards greedy coloring via `Nat.rec`.
    have hstep_ne : ∀ (t : ℕ) (ht : t + 1 < m) (prev : Fin 5),
        ((avail ⟨m - 1 - (t + 1), by omega⟩).erase prev).Nonempty := by
      intro t ht prev
      refine Finset.card_pos.mp ?_
      have h2 := havail_card_lt ⟨m - 1 - (t + 1), by omega⟩ (by simp; omega)
      have hle := Finset.pred_card_le_card_erase (s := avail ⟨m - 1 - (t + 1), by omega⟩) (a := prev)
      omega
    let col : ℕ → Fin 5 :=
      Nat.rec
        ((Finset.card_pos.mp (by omega : 0 < (avail ⟨m - 1, by omega⟩).card)).choose)
        (fun t prev => if ht : t + 1 < m then (hstep_ne t ht prev).choose else 0)
    have hcol_mem : ∀ t (ht : t < m), col t ∈ avail ⟨m - 1 - t, by omega⟩ := by
      intro t ht
      cases t with
      | zero =>
        exact (Finset.card_pos.mp (by omega : 0 < (avail ⟨m - 1, by omega⟩).card)).choose_spec
      | succ t =>
        change (if ht' : t + 1 < m then (hstep_ne t ht' (col t)).choose else 0) ∈ _
        rw [dite_eq_left_of_eq_true (eq_true ht)]
        exact Finset.mem_of_mem_erase (hstep_ne t ht (col t)).choose_spec
    have hcol_ne : ∀ t (ht : t + 1 < m), col (t + 1) ≠ col t := by
      intro t ht
      change (if ht' : t + 1 < m then (hstep_ne t ht' (col t)).choose else 0) ≠ col t
      rw [dite_eq_left_of_eq_true (eq_true ht)]
      exact Finset.ne_of_mem_erase (hstep_ne t ht (col t)).choose_spec
    let fv : W → Fin 5 := fun w => col (m - 1 - (p.symm w).val)
    have hfv_avail : ∀ i : Fin m, fv (p i) ∈ avail i := by
      intro i
      have hi := i.isLt
      have h := hcol_mem (m - 1 - i.val) (by omega)
      have heq : (⟨m - 1 - (m - 1 - i.val), by omega⟩ : Fin m) = i := Fin.ext (by simp; omega)
      simpa [fv, heq] using h
    refine ⟨fv, fe, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro u v huv
      have hp := (hpath (p.symm u) (p.symm v)).mp (by simpa using huv)
      dsimp only [Sum.elim_inl, fv]
      have hu := (p.symm u).isLt; have hv := (p.symm v).isLt
      rcases hp with h | h
      · have heq : m - 1 - (p.symm u).val = (m - 1 - (p.symm v).val) + 1 := by omega
        rw [heq]; exact hcol_ne _ (by omega)
      · have heq : m - 1 - (p.symm v).val = (m - 1 - (p.symm u).val) + 1 := by omega
        rw [heq]; exact (hcol_ne _ (by omega)).symm
    · intro e₁ e₂ hne ⟨v, hv₁, hv₂⟩
      induction h1 : (e₁ : Sym2 W) using Sym2.ind with
      | _ a b =>
        induction h2 : (e₂ : Sym2 W) using Sym2.ind with
        | _ c d =>
          have hab : H.Adj a b := H.mem_edgeSet.mp (h1 ▸ e₁.2)
          have hcd : H.Adj c d := H.mem_edgeSet.mp (h2 ▸ e₂.2)
          have he₁_eq : e₁ = ⟨s(a, b), H.mem_edgeSet.mpr hab⟩ := Subtype.ext h1
          have he₂_eq : e₂ = ⟨s(c, d), H.mem_edgeSet.mpr hcd⟩ := Subtype.ext h2
          dsimp only [Sum.elim_inr]
          rw [he₁_eq, he₂_eq, hfe_mk a b hab, hfe_mk c d hcd]
          have hp1 := (hpath (p.symm a) (p.symm b)).mp (by simpa using hab)
          have hp2 := (hpath (p.symm c) (p.symm d)).mp (by simpa using hcd)
          rw [h1, Sym2.mem_iff] at hv₁
          rw [h2, Sym2.mem_iff] at hv₂
          have hne_s : s(a, b) ≠ s(c, d) := fun h => hne (Subtype.ext (h1.trans (h.trans h2.symm)))
          have hneq_v : ∀ {x y : W}, s(v, x) ≠ s(v, y) → (p.symm x).val ≠ (p.symm y).val := by
            intro x y hxy heq
            exact hxy (by rw [p.symm.injective (Fin.ext heq)])
          have hmins : min (p.symm a).val (p.symm b).val + 1 = min (p.symm c).val (p.symm d).val ∨
              min (p.symm c).val (p.symm d).val + 1 = min (p.symm a).val (p.symm b).val := by
            rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl
            · have := hneq_v hne_s; omega
            · have := hneq_v (by rwa [Sym2.eq_swap (a := c)] at hne_s); omega
            · have := hneq_v (by rwa [Sym2.eq_swap (a := a)] at hne_s); omega
            · have := hneq_v (by rwa [Sym2.eq_swap (a := a), Sym2.eq_swap (a := c)] at hne_s); omega
          dsimp only [fe_pair]
          rcases hmins with h | h <;> split_ifs <;> first | decide | omega
    · intro v e hv
      induction h1 : (e : Sym2 W) using Sym2.ind with
      | _ a b =>
        have hab : H.Adj a b := H.mem_edgeSet.mp (h1 ▸ e.2)
        have he_eq : e = ⟨s(a, b), H.mem_edgeSet.mpr hab⟩ := Subtype.ext h1
        dsimp only [Sum.elim_inl, Sum.elim_inr]
        rw [he_eq, hfe_mk a b hab]
        have hp1 := (hpath (p.symm a) (p.symm b)).mp (by simpa using hab)
        rw [h1, Sym2.mem_iff] at hv
        have hmem := hfv_avail (p.symm v)
        rw [p.apply_symm_apply] at hmem
        dsimp only [avail] at hmem
        dsimp only [fe_pair]
        by_cases hv0 : (p.symm v).val = 0
        · simp only [hv0, ↓reduceIte] at hmem
          have hmin0 : min (p.symm a).val (p.symm b).val = 0 := by
            rcases hv with rfl | rfl <;> omega
          simp only [hmin0, Nat.zero_mod, ↓reduceIte]
          intro heq
          have hmem' := (Finset.mem_sdiff.mp hmem).1
          rw [heq] at hmem'
          exact absurd hmem' (by decide)
        · simp only [hv0, ↓reduceIte] at hmem
          have hmem' := (Finset.mem_sdiff.mp hmem).1
          intro heq
          split_ifs at heq <;> (rw [heq] at hmem'; exact absurd hmem' (by decide))
    · intro u
      have hmem := hfv_avail (p.symm u)
      rw [p.apply_symm_apply] at hmem
      dsimp only [avail] at hmem
      split_ifs at hmem <;>
        (intro heq; have h' := (Finset.mem_sdiff.mp hmem).1; rw [heq] at h'; exact absurd h' (by decide))
    · intro u c hc
      have hmem := hfv_avail (p.symm u)
      rw [p.apply_symm_apply] at hmem
      dsimp only [avail] at hmem
      have hc5 : Fin.castLE (by omega) c ∈ forb5 (p.symm u) := by
        refine Finset.mem_image.mpr ⟨c, ?_, rfl⟩
        simpa using hc
      split_ifs at hmem <;>
        exact fun heq => (Finset.mem_sdiff.mp hmem).2 (heq ▸ hc5)
    · intro u e _ c _
      induction h1 : (e : Sym2 W) using Sym2.ind with
      | _ a b =>
        have hab : H.Adj a b := H.mem_edgeSet.mp (h1 ▸ e.2)
        have he_eq : e = ⟨s(a, b), H.mem_edgeSet.mpr hab⟩ := Subtype.ext h1
        rw [he_eq, hfe_mk a b hab]
        dsimp only [fe_pair]
        split_ifs
        · exact (hcast_ne4 c).symm
        · exact (hcast_ne3 c).symm
  · -- Cycle on `m ≥ 3` vertices.
    have hdeg_all : ∀ i : Fin m, H.degree (p i) = 2 := by
      intro i
      rw [← H.card_neighborFinset_eq_degree]
      let prev : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      let next : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      have hne_pn : p prev ≠ p next := by
        apply p.injective.ne
        intro heq
        have hv := congrArg Fin.val heq
        simp only [prev, next] at hv
        have hi := i.isLt
        by_cases hi0 : i.val = 0
        · rw [hi0] at hv
          have h1 : (0 + m - 1) % m = m - 1 := by simp only [zero_add]; exact Nat.mod_eq_of_lt (by omega)
          have h2 : (0 + 1) % m = 1 := Nat.mod_eq_of_lt (by omega)
          omega
        · by_cases him : i.val + 1 = m
          · have h1 : (i.val + m - 1) % m = i.val - 1 := by
              have : i.val + m - 1 = (i.val - 1) + m := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have h2 : (i.val + 1) % m = 0 := by rw [him, Nat.mod_self]
            omega
          · have h1 : (i.val + m - 1) % m = i.val - 1 := by
              have : i.val + m - 1 = (i.val - 1) + m := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have h2 : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            omega
      have heq : H.neighborFinset (p i) = {p prev, p next} := by
        ext w
        rw [H.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        have hw : w = p (p.symm w) := (p.apply_symm_apply w).symm
        rw [hw, hcyc]
        have hi := i.isLt; have hj := (p.symm w).isLt
        constructor
        · rintro (h | h)
          · right; exact congrArg p (Fin.ext h.symm)
          · left; apply congrArg p; apply Fin.ext
            simp only [prev]
            by_cases hj1 : (p.symm w).val + 1 < m
            · rw [Nat.mod_eq_of_lt hj1] at h
              have : i.val + m - 1 = (p.symm w).val + m := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
            · have hjm : (p.symm w).val + 1 = m := by omega
              rw [hjm, Nat.mod_self] at h
              rw [← h, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · rintro (h | h)
          · right
            have hv := congrArg (fun x => (p.symm x).val) h
            simp only [Equiv.symm_apply_apply, prev, Fin.val_mk] at hv
            rw [hv]
            have : ((i.val + m - 1) % m + 1) % m = (i.val + m) % m := by
              rw [Nat.mod_add_mod]; congr 1; omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
          · left
            have hv := congrArg (fun x => (p.symm x).val) h
            simp only [Equiv.symm_apply_apply, next, Fin.val_mk] at hv
            exact hv.symm
      rw [heq, Finset.card_pair hne_pn]
    have hforb_le1 : ∀ i : Fin m, (forb (p i)).card ≤ 1 := by
      intro i; have := hforb (p i); rw [hdeg_all i] at this; omega
    let b (i : Fin m) : Fin 3 :=
      if h : (forb (p i)).Nonempty then h.choose else 0
    have hb_eq : ∀ (i : Fin m) (c : Fin 3), c ∈ forb (p i) → c = b i := by
      intro i c hc
      have hne : (forb (p i)).Nonempty := ⟨c, hc⟩
      dsimp only [b]
      rw [dite_eq_left_of_eq_true (eq_true hne)]
      exact Finset.card_le_one.mp (hforb_le1 i) c hc hne.choose hne.choose_spec
    have finish_cycle : ∀ (fv_idx fe_dir : Fin m → Fin 5),
        (∀ i j : Fin m, (i.val + 1) % m = j.val → fv_idx i ≠ fv_idx j) →
        (∀ i j : Fin m, (i.val + 1) % m = j.val → fe_dir i ≠ fe_dir j) →
        (∀ i : Fin m, fv_idx i ≠ fe_dir i) →
        (∀ i j : Fin m, (i.val + 1) % m = j.val → fv_idx j ≠ fe_dir i) →
        (∀ i : Fin m, fv_idx i ≠ 4) →
        (∀ i : Fin m, fv_idx i ≠ Fin.castLE (by omega) (b i)) →
        (∀ i j : Fin m, (i.val + 1) % m = j.val →
          fe_dir i ≠ Fin.castLE (by omega) (b i) ∧ fe_dir i ≠ Fin.castLE (by omega) (b j)) →
        ∃ (fv : W → Fin 5) (fe : H.edgeSet → Fin 5),
          H.IsTotalColoring (Sum.elim fv fe) ∧
          (∀ u : W, fv u ≠ 4) ∧
          (∀ u : W, ∀ c ∈ forb u, fv u ≠ Fin.castLE (by omega) c) ∧
          (∀ (u : W) (e : H.edgeSet), u ∈ (e : Sym2 W) → ∀ c ∈ forb u, fe e ≠ Fin.castLE (by omega) c) := by
      intro fv_idx fe_dir hvv hee hvo hvi hv4 hvb heb
      obtain ⟨fe, hcol, hcanon⟩ := cycle_totalColoring_of_dir hm p hcyc fv_idx fe_dir hvv hee hvo hvi
      refine ⟨fun w => fv_idx (p.symm w), fe, hcol, fun u => hv4 (p.symm u), ?_, ?_⟩
      · intro u c hc
        have hcb : c = b (p.symm u) := hb_eq (p.symm u) c (by simpa using hc)
        rw [hcb]; exact hvb (p.symm u)
      · intro u e hu c hc
        obtain ⟨i, j, hstep, hiv, hfe⟩ := hcanon u e hu
        rw [hfe]
        have hcb : c = b (p.symm u) := hb_eq (p.symm u) c (by simpa using hc)
        rw [hcb]
        rcases hiv with hi | hj
        · rw [← hi]; exact (heb i j hstep).1
        · rw [← hj]; exact (heb i j hstep).2
    by_cases heven : m % 2 = 0
    · let k := m / 2
      have hmk : 2 * k = m := by omega
      have hk2 : 2 ≤ k := by omega
      obtain ⟨fv3, hfv3_b, hfv3_adj⟩ :=
        even_cycle_list_color_fin3 hk2 (fun i : Fin (2 * k) => b (i.cast hmk))
      let fv_idx (i : Fin m) : Fin 5 := Fin.castLE (by omega) (fv3 (i.cast hmk.symm))
      let fe_dir (i : Fin m) : Fin 5 := if i.val % 2 = 0 then 3 else 4
      apply finish_cycle fv_idx fe_dir
      · intro i j hstep heq
        have h3 : fv3 (i.cast hmk.symm) = fv3 (j.cast hmk.symm) := Fin.castLE_injective (by omega) heq
        have hj_eq : j.cast hmk.symm = ⟨((i.cast hmk.symm).val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by simp [hmk, hstep])
        rw [hj_eq] at h3
        exact hfv3_adj (i.cast hmk.symm) h3
      · intro i j hstep
        dsimp only [fe_dir]
        have hi := i.isLt
        by_cases hlt : i.val + 1 < m
        · rw [Nat.mod_eq_of_lt hlt] at hstep
          split_ifs <;> first | decide | omega
        · have him : i.val + 1 = m := by omega
          rw [him, Nat.mod_self] at hstep
          split_ifs <;> first | decide | omega
      · intro i; dsimp only [fv_idx, fe_dir]; split_ifs
        · exact hcast_ne3 _
        · exact hcast_ne4 _
      · intro i j _; dsimp only [fv_idx, fe_dir]; split_ifs
        · exact hcast_ne3 _
        · exact hcast_ne4 _
      · intro i; exact hcast_ne4 _
      · intro i heq
        have h3 := Fin.castLE_injective (by omega) heq
        have h := hfv3_b (i.cast hmk.symm)
        have hi_eq : (i.cast hmk.symm).cast hmk = i := Fin.ext rfl
        rw [hi_eq] at h
        exact h h3
      · intro i j _
        dsimp only [fe_dir]
        split_ifs
        · exact ⟨(hcast_ne3 _).symm, (hcast_ne3 _).symm⟩
        · exact ⟨(hcast_ne4 _).symm, (hcast_ne4 _).symm⟩
    · have hm_odd : m % 2 = 1 := by omega
      let c₁ : Fin 3 := pickAvoid2 (b ⟨0, by omega⟩) (b ⟨1, by omega⟩)
      have hc₁_0 : c₁ ≠ b ⟨0, by omega⟩ := (pickAvoid2_ne _ _).1
      have hc₁_1 : c₁ ≠ b ⟨1, by omega⟩ := (pickAvoid2_ne _ _).2
      let a₀ : Fin 3 := pickAvoid2 (b ⟨0, by omega⟩) c₁
      have ha₀_b : a₀ ≠ b ⟨0, by omega⟩ := (pickAvoid2_ne _ _).1
      have ha₀_c₁ : a₀ ≠ c₁ := (pickAvoid2_ne _ _).2
      let colOdd : ℕ → Fin 3 :=
        Nat.rec a₀ (fun t prev => if ht : t + 1 < m then pickAvoid2 (b ⟨m - 1 - t, by omega⟩) prev else 0)
      have hcolOdd_b : ∀ t (ht : t + 1 < m), colOdd (t + 1) ≠ b ⟨m - 1 - t, by omega⟩ := by
        intro t ht
        change (if ht' : t + 1 < m then pickAvoid2 (b ⟨m - 1 - t, by omega⟩) (colOdd t) else 0) ≠ _
        rw [dite_eq_left_of_eq_true (eq_true ht)]
        exact (pickAvoid2_ne _ _).1
      have hcolOdd_prev : ∀ t (ht : t + 1 < m), colOdd (t + 1) ≠ colOdd t := by
        intro t ht
        change (if ht' : t + 1 < m then pickAvoid2 (b ⟨m - 1 - t, by omega⟩) (colOdd t) else 0) ≠ _
        rw [dite_eq_left_of_eq_true (eq_true ht)]
        exact (pickAvoid2_ne _ _).2
      let fv_idx (i : Fin m) : Fin 5 :=
        if i.val = 0 then Fin.castLE (by omega) a₀
        else if i.val = 1 then 3
        else Fin.castLE (by omega) (colOdd (m - i.val))
      let fe_dir (i : Fin m) : Fin 5 :=
        if i.val = 0 then Fin.castLE (by omega) c₁
        else if i.val % 2 = 1 then 4
        else 3
      apply finish_cycle fv_idx fe_dir
      · intro i j hstep
        have hi := i.isLt; have hj := j.isLt
        dsimp only [fv_idx]
        by_cases hi0 : i.val = 0
        · have hj1 : j.val = 1 := by rw [hi0, Nat.mod_eq_of_lt (by omega)] at hstep; omega
          simp only [hi0, hj1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
          exact hcast_ne3 a₀
        · by_cases hi1 : i.val = 1
          · have hj2 : j.val = 2 := by rw [hi1, Nat.mod_eq_of_lt (by omega)] at hstep; omega
            simp only [hi1, hj2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
            exact (hcast_ne3 _).symm
          · by_cases him : i.val + 1 = m
            · have hj0 : j.val = 0 := by rw [him, Nat.mod_self] at hstep; omega
              simp only [hi0, hi1, hj0, ↓reduceIte]
              have hmi : m - i.val = 1 := by omega
              rw [hmi]
              exact fun heq => hcolOdd_prev 0 (by omega) (Fin.castLE_injective (by omega) heq)
            · have hj_eq : j.val = i.val + 1 := by
                rw [Nat.mod_eq_of_lt (by omega)] at hstep; omega
              have hj0 : j.val ≠ 0 := by omega
              have hj1 : j.val ≠ 1 := by omega
              simp only [hi0, hi1, hj0, hj1, ↓reduceIte]
              have hmi : m - i.val = (m - j.val) + 1 := by omega
              rw [hmi]
              exact fun heq => hcolOdd_prev (m - j.val) (by omega) (Fin.castLE_injective (by omega) heq)
      · intro i j hstep
        have hi := i.isLt
        dsimp only [fe_dir]
        by_cases hi0 : i.val = 0
        · have hj1 : j.val = 1 := by rw [hi0, Nat.mod_eq_of_lt (by omega)] at hstep; omega
          simp only [hi0, hj1, show (1 : ℕ) ≠ 0 by decide, Nat.one_mod, ↓reduceIte]
          exact hcast_ne4 c₁
        · by_cases him : i.val + 1 = m
          · have hj0 : j.val = 0 := by rw [him, Nat.mod_self] at hstep; omega
            have hnotodd : ¬ i.val % 2 = 1 := by omega
            simp only [hi0, hnotodd, hj0, ↓reduceIte]
            exact (hcast_ne3 c₁).symm
          · have hj_eq : j.val = i.val + 1 := by
              rw [Nat.mod_eq_of_lt (by omega)] at hstep; omega
            have hj0 : j.val ≠ 0 := by omega
            simp only [hi0, hj0, ↓reduceIte]
            split_ifs <;> first | decide | omega
      · intro i
        dsimp only [fv_idx, fe_dir]
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceIte]
          exact fun heq => ha₀_c₁ (Fin.castLE_injective (by omega) heq)
        · by_cases hi1 : i.val = 1
          · simp only [hi1, show (1 : ℕ) ≠ 0 by decide, Nat.one_mod, ↓reduceIte]; decide
          · simp only [hi0, hi1, ↓reduceIte]
            split_ifs
            · exact hcast_ne4 _
            · exact hcast_ne3 _
      · intro i j hstep
        have hi := i.isLt
        dsimp only [fv_idx, fe_dir]
        by_cases hi0 : i.val = 0
        · have hj1 : j.val = 1 := by rw [hi0, Nat.mod_eq_of_lt (by omega)] at hstep; omega
          simp only [hi0, hj1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
          exact (hcast_ne3 c₁).symm
        · by_cases him : i.val + 1 = m
          · have hj0 : j.val = 0 := by rw [him, Nat.mod_self] at hstep; omega
            have hnotodd : ¬ i.val % 2 = 1 := by omega
            simp only [hi0, hnotodd, hj0, ↓reduceIte]
            exact hcast_ne3 a₀
          · have hj_eq : j.val = i.val + 1 := by
              rw [Nat.mod_eq_of_lt (by omega)] at hstep; omega
            have hj0 : j.val ≠ 0 := by omega
            have hj1 : j.val ≠ 1 := by omega
            simp only [hi0, hj0, hj1, ↓reduceIte]
            split_ifs
            · exact hcast_ne4 _
            · exact hcast_ne3 _
      · intro i
        dsimp only [fv_idx]
        split_ifs
        · exact hcast_ne4 _
        · decide
        · exact hcast_ne4 _
      · intro i
        have hi := i.isLt
        dsimp only [fv_idx]
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceIte]
          have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hi_eq]; exact fun heq => ha₀_b (Fin.castLE_injective (by omega) heq)
        · by_cases hi1 : i.val = 1
          · simp only [hi1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; exact (hcast_ne3 _).symm
          · simp only [hi0, hi1, ↓reduceIte]
            have hmi : m - i.val = (m - 1 - i.val) + 1 := by omega
            rw [hmi]
            have h := hcolOdd_b (m - 1 - i.val) (by omega)
            have hi_eq : (⟨m - 1 - (m - 1 - i.val), by omega⟩ : Fin m) = i :=
              Fin.ext (by simp; omega)
            rw [hi_eq] at h
            exact fun heq => h (Fin.castLE_injective (by omega) heq)
      · intro i j hstep
        dsimp only [fe_dir]
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceIte]
          have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
          have hj_eq : j = ⟨1, by omega⟩ := Fin.ext (by
            rw [hi0, Nat.mod_eq_of_lt (by omega)] at hstep; simp; omega)
          rw [hi_eq, hj_eq]
          exact ⟨fun heq => hc₁_0 (Fin.castLE_injective (by omega) heq),
                 fun heq => hc₁_1 (Fin.castLE_injective (by omega) heq)⟩
        · simp only [hi0, ↓reduceIte]
          split_ifs
          · exact ⟨(hcast_ne4 _).symm, (hcast_ne4 _).symm⟩
          · exact ⟨(hcast_ne3 _).symm, (hcast_ne3 _).symm⟩

/-- **Rosenfeld (1971) / Vijayaditya (1971):**
Every finite simple graph with maximum degree at most `3` is totally `5`-colorable. -/
theorem rosenfeld_vijayaditya_maxDegree_le_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 3) :
    G.TotalColorable 5 := by
  classical
  let indepSets := (Finset.univ : Finset (Finset V)).filter fun I =>
    ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v
  have hne : indepSets.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image indepSets Finset.card hne
  have hI_ind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v := (Finset.mem_filter.mp hI_mem).2
  have hI_dom : ∀ u, u ∉ I → ∃ w ∈ I, G.Adj u w := by
    intro u hu
    by_contra h
    push Not at h
    have hI' : insert u I ∈ indepSets := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro x hx y hy
      simp only [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact G.loopless.irrefl _
      · exact h y hy
      · exact fun hadj => h x hx hadj.symm
      · exact hI_ind x hx y hy
    have hle := hI_max (insert u I) hI'
    rw [Finset.card_insert_of_notMem hu] at hle
    omega
  let B : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ ((u ∈ I ∧ v ∉ I) ∨ (u ∉ I ∧ v ∈ I))
      symm := ⟨by
        rintro u v ⟨h, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
        · exact ⟨h.symm, Or.inr ⟨hv, hu⟩⟩
        · exact ⟨h.symm, Or.inl ⟨hv, hu⟩⟩⟩
      loopless := ⟨by rintro v ⟨h, _⟩; exact G.loopless.irrefl v h⟩ }
  have hB_le : B ≤ G := fun _ _ h => h.1
  have hB_bip : ∀ u v, B.Adj u v → decide (u ∈ I) ≠ decide (v ∈ I) := by
    rintro u v ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ <;> simp [hu, hv]
  have hB_deg : ∀ v, B.degree v ≤ 3 := fun v =>
    (SimpleGraph.degree_le_of_le hB_le).trans ((G.degree_le_maxDegree v).trans hΔ)
  obtain ⟨cB, hcB⟩ := konig_bipartite_edge_coloring B (fun v => decide (v ∈ I)) hB_bip hB_deg
  let U : Set V := {v | v ∉ I}
  let H : SimpleGraph U := G.induce U
  let forb (u : U) : Finset (Fin 3) :=
    (Finset.univ.filter fun e : B.edgeSet => u.1 ∈ (e : Sym2 V)).image cB
  have hsum_deg : ∀ u : U, B.degree u.1 + H.degree u ≤ G.degree u.1 := by
    intro u
    rw [← B.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    let S₁ : Finset V := B.neighborFinset u.1
    let S₂ : Finset V := (H.neighborFinset u).image Subtype.val
    have hcard₂ : S₂.card = (H.neighborFinset u).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      have hbw : B.Adj u.1 w := (B.mem_neighborFinset u.1 w).mp hw₁
      obtain ⟨w', _, rfl⟩ := Finset.mem_image.mp hw₂
      rcases hbw.2 with ⟨huI, _⟩ | ⟨_, hwI⟩
      · exact u.2 huI
      · exact w'.2 hwI
    have hsub : S₁ ∪ S₂ ⊆ G.neighborFinset u.1 := by
      intro w hw
      rw [G.mem_neighborFinset]
      rcases Finset.mem_union.mp hw with hw₁ | hw₂
      · exact hB_le ((B.mem_neighborFinset u.1 w).mp hw₁)
      · obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw₂
        exact (H.mem_neighborFinset u w').mp hw'
    rw [← hcard₂, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  have hforb_deg : ∀ u : U, (forb u).card + H.degree u ≤ 3 := by
    intro u
    have h1 : (forb u).card ≤ B.degree u.1 := by
      calc (forb u).card
          ≤ (Finset.univ.filter fun e : B.edgeSet => u.1 ∈ (e : Sym2 V)).card := Finset.card_image_le
        _ = B.degree u.1 := by
          rw [← B.toMultigraph_degree_eq u.1, B.toMultigraph.degree_eq_card_filter u.1]; rfl
    have hsum := hsum_deg u
    have hG := (G.degree_le_maxDegree u.1).trans hΔ
    omega
  have hH_deg2 : ∀ u : U, H.degree u ≤ 2 := by
    intro u
    obtain ⟨w, hwI, huw⟩ := hI_dom u.1 u.2
    have hBpos : 1 ≤ B.degree u.1 := by
      rw [← B.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (B.mem_neighborFinset u.1 w).mpr ⟨huw, Or.inr ⟨u.2, hwI⟩⟩⟩
    have hsum := hsum_deg u
    have hG := (G.degree_le_maxDegree u.1).trans hΔ
    omega
  have hcomp_col : ∀ c : H.ConnectedComponent,
      ∃ (fv : c.supp → Fin 5) (fe : (H.induce c.supp).edgeSet → Fin 5),
        (H.induce c.supp).IsTotalColoring (Sum.elim fv fe) ∧
        (∀ u : c.supp, fv u ≠ 4) ∧
        (∀ u : c.supp, ∀ col ∈ forb u.1, fv u ≠ Fin.castLE (by omega) col) ∧
        (∀ (u : c.supp) (e : (H.induce c.supp).edgeSet), u ∈ (e : Sym2 c.supp) →
          ∀ col ∈ forb u.1, fe e ≠ Fin.castLE (by omega) col) := by
    intro c
    exact color_subcubic_component (H.induce c.supp) (connected_induce_supp H c)
      (fun u => (induce_degree_le_simple H c.supp u).trans (hH_deg2 u.1))
      (fun u => forb u.1)
      (fun u => (Nat.add_le_add_left (induce_degree_le_simple H c.supp u) _).trans (hforb_deg u.1))
  choose fvC feC hcolC hv4C hvforbC heforbC using hcomp_col
  have hfvC_congr : ∀ {c₁ c₂ : H.ConnectedComponent} (_ : c₁ = c₂) (u : U)
      (hu₁ : u ∈ c₁.supp) (hu₂ : u ∈ c₂.supp), fvC c₁ ⟨u, hu₁⟩ = fvC c₂ ⟨u, hu₂⟩ := by
    rintro c _ rfl u _ _; rfl
  have hfeC_congr : ∀ {c₁ c₂ : H.ConnectedComponent} (_ : c₁ = c₂)
      (e₁ : (H.induce c₁.supp).edgeSet) (e₂ : (H.induce c₂.supp).edgeSet)
      (_ : (e₁ : Sym2 c₁.supp).map Subtype.val = (e₂ : Sym2 c₂.supp).map Subtype.val),
      feC c₁ e₁ = feC c₂ e₂ := by
    rintro c _ rfl e₁ e₂ hmap
    have heq : e₁ = e₂ := Subtype.ext (Sym2.map.injective Subtype.val_injective hmap)
    rw [heq]
  let fvH (u : U) : Fin 5 := fvC (H.connectedComponentMk u) ⟨u, rfl⟩
  let fv (v : V) : Fin 5 := if hv : v ∈ I then 4 else fvH ⟨v, hv⟩
  have hedge_dich : ∀ e : G.edgeSet, e.1 ∈ B.edgeSet ∨ ∀ v ∈ (e : Sym2 V), v ∈ U := by
    intro e
    induction he : (e : Sym2 V) using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp (he ▸ e.2)
      by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
      · exact absurd huv (hI_ind u hu v hv)
      · left; exact B.mem_edgeSet.mpr ⟨huv, Or.inl ⟨hu, hv⟩⟩
      · left; exact B.mem_edgeSet.mpr ⟨huv, Or.inr ⟨hu, hv⟩⟩
      · right; intro x hx; rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption
  let edgeCompH (e : H.edgeSet) : H.ConnectedComponent := H.connectedComponentMk e.1.out.1
  have hedgeH_in : ∀ (e : H.edgeSet) (u : U), u ∈ (e : Sym2 U) → u ∈ (edgeCompH e).supp := by
    intro e u hu
    set a := e.1.out.1
    set b := e.1.out.2
    have hq : s(a, b) = e.1 := Quot.out_eq e.1
    have hab : H.Adj a b := H.mem_edgeSet.mp (hq ▸ e.2)
    rw [← hq, Sym2.mem_iff] at hu
    change H.connectedComponentMk u = H.connectedComponentMk a
    rcases hu with rfl | rfl
    · rfl
    · exact SimpleGraph.ConnectedComponent.eq.mpr hab.symm.reachable
  let feH (e : H.edgeSet) : Fin 5 := feC (edgeCompH e) (liftInduceEdge e (hedgeH_in e))
  let fe (e : G.edgeSet) : Fin 5 :=
    if hB : e.1 ∈ B.edgeSet then Fin.castLE (by omega) (cB ⟨e.1, hB⟩)
    else feH (liftInduceEdge e ((hedge_dich e).resolve_left hB))
  have hfe_B : ∀ (e : G.edgeSet) (hB : e.1 ∈ B.edgeSet),
      fe e = Fin.castLE (by omega) (cB ⟨e.1, hB⟩) := fun e hB =>
    dite_eq_left_of_eq_true (eq_true hB)
  have hfe_H : ∀ (e : G.edgeSet) (hU : ∀ v ∈ (e : Sym2 V), v ∈ U),
      fe e = feH (liftInduceEdge e hU) := by
    intro e hU
    have hnB : e.1 ∉ B.edgeSet := by
      intro hB
      induction he : (e : Sym2 V) using Sym2.ind with
      | _ x y =>
        rw [he] at hB
        rcases (B.mem_edgeSet.mp hB).2 with ⟨hx, _⟩ | ⟨_, hy⟩
        · exact hU x (he ▸ Sym2.mem_mk_left x y) hx
        · exact hU y (he ▸ Sym2.mem_mk_right x y) hy
    dsimp only [fe]
    rw [dite_eq_right_of_eq_false (eq_false hnB)]
  refine ⟨Sum.elim fv fe, ?_, ?_, ?_⟩
  · intro u v huv
    dsimp only [Sum.elim_inl, fv]
    by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
    · exact absurd huv (hI_ind u hu v hv)
    · rw [dite_eq_left_of_eq_true (eq_true hu), dite_eq_right_of_eq_false (eq_false hv)]
      exact (hv4C _ _).symm
    · rw [dite_eq_right_of_eq_false (eq_false hu), dite_eq_left_of_eq_true (eq_true hv)]
      exact hv4C _ _
    · rw [dite_eq_right_of_eq_false (eq_false hu), dite_eq_right_of_eq_false (eq_false hv)]
      let u' : U := ⟨u, hu⟩
      let v' : U := ⟨v, hv⟩
      have huvH : H.Adj u' v' := huv
      have hc : H.connectedComponentMk u' = H.connectedComponentMk v' :=
        SimpleGraph.ConnectedComponent.eq.mpr huvH.reachable
      have hv_supp : v' ∈ (H.connectedComponentMk u').supp := hc.symm
      have hne := (hcolC (H.connectedComponentMk u')).1 ⟨u', rfl⟩ ⟨v', hv_supp⟩ huvH
      dsimp only [Sum.elim_inl] at hne
      dsimp only [fvH]
      rw [hfvC_congr hc v' hv_supp rfl] at hne
      exact hne
  · intro e₁ e₂ hne ⟨v, hv₁, hv₂⟩
    dsimp only [Sum.elim_inr]
    by_cases hB₁ : e₁.1 ∈ B.edgeSet <;> by_cases hB₂ : e₂.1 ∈ B.edgeSet
    · rw [hfe_B e₁ hB₁, hfe_B e₂ hB₂]
      exact fun heq => hcB ⟨e₁.1, hB₁⟩ ⟨e₂.1, hB₂⟩
        (fun h => hne (Subtype.ext (congrArg (Subtype.val : B.edgeSet → Sym2 V) h))) ⟨v, hv₁, hv₂⟩
        (Fin.castLE_injective (by omega) heq)
    · have hU₂ := (hedge_dich e₂).resolve_left hB₂
      let v' : U := ⟨v, hU₂ v hv₂⟩
      have hcol_forb : cB ⟨e₁.1, hB₁⟩ ∈ forb v' :=
        Finset.mem_image.mpr ⟨⟨e₁.1, hB₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁⟩, rfl⟩
      rw [hfe_B e₁ hB₁, hfe_H e₂ hU₂]
      let e₂H := liftInduceEdge e₂ hU₂
      have hv'_in := mem_liftInduceEdge e₂ hU₂ hv₂ (hU₂ v hv₂)
      have hc_in := hedgeH_in e₂H v' hv'_in
      have hv''_in := mem_liftInduceEdge e₂H (hedgeH_in e₂H) hv'_in hc_in
      exact (heforbC (edgeCompH e₂H) ⟨v', hc_in⟩ (liftInduceEdge e₂H (hedgeH_in e₂H)) hv''_in _ hcol_forb).symm
    · have hU₁ := (hedge_dich e₁).resolve_left hB₁
      let v' : U := ⟨v, hU₁ v hv₁⟩
      have hcol_forb : cB ⟨e₂.1, hB₂⟩ ∈ forb v' :=
        Finset.mem_image.mpr ⟨⟨e₂.1, hB₂⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₂⟩, rfl⟩
      rw [hfe_H e₁ hU₁, hfe_B e₂ hB₂]
      let e₁H := liftInduceEdge e₁ hU₁
      have hv'_in := mem_liftInduceEdge e₁ hU₁ hv₁ (hU₁ v hv₁)
      have hc_in := hedgeH_in e₁H v' hv'_in
      have hv''_in := mem_liftInduceEdge e₁H (hedgeH_in e₁H) hv'_in hc_in
      exact heforbC (edgeCompH e₁H) ⟨v', hc_in⟩ (liftInduceEdge e₁H (hedgeH_in e₁H)) hv''_in _ hcol_forb
    · have hU₁ := (hedge_dich e₁).resolve_left hB₁
      have hU₂ := (hedge_dich e₂).resolve_left hB₂
      rw [hfe_H e₁ hU₁, hfe_H e₂ hU₂]
      let e₁H := liftInduceEdge e₁ hU₁
      let e₂H := liftInduceEdge e₂ hU₂
      let v' : U := ⟨v, hU₁ v hv₁⟩
      have hv₁' := mem_liftInduceEdge e₁ hU₁ hv₁ (hU₁ v hv₁)
      have hv₂' := mem_liftInduceEdge e₂ hU₂ hv₂ (hU₁ v hv₁)
      have hc₁ : H.connectedComponentMk v' = edgeCompH e₁H := hedgeH_in e₁H v' hv₁'
      have hc₂ : H.connectedComponentMk v' = edgeCompH e₂H := hedgeH_in e₂H v' hv₂'
      have hc : edgeCompH e₁H = edgeCompH e₂H := hc₁.symm.trans hc₂
      let hS₂ : ∀ x ∈ (e₂H : Sym2 U), x ∈ (edgeCompH e₁H).supp := fun x hx => hc ▸ hedgeH_in e₂H x hx
      let e₁C := liftInduceEdge e₁H (hedgeH_in e₁H)
      let e₂C := liftInduceEdge e₂H hS₂
      have hne' : e₁C ≠ e₂C := fun heq =>
        hne (liftInduceEdge_injective hU₁ hU₂ (liftInduceEdge_injective _ _ heq))
      have hdiff := (hcolC (edgeCompH e₁H)).2.1 e₁C e₂C hne'
        ⟨⟨v', hc₁⟩, mem_liftInduceEdge e₁H _ hv₁' hc₁, mem_liftInduceEdge e₂H hS₂ hv₂' hc₁⟩
      dsimp only [Sum.elim_inr] at hdiff
      dsimp only [feH]
      rw [hfeC_congr hc e₂C (liftInduceEdge e₂H (hedgeH_in e₂H))
        ((liftInduceEdge_map _ _).trans (liftInduceEdge_map _ _).symm)] at hdiff
      exact hdiff
  · intro v e hv
    dsimp only [Sum.elim_inl, Sum.elim_inr]
    by_cases hB : e.1 ∈ B.edgeSet
    · rw [hfe_B e hB]
      dsimp only [fv]
      by_cases hvI : v ∈ I
      · rw [dite_eq_left_of_eq_true (eq_true hvI)]
        intro heq
        have hlt := (cB ⟨e.1, hB⟩).isLt
        have hv_eq := congrArg Fin.val heq
        simp at hv_eq
        omega
      · rw [dite_eq_right_of_eq_false (eq_false hvI)]
        let v' : U := ⟨v, hvI⟩
        have hcol_forb : cB ⟨e.1, hB⟩ ∈ forb v' :=
          Finset.mem_image.mpr ⟨⟨e.1, hB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
        exact hvforbC (H.connectedComponentMk v') ⟨v', rfl⟩ _ hcol_forb
    · have hU := (hedge_dich e).resolve_left hB
      have hv_notI : v ∉ I := hU v hv
      rw [hfe_H e hU]
      dsimp only [fv]
      rw [dite_eq_right_of_eq_false (eq_false hv_notI)]
      let v' : U := ⟨v, hv_notI⟩
      let eH := liftInduceEdge e hU
      have hv' := mem_liftInduceEdge e hU hv hv_notI
      have hc : H.connectedComponentMk v' = edgeCompH eH := hedgeH_in eH v' hv'
      have hdiff := (hcolC (edgeCompH eH)).2.2 ⟨v', hc⟩ (liftInduceEdge eH (hedgeH_in eH))
        (mem_liftInduceEdge eH (hedgeH_in eH) hv' hc)
      dsimp only [Sum.elim_inl, Sum.elim_inr] at hdiff
      dsimp only [fvH, feH]
      rw [hfvC_congr hc.symm v' hc rfl] at hdiff
      exact hdiff

/-- Combined small-degree theorem: every finite simple graph with `maxDegree ≤ 3` satisfies
`G.totalChromaticNumber ≤ G.maxDegree + 2`. -/
theorem totalChromaticNumber_le_add_two_of_maxDegree_le_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 3) :
    G.totalChromaticNumber ≤ G.maxDegree + 2 := by
  have hcases : G.maxDegree = 0 ∨ G.maxDegree = 1 ∨ G.maxDegree = 2 ∨ G.maxDegree = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · rw [h0]; exact G.totalChromaticNumber_le_of_totalColorable (totalColorable_maxDegree_eq_zero G h0)
  · rw [h1]; exact G.totalChromaticNumber_le_of_totalColorable (totalColorable_maxDegree_le_one G h1.le)
  · rw [h2]; exact G.totalChromaticNumber_le_of_totalColorable (totalColorable_maxDegree_le_two G h2.le)
  · rw [h3]; exact G.totalChromaticNumber_le_of_totalColorable (rosenfeld_vijayaditya_maxDegree_le_three G h3.le)

end TotalColoring
