module

public import TotalColoring.Defs
public import TotalColoring.BrooksArboricity
public import TotalColoring.GoodColoring
public import TotalColoring.DegreeFour
public import TotalColoring.FiveRegularDecomp

/-!
# Kostochka's Theorem 2: Total 7-Coloring of 5-Regular Multigraphs with a Perfect Matching

We formalize Section 5 of Kostochka (1996, *Discrete Math.* 162, pp. 207–210):

- `Multigraph.kostochka_five_regular_perfect_matching`:
  Every finite loopless `5`-regular multigraph `G` with a perfect matching is totally `7`-colorable.

The proof proceeds in Kostochka's 6 stages using `Multigraph.lemma5_five_regular_decomp`:
1. Color `π` with color `6` (0-indexed in `Fin 7`).
2. Using `Lemma5Decomp.swap` for complete symmetry between `(V₁, F₁)` and `(V₁ᶜ, F₂)`, construct
   the shrunk multigraph `R₁` (`Δ(R₁) ≤ 2`, `Δ(R₁(W₁)) ≤ 1`) and auxiliary simple graph `S₁`
   (`Δ(S₁) ≤ 3`), 3-color `S₁ \ W₁'` by Brooks' Theorem (`brooks_maxDegree_le_three`), extend
   to `K₄` components using Lemma 5 (6), (7), and (3-reverse), and apply Lemma 3
   (`lemma3_good_coloring`) to color `F₁`.
3–4. Color the vertices and alternating edges of bad odd cycles and bad paths in `G(F₃) ∩ G₁`
   with colors `{0, 1, 2}` while recoloring incident `F₁` edges to preserve properness in `R₁`.
   Apply the symmetric theorem to `D.swap` to get colors `{3, 4, 5}` on side 2.
5. Color the remaining `F₃` edges of bad odd cycles and bad paths using the shrinking inequalities.
6. Color the special `0`-bad `4`-cycles and recolor their four external `F_i` edges.
-/

@[expose] public section

open SimpleGraph

namespace Multigraph

section FiveRegularColoring

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ### 1. Symmetry of `Lemma5Decomp` and basic structural helpers -/

omit [DecidableEq E] in
private lemma cutEdges_compl (G : Multigraph V E) (V₁ : Finset V) :
    G.cutEdges (Finset.univ \ V₁) = G.cutEdges V₁ := by
  ext e
  simp only [G.mem_cutEdges, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    exact ⟨b, a, hab.trans Sym2.eq_swap, Classical.not_not.mp hb, ha⟩
  · rintro ⟨a, b, hab, ha, hb⟩
    exact ⟨b, a, hab.trans Sym2.eq_swap, hb, fun h => h ha⟩

/-- Swapping `(V₁, F₁)` with `(V₁ᶜ, F₂)` preserves every invariant of `Lemma5Decomp`. -/
private def Lemma5Decomp.swap {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃) :
    Lemma5Decomp G hloop π (Finset.univ \ V₁) F₂ F₁ F₃ where
  opt := by
    refine ⟨D.opt.pm, ?_, ?_, ?_, ?_⟩
    · intro v hv
      have hv' : v ∉ V₁ := (Finset.mem_sdiff.mp hv).2
      convert D.opt.deg2 v hv' using 2; ext e; simp
    · intro v hv
      have hv' : v ∈ V₁ := by by_contra h; exact hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
      convert D.opt.deg1 v hv' using 2; ext e; simp
    · intro u v; rw [cutEdges_compl]; exact D.opt.same_comp u v
    · intro e hnpi v₁ v₂ he hv1 hv2
      have h1 : v₁ ∉ V₁ := (Finset.mem_sdiff.mp hv1).2
      have h2 : v₂ ∈ V₁ := by by_contra h; exact hv2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
      rintro ⟨hd1, hd2⟩
      refine D.opt.no_deg2_cross e hnpi v₂ v₁ (he.trans Sym2.eq_swap) h2 h1 ⟨?_, ?_⟩
      · convert hd2 using 2; ext f; simp
      · convert hd1 using 2; ext f; simp
  disj12 := D.disj12.symm
  disj13 := D.disj23
  disj23 := D.disj13
  disj_pi := by
    have h := D.disj_pi
    rw [Finset.disjoint_left] at h ⊢
    intro e he hF; apply h he
    simp only [Finset.mem_union] at hF ⊢; tauto
  cover := by
    rw [← D.cover]; ext e; simp only [Finset.mem_union]; tauto
  deg_le2 := fun v => let h := D.deg_le2 v; ⟨h.2.1, h.1, h.2.2⟩
  int_deg1_F1 := fun v hv e₁ he₁ e₂ he₂ h1 ha1 h2 ha2 =>
    D.int_deg1_F2 v (Finset.mem_sdiff.mp hv).2 e₁ he₁ e₂ he₂ h1
      (fun w hw => (Finset.mem_sdiff.mp (ha1 w hw)).2) h2
      (fun w hw => (Finset.mem_sdiff.mp (ha2 w hw)).2)
  int_deg1_F2 := fun v hv e₁ he₁ e₂ he₂ h1 ha1 h2 ha2 =>
    D.int_deg1_F1 v (by by_contra h; exact hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩))
      e₁ he₁ e₂ he₂ h1
      (fun w hw => by by_contra h; exact ha1 w hw (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)) h2
      (fun w hw => by by_contra h; exact ha2 w hw (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩))
  oddCycles := D.oddCycles.map fun C =>
    { side := !C.side, vs := C.vs, es := C.es,
      vs_nodup := C.vs_nodup, es_nodup := C.es_nodup,
      len_ge := C.len_ge, len_odd := C.len_odd, len_eq := C.len_eq,
      vs_side := fun v hv => by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Bool.not_eq_true']
        rw [C.vs_side v hv]; cases C.side <;> simp,
      es_in_F3 := C.es_in_F3, es_not_pi := C.es_not_pi, ends_ok := C.ends_ok }
  badPaths := D.badPaths.map fun P =>
    { side := !P.side, v₁ := P.v₁, v₂ := P.v₂, v₃ := P.v₃, v₄ := P.v₄,
      e₁₂ := P.e₁₂, e₂₃ := P.e₂₃, e₃₄ := P.e₃₄, e₄₁ := P.e₄₁,
      nodup := P.nodup, edges_nodup := P.edges_nodup,
      v_side := fun v hv => by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Bool.not_eq_true']
        rw [P.v_side v hv]; cases P.side <;> simp,
      e₁₂_ends := P.e₁₂_ends, e₂₃_ends := P.e₂₃_ends, e₃₄_ends := P.e₃₄_ends, e₄₁_ends := P.e₄₁_ends,
      e₁₂_F3 := P.e₁₂_F3, e₂₃_F3 := P.e₂₃_F3, e₃₄_F3 := P.e₃₄_F3, e₄₁_pi := P.e₄₁_pi,
      deg_v1 := by have h := P.deg_v1; cases hs : P.side <;> simp only [hs, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> exact h.symm,
      deg_v2 := P.deg_v2.symm,
      deg_v3 := P.deg_v3.symm,
      deg_v4 := by have h := P.deg_v4; cases hs : P.side <;> simp only [hs, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> exact h.symm }
  fourCycles := D.fourCycles.map fun Q =>
    { side := !Q.side, v₁ := Q.v₁, v₂ := Q.v₂, v₃ := Q.v₃, v₄ := Q.v₄,
      e₁₂ := Q.e₁₂, e₂₃ := Q.e₂₃, e₃₄ := Q.e₃₄, e₄₁ := Q.e₄₁,
      x := Q.x, y := Q.y, ex₁ := Q.ex₁, ex₃ := Q.ex₃, ey₂ := Q.ey₂, ey₄ := Q.ey₄,
      nodup := Q.nodup, edges_nodup := Q.edges_nodup,
      v_side := fun v hv => by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Bool.not_eq_true']
        rw [Q.v_side v hv]; cases Q.side <;> simp,
      e₁₂_ends := Q.e₁₂_ends, e₂₃_ends := Q.e₂₃_ends, e₃₄_ends := Q.e₃₄_ends, e₄₁_ends := Q.e₄₁_ends,
      es_F3 := Q.es_F3, es_not_pi := Q.es_not_pi,
      x_not_mem := Q.x_not_mem, y_not_mem := Q.y_not_mem,
      ex₁_ends := Q.ex₁_ends, ex₃_ends := Q.ex₃_ends, ey₂_ends := Q.ey₂_ends, ey₄_ends := Q.ey₄_ends,
      ext_in_Fi := by have h := Q.ext_in_Fi; cases hs : Q.side <;> simp only [hs, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> exact h }
  oddCycles_nodup := List.pairwise_map.mpr (D.oddCycles_nodup.imp fun h => h)
  badPaths_nodup := List.pairwise_map.mpr (D.badPaths_nodup.imp fun h => h)
  fourCycles_nodup := List.pairwise_map.mpr (D.fourCycles_nodup.imp fun h => h)
  disj_odd_path := fun _ hC _ hP v hvC hvP => by
    obtain ⟨C, hC', rfl⟩ := List.mem_map.mp hC
    obtain ⟨P, hP', rfl⟩ := List.mem_map.mp hP
    exact D.disj_odd_path C hC' P hP' v hvC hvP
  disj_odd_four := fun _ hC _ hQ v hvC hvQ => by
    obtain ⟨C, hC', rfl⟩ := List.mem_map.mp hC
    obtain ⟨Q, hQ', rfl⟩ := List.mem_map.mp hQ
    exact D.disj_odd_four C hC' Q hQ' v hvC hvQ
  disj_path_four := fun _ hP _ hQ v hvP hvQ => by
    obtain ⟨P, hP', rfl⟩ := List.mem_map.mp hP
    obtain ⟨Q, hQ', rfl⟩ := List.mem_map.mp hQ
    exact D.disj_path_four P hP' Q hQ' v hvP hvQ
  F3_edges_cover := fun e => by
    rw [D.F3_edges_cover e]
    simp only [List.mem_map, exists_exists_and_eq_and]
  oddCycle_deg1 := fun _ hC v hv => by
    obtain ⟨C, hC', rfl⟩ := List.mem_map.mp hC
    exact (D.oddCycle_deg1 C hC' v hv).symm
  fourCycle_deg1 := fun _ hQ v hv => by
    obtain ⟨Q, hQ', rfl⟩ := List.mem_map.mp hQ
    exact (D.fourCycle_deg1 Q hQ' v hv).symm
  twoBad_diff := fun v₁ v₂ v₃ v₄ m₁ m₂ e₁₂ e₃₄ hnd hside hm₁ hm₂ he₁₂ he₃₄ h1 h2 h3 h4 hr => by
    have hside' : (∀ v ∈ [v₁, v₂, v₃, v₄], v ∈ V₁) ∨ (∀ v ∈ [v₁, v₂, v₃, v₄], v ∉ V₁) := by
      rcases hside with h | h
      · exact Or.inr fun v hv => (Finset.mem_sdiff.mp (h v hv)).2
      · exact Or.inl fun v hv => by by_contra hn; exact h v hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩)
    exact (D.twoBad_diff v₁ v₂ v₃ v₄ m₁ m₂ e₁₂ e₃₄ hnd hside' hm₁ hm₂ he₁₂ he₃₄ h1 h2 h3 h4 hr).symm
  markedBadPath_edges := fun side v₁ v₂ v₃ v₄ m e₁₂ e₂₃ e₃₄ hnd hside hm h12 h23 h34 hm_e h12_e h23_e h34_e hn3 => by
    have hside' : ∀ v ∈ [v₁, v₂, v₃, v₄], (v ∈ V₁) ↔ (!side = true) := fun v hv => by
      have h := hside v hv
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at h
      cases side <;> simp at h ⊢ <;> tauto
    have hres := D.markedBadPath_edges (!side) v₁ v₂ v₃ v₄ m e₁₂ e₂₃ e₃₄ hnd hside' hm h12 h23 h34 hm_e h12_e h23_e h34_e hn3
    cases side <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres ⊢ <;> exact hres
  zeroBad_not_special := fun side v₁ v₂ v₃ v₄ e₁₂ e₂₃ e₃₄ e₄₁ hnd hside h12 h23 h34 h41 h12_e h23_e h34_e h41_e hn3 hex => by
    have hside' : ∀ v ∈ [v₁, v₂, v₃, v₄], (v ∈ V₁) ↔ (!side = true) := fun v hv => by
      have h := hside v hv
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at h
      cases side <;> simp at h ⊢ <;> tauto
    refine D.zeroBad_not_special (!side) v₁ v₂ v₃ v₄ e₁₂ e₂₃ e₃₄ e₄₁ hnd hside' h12 h23 h34 h41 h12_e h23_e h34_e h41_e hn3 ?_
    rcases hex with ⟨x, y, ex₁, ex₃, ey₂, ey₄, hx, hy, h1, h2, h3, h4, hext⟩
    refine ⟨x, y, ex₁, ex₃, ey₂, ey₄, hx, hy, h1, h2, h3, h4, ?_⟩
    cases side <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hext ⊢ <;> exact hext

/-- `V₃`: vertices incident to at least one edge of `F₃`. -/
private def setV3 {G : Multigraph V E} (F₃ : Finset E) : Finset V :=
  Finset.univ.filter fun v => ∃ e ∈ F₃, v ∈ G.ends e

/-- Membership in `setV3 F₃` characterized via the three `F₃` component families. -/
private lemma mem_setV3_iff {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃) (v : V) :
    v ∈ setV3 (G := G) F₃ ↔
      (∃ C ∈ D.oddCycles, v ∈ C.vs) ∨
      (∃ P ∈ D.badPaths, v ∈ [P.v₁, P.v₂, P.v₃, P.v₄]) ∨
      (∃ Q ∈ D.fourCycles, v ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄]) := by
  simp only [setV3, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, he3, hve⟩
    rcases (D.F3_edges_cover e).mp he3 with ⟨C, hC, heC⟩ | ⟨P, hP, heP⟩ | ⟨Q, hQ, heQ⟩
    · left; refine ⟨C, hC, ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp heC
      have hi' : i < C.vs.length := by have := C.len_eq; omega
      have hend := C.ends_ok i hi'
      rw [hend, Sym2.mem_iff] at hve
      rcases hve with rfl | rfl <;> exact List.getElem_mem _
    · right; left; refine ⟨P, hP, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heP ⊢
      rcases heP with rfl | rfl | rfl
      · rw [P.e₁₂_ends, Sym2.mem_iff] at hve; tauto
      · rw [P.e₂₃_ends, Sym2.mem_iff] at hve; tauto
      · rw [P.e₃₄_ends, Sym2.mem_iff] at hve; tauto
    · right; right; refine ⟨Q, hQ, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heQ ⊢
      rcases heQ with rfl | rfl | rfl | rfl
      · rw [Q.e₁₂_ends, Sym2.mem_iff] at hve; tauto
      · rw [Q.e₂₃_ends, Sym2.mem_iff] at hve; tauto
      · rw [Q.e₃₄_ends, Sym2.mem_iff] at hve; tauto
      · rw [Q.e₄₁_ends, Sym2.mem_iff] at hve; tauto
  · rintro (⟨C, hC, hvC⟩ | ⟨P, hP, hvP⟩ | ⟨Q, hQ, hvQ⟩)
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvC
      have hie : i < C.es.length := by have := C.len_eq; omega
      exact ⟨C.es[i]'hie, C.es_in_F3 _ (List.getElem_mem hie),
        (C.ends_ok i hi) ▸ Sym2.mem_mk_left _ _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hvP
      rcases hvP with rfl | rfl | rfl | rfl
      · exact ⟨P.e₁₂, P.e₁₂_F3, P.e₁₂_ends ▸ Sym2.mem_mk_left _ _⟩
      · exact ⟨P.e₁₂, P.e₁₂_F3, P.e₁₂_ends ▸ Sym2.mem_mk_right _ _⟩
      · exact ⟨P.e₃₄, P.e₃₄_F3, P.e₃₄_ends ▸ Sym2.mem_mk_left _ _⟩
      · exact ⟨P.e₃₄, P.e₃₄_F3, P.e₃₄_ends ▸ Sym2.mem_mk_right _ _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hvQ
      rcases hvQ with rfl | rfl | rfl | rfl
      · exact ⟨Q.e₁₂, Q.es_F3.1, Q.e₁₂_ends ▸ Sym2.mem_mk_left _ _⟩
      · exact ⟨Q.e₁₂, Q.es_F3.1, Q.e₁₂_ends ▸ Sym2.mem_mk_right _ _⟩
      · exact ⟨Q.e₃₄, Q.es_F3.2.2.1, Q.e₃₄_ends ▸ Sym2.mem_mk_left _ _⟩
      · exact ⟨Q.e₃₄, Q.es_F3.2.2.1, Q.e₃₄_ends ▸ Sym2.mem_mk_right _ _⟩

/-- Every vertex of `V₃` already has `2` internal edges on its own side (in `F₃ ∪ π`), so every
edge of `F₁ ∪ F₂` incident to `v ∈ V₃` MUST cross between `V₁` and `V₁ᶜ`! -/
private lemma V3_F12_cross {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃)
    {v : V} (hv : v ∈ setV3 (G := G) F₃) {e : E} (he : e ∈ F₁ ∪ F₂)
    (hve : v ∈ G.ends e) {u : V} (heu : G.ends e = s(v, u)) :
    (u ∈ V₁) ↔ (v ∉ V₁) := by
  have he_nF3 : e ∉ F₃ := fun h3 => by
    rcases Finset.mem_union.mp he with h1 | h2
    · exact Finset.disjoint_left.mp D.disj13 h1 h3
    · exact Finset.disjoint_left.mp D.disj23 h2 h3
  have he_npi : e ∉ π := fun hpi => by
    refine Finset.disjoint_left.mp D.disj_pi hpi ?_
    rcases Finset.mem_union.mp he with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
  -- Find 2 distinct edges `e₁, e₂ ∈ F₃ ∪ π` incident to `v` with both endpoints on `v`'s side!
  have hex2 : ∃ e₁ e₂ : E, e₁ ≠ e₂ ∧ (e₁ ∈ F₃ ∨ e₁ ∈ π) ∧ (e₂ ∈ F₃ ∨ e₂ ∈ π) ∧
      v ∈ G.ends e₁ ∧ v ∈ G.ends e₂ ∧
      (∀ w ∈ G.ends e₁, (w ∈ V₁) ↔ (v ∈ V₁)) ∧
      (∀ w ∈ G.ends e₂, (w ∈ V₁) ↔ (v ∈ V₁)) := by
    rcases (mem_setV3_iff D v).mp hv with ⟨C, hC, hvC⟩ | ⟨P, hP, hvP⟩ | ⟨Q, hQ, hvQ⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvC
      have hlen := C.len_ge; have heq := C.len_eq
      let j := (i + C.vs.length - 1) % C.vs.length
      have hj : j < C.vs.length := Nat.mod_lt _ (by omega)
      have hj_step : (j + 1) % C.vs.length = i := by
        dsimp only [j]; rw [Nat.mod_add_mod]
        have h1 : i + C.vs.length - 1 + 1 = i + C.vs.length := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have hji : j ≠ i := by
        intro h; have h1 := hj_step; rw [h] at h1
        by_cases hlt : i + 1 < C.vs.length
        · rw [Nat.mod_eq_of_lt hlt] at h1; omega
        · have : i + 1 = C.vs.length := by omega
          rw [this, Nat.mod_self] at h1; omega
      have he_ne : C.es[i]'(by omega) ≠ C.es[j]'(by omega) := fun h =>
        hji ((congrArg Fin.val (List.nodup_iff_injective_getElem.mp C.es_nodup
          (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) h)).symm)
      refine ⟨C.es[i]'(by omega), C.es[j]'(by omega), he_ne,
        Or.inl (C.es_in_F3 _ (List.getElem_mem _)), Or.inl (C.es_in_F3 _ (List.getElem_mem _)),
        (C.ends_ok i hi) ▸ Sym2.mem_mk_left _ _,
        (by simp only [C.ends_ok j hj, hj_step]; exact Sym2.mem_mk_right _ _), ?_, ?_⟩
      · intro w hw; rw [C.ends_ok i hi, Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · rfl
        · exact (C.vs_side _ (List.getElem_mem _)).trans (C.vs_side _ (List.getElem_mem _)).symm
      · intro w hw; rw [C.ends_ok j hj, Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact (C.vs_side _ (List.getElem_mem _)).trans (C.vs_side _ (List.getElem_mem _)).symm
        · exact (C.vs_side _ (List.getElem_mem _)).trans (C.vs_side _ (List.getElem_mem _)).symm
    · have hndE := P.edges_nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndE
      have hside_eq : ∀ a ∈ [P.v₁, P.v₂, P.v₃, P.v₄], ∀ b ∈ [P.v₁, P.v₂, P.v₃, P.v₄], (a ∈ V₁) ↔ (b ∈ V₁) :=
        fun a ha b hb => (P.v_side a ha).trans (P.v_side b hb).symm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvP
      rcases hvP with rfl | rfl | rfl | rfl
      · refine ⟨P.e₁₂, P.e₄₁, hndE.1.2.2, Or.inl P.e₁₂_F3, Or.inr P.e₄₁_pi,
          P.e₁₂_ends ▸ Sym2.mem_mk_left _ _, P.e₄₁_ends ▸ Sym2.mem_mk_right _ _, ?_, ?_⟩
        · intro w hw; rw [P.e₁₂_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hside_eq _ (by simp) _ (by simp)
        · intro w hw; rw [P.e₄₁_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hside_eq _ (by simp) _ (by simp)
      · refine ⟨P.e₁₂, P.e₂₃, hndE.1.1, Or.inl P.e₁₂_F3, Or.inl P.e₂₃_F3,
          P.e₁₂_ends ▸ Sym2.mem_mk_right _ _, P.e₂₃_ends ▸ Sym2.mem_mk_left _ _, ?_, ?_⟩
        · intro w hw; rw [P.e₁₂_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hside_eq _ (by simp) _ (by simp)
        · intro w hw; rw [P.e₂₃_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hside_eq _ (by simp) _ (by simp)
      · refine ⟨P.e₂₃, P.e₃₄, hndE.2.1.1, Or.inl P.e₂₃_F3, Or.inl P.e₃₄_F3,
          P.e₂₃_ends ▸ Sym2.mem_mk_right _ _, P.e₃₄_ends ▸ Sym2.mem_mk_left _ _, ?_, ?_⟩
        · intro w hw; rw [P.e₂₃_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hside_eq _ (by simp) _ (by simp)
        · intro w hw; rw [P.e₃₄_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hside_eq _ (by simp) _ (by simp)
      · refine ⟨P.e₃₄, P.e₄₁, hndE.2.2.1, Or.inl P.e₃₄_F3, Or.inr P.e₄₁_pi,
          P.e₃₄_ends ▸ Sym2.mem_mk_right _ _, P.e₄₁_ends ▸ Sym2.mem_mk_left _ _, ?_, ?_⟩
        · intro w hw; rw [P.e₃₄_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hside_eq _ (by simp) _ (by simp)
        · intro w hw; rw [P.e₄₁_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hside_eq _ (by simp) _ (by simp)
    · have hndE := Q.edges_nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndE
      have hside_eq : ∀ a ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄], ∀ b ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄], (a ∈ V₁) ↔ (b ∈ V₁) :=
        fun a ha b hb => (Q.v_side a ha).trans (Q.v_side b hb).symm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvQ
      rcases hvQ with rfl | rfl | rfl | rfl
      · refine ⟨Q.e₁₂, Q.e₄₁, hndE.1.2.2, Or.inl Q.es_F3.1, Or.inl Q.es_F3.2.2.2,
          Q.e₁₂_ends ▸ Sym2.mem_mk_left _ _, Q.e₄₁_ends ▸ Sym2.mem_mk_right _ _, ?_, ?_⟩
        · intro w hw; rw [Q.e₁₂_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hside_eq _ (by simp) _ (by simp)
        · intro w hw; rw [Q.e₄₁_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hside_eq _ (by simp) _ (by simp)
      · refine ⟨Q.e₁₂, Q.e₂₃, hndE.1.1, Or.inl Q.es_F3.1, Or.inl Q.es_F3.2.1,
          Q.e₁₂_ends ▸ Sym2.mem_mk_right _ _, Q.e₂₃_ends ▸ Sym2.mem_mk_left _ _, ?_, ?_⟩
        · intro w hw; rw [Q.e₁₂_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hside_eq _ (by simp) _ (by simp)
        · intro w hw; rw [Q.e₂₃_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hside_eq _ (by simp) _ (by simp)
      · refine ⟨Q.e₂₃, Q.e₃₄, hndE.2.1.1, Or.inl Q.es_F3.2.1, Or.inl Q.es_F3.2.2.1,
          Q.e₂₃_ends ▸ Sym2.mem_mk_right _ _, Q.e₃₄_ends ▸ Sym2.mem_mk_left _ _, ?_, ?_⟩
        · intro w hw; rw [Q.e₂₃_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hside_eq _ (by simp) _ (by simp)
        · intro w hw; rw [Q.e₃₄_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hside_eq _ (by simp) _ (by simp)
      · refine ⟨Q.e₃₄, Q.e₄₁, hndE.2.2.1, Or.inl Q.es_F3.2.2.1, Or.inl Q.es_F3.2.2.2,
          Q.e₃₄_ends ▸ Sym2.mem_mk_right _ _, Q.e₄₁_ends ▸ Sym2.mem_mk_left _ _, ?_, ?_⟩
        · intro w hw; rw [Q.e₃₄_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hside_eq _ (by simp) _ (by simp)
        · intro w hw; rw [Q.e₄₁_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hside_eq _ (by simp) _ (by simp)
  obtain ⟨e₁, e₂, hne12, h1_3p, h2_3p, hv1, hv2, hs1, hs2⟩ := hex2
  have he_ne1 : e ≠ e₁ := fun h => by subst h; rcases h1_3p with h3 | hp; exact he_nF3 h3; exact he_npi hp
  have he_ne2 : e ≠ e₂ := fun h => by subst h; rcases h2_3p with h3 | hp; exact he_nF3 h3; exact he_npi hp
  by_cases hvV : v ∈ V₁
  · simp only [hvV, not_true_eq_false, iff_false]
    intro huV
    have hsub : ({e, e₁, e₂} : Finset E) ⊆ Finset.univ.filter fun f => v ∈ G.ends f ∧ ∀ w ∈ G.ends f, w ∈ V₁ := by
      intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with hf | hf | hf <;> rw [hf]
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve, fun w hw => ?_⟩
        rw [heu, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1, fun w hw => (hs1 w hw).mpr hvV⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2, fun w hw => (hs2 w hw).mpr hvV⟩
    have h3 : ({e, e₁, e₂} : Finset E).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [he_ne1, he_ne2]), Finset.card_pair hne12]
    have := (Finset.card_le_card hsub).trans (D.opt.deg1 v hvV); omega
  · simp only [hvV, not_false_eq_true, iff_true]
    by_contra huV
    have hsub : ({e, e₁, e₂} : Finset E) ⊆ Finset.univ.filter fun f => v ∈ G.ends f ∧ ∀ w ∈ G.ends f, w ∉ V₁ := by
      intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with hf | hf | hf <;> rw [hf]
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve, fun w hw => ?_⟩
        rw [heu, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1, fun w hw hw1 => hvV ((hs1 w hw).mp hw1)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2, fun w hw hw1 => hvV ((hs2 w hw).mp hw1)⟩
    have h3 : ({e, e₁, e₂} : Finset E).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [he_ne1, he_ne2]), Finset.card_pair hne12]
    have := (Finset.card_le_card hsub).trans (D.opt.deg2 v hvV); omega

/-! ### 2. Vertex shrinking `ψ` and the multigraph `R₁` for Stage 2 -/

/-- The list of pairs `(a, b)` inside `V₁ᶜ ∩ V₃` shrunk together to form `R₁`. -/
private def shrinkPairs {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃) : List (V × V) :=
  (D.oddCycles.filterMap fun C =>
    if C.side = false then some (C.vs[0]'(by have := C.len_ge; omega), C.vs[2]'(by have := C.len_ge; omega))
    else none) ++
  (D.badPaths.filterMap fun P =>
    if P.side = false then some (P.v₁, P.v₃) else none) ++
  (D.fourCycles.flatMap fun Q =>
    if Q.side = false then [(Q.v₁, Q.v₃), (Q.v₂, Q.v₄)] else [])

/-- Every pair `(a, b) ∈ shrinkPairs D` lies in `V₁ᶜ ∩ V₃`, has `a ≠ b`, `deg_{F₁}(a) = deg_{F₁}(b) = 1`,
`deg_{G₂ \ π}(b) = 2`, and `a, b` are in the same component of `G \ π`; and distinct pairs are
vertex-disjoint. -/
private lemma shrinkPairs_spec {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃) :
    (∀ p ∈ shrinkPairs D,
      p.1 ≠ p.2 ∧ p.1 ∉ V₁ ∧ p.2 ∉ V₁ ∧ p.1 ∈ setV3 (G := G) F₃ ∧ p.2 ∈ setV3 (G := G) F₃ ∧
      G.subDegree F₁ p.1 = 1 ∧ G.subDegree F₁ p.2 = 1 ∧
      (Finset.univ.filter fun f : E => f ∉ π ∧ p.2 ∈ G.ends f ∧ ∀ w ∈ G.ends f, w ∉ V₁).card = 2 ∧
      ((G.restrictEdges (Finset.univ \ π)).toSimpleGraph (fun e => hloop e.1)).Reachable p.1 p.2) ∧
    (shrinkPairs D).Pairwise fun p₁ p₂ => p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2 := by
  let G_np := (G.restrictEdges (Finset.univ \ π)).toSimpleGraph (fun e => hloop e.1)
  have hadj_np : ∀ {e : E} {u v : V}, e ∉ π → G.ends e = s(u, v) → G_np.Adj u v := fun {e _ _} hnpi he =>
    ⟨⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnpi⟩⟩, he⟩
  have hdeg2_of : ∀ (v : V) (e₁ e₂ : E), v ∉ V₁ → e₁ ≠ e₂ → e₁ ∉ π → e₂ ∉ π →
      v ∈ G.ends e₁ → v ∈ G.ends e₂ →
      (∀ w ∈ G.ends e₁, w ∉ V₁) → (∀ w ∈ G.ends e₂, w ∉ V₁) →
      (Finset.univ.filter fun f : E => f ∉ π ∧ v ∈ G.ends f ∧ ∀ w ∈ G.ends f, w ∉ V₁).card = 2 := by
    intro v e₁ e₂ hv hne hn1 hn2 hv1 hv2 ha1 ha2
    have hle := (Finset.card_le_card (show (Finset.univ.filter fun f : E => f ∉ π ∧ v ∈ G.ends f ∧ ∀ w ∈ G.ends f, w ∉ V₁) ⊆
        Finset.univ.filter fun f : E => v ∈ G.ends f ∧ ∀ w ∈ G.ends f, w ∉ V₁ by
          intro f hf; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2.2⟩)).trans (D.opt.deg2 v hv)
    have hge : ({e₁, e₂} : Finset E) ⊆ Finset.univ.filter fun f : E => f ∉ π ∧ v ∈ G.ends f ∧ ∀ w ∈ G.ends f, w ∉ V₁ := by
      intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with hf | hf <;> rw [hf]
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn1, hv1, ha1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn2, hv2, ha2⟩
    have := (Finset.card_pair hne) ▸ Finset.card_le_card hge
    omega
  constructor
  · intro p hp
    simp only [shrinkPairs, List.mem_append, List.mem_filterMap, List.mem_flatMap] at hp
    rcases hp with (⟨C, hC, hmk⟩ | ⟨P, hP, hmk⟩) | ⟨Q, hQ, hmem⟩
    · split_ifs at hmk with hs; cases hmk
      have hlen := C.len_ge; have heq := C.len_eq
      have hv0_nV : C.vs[0]'(by omega) ∉ V₁ := by
        intro h; have := (C.vs_side _ (List.getElem_mem _)).mp h; rw [hs] at this; cases this
      have hv2_nV : C.vs[2]'(by omega) ∉ V₁ := by
        intro h; have := (C.vs_side _ (List.getElem_mem _)).mp h; rw [hs] at this; cases this
      have hne02 : C.vs[0]'(by omega) ≠ C.vs[2]'(by omega) := fun h => by
        have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp C.vs_nodup
          (a₁ := ⟨0, by omega⟩) (a₂ := ⟨2, by omega⟩) h); dsimp at this; omega
      have he12_ne : C.es[1]'(by omega) ≠ C.es[2]'(by omega) := fun h => by
        have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp C.es_nodup
          (a₁ := ⟨1, by omega⟩) (a₂ := ⟨2, by omega⟩) h); dsimp at this; omega
      have he0 : G.ends (C.es[0]'(by omega)) = s(C.vs[0]'(by omega), C.vs[1]'(by omega)) := by
        simpa [Nat.mod_eq_of_lt (by omega : 1 < C.vs.length)] using C.ends_ok 0 (by omega)
      have he1 : G.ends (C.es[1]'(by omega)) = s(C.vs[1]'(by omega), C.vs[2]'(by omega)) := by
        simpa [Nat.mod_eq_of_lt (by omega : 2 < C.vs.length)] using C.ends_ok 1 (by omega)
      have he2 : G.ends (C.es[2]'(by omega)) = s(C.vs[2]'(by omega), C.vs[3 % C.vs.length]'(Nat.mod_lt _ (by omega))) :=
        C.ends_ok 2 (by omega)
      refine ⟨hne02, hv0_nV, hv2_nV,
        (mem_setV3_iff D _).mpr (Or.inl ⟨C, hC, List.getElem_mem _⟩),
        (mem_setV3_iff D _).mpr (Or.inl ⟨C, hC, List.getElem_mem _⟩),
        (D.oddCycle_deg1 C hC _ (List.getElem_mem _)).1,
        (D.oddCycle_deg1 C hC _ (List.getElem_mem _)).1,
        hdeg2_of _ _ _ hv2_nV he12_ne (C.es_not_pi _ (List.getElem_mem _)) (C.es_not_pi _ (List.getElem_mem _))
          (he1 ▸ Sym2.mem_mk_right _ _) (he2 ▸ Sym2.mem_mk_left _ _)
          (fun w hw => by rw [he1, Sym2.mem_iff] at hw; intro hw1; rcases hw with rfl | rfl <;> (have := (C.vs_side _ (List.getElem_mem _)).mp hw1; rw [hs] at this; cases this))
          (fun w hw => by rw [he2, Sym2.mem_iff] at hw; intro hw1; rcases hw with rfl | rfl <;> (have := (C.vs_side _ (List.getElem_mem _)).mp hw1; rw [hs] at this; cases this)),
        (hadj_np (C.es_not_pi _ (List.getElem_mem _)) he0).reachable.trans
          (hadj_np (C.es_not_pi _ (List.getElem_mem _)) he1).reachable⟩
    · split_ifs at hmk with hs; cases hmk
      have hnd := P.nodup; have hndE := P.edges_nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd hndE
      have hnV : ∀ w ∈ [P.v₁, P.v₂, P.v₃, P.v₄], w ∉ V₁ := fun w hw h1 => by
        have := (P.v_side w hw).mp h1; rw [hs] at this; cases this
      have hnpi : ∀ e ∈ [P.e₁₂, P.e₂₃, P.e₃₄], e ∉ π := fun e he hpi => by
        refine Finset.disjoint_left.mp D.disj_pi hpi (Finset.mem_union_right _ ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl; exact P.e₁₂_F3; exact P.e₂₃_F3; exact P.e₃₄_F3
      have hd1 := P.deg_v1; rw [hs] at hd1; simp only [Bool.false_eq_true, ↓reduceIte] at hd1
      refine ⟨hnd.1.2.1, hnV P.v₁ (by simp), hnV P.v₃ (by simp),
        (mem_setV3_iff D _).mpr (Or.inr (Or.inl ⟨P, hP, by simp⟩)),
        (mem_setV3_iff D _).mpr (Or.inr (Or.inl ⟨P, hP, by simp⟩)),
        hd1.1, P.deg_v3.1,
        hdeg2_of P.v₃ P.e₂₃ P.e₃₄ (hnV P.v₃ (by simp)) hndE.2.1.1 (hnpi P.e₂₃ (by simp)) (hnpi P.e₃₄ (by simp))
          (P.e₂₃_ends ▸ Sym2.mem_mk_right _ _) (P.e₃₄_ends ▸ Sym2.mem_mk_left _ _)
          (fun w hw => by rw [P.e₂₃_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hnV _ (by simp))
          (fun w hw => by rw [P.e₃₄_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hnV _ (by simp)),
        (hadj_np (hnpi P.e₁₂ (by simp)) P.e₁₂_ends).reachable.trans
          (hadj_np (hnpi P.e₂₃ (by simp)) P.e₂₃_ends).reachable⟩
    · split_ifs at hmem with hs
      · have hnd := Q.nodup; have hndE := Q.edges_nodup
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd hndE
        have hnV : ∀ w ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄], w ∉ V₁ := fun w hw h1 => by
          have := (Q.v_side w hw).mp h1; rw [hs] at this; cases this
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · refine ⟨hnd.1.2.1, hnV Q.v₁ (by simp), hnV Q.v₃ (by simp),
            (mem_setV3_iff D _).mpr (Or.inr (Or.inr ⟨Q, hQ, by simp⟩)),
            (mem_setV3_iff D _).mpr (Or.inr (Or.inr ⟨Q, hQ, by simp⟩)),
            (D.fourCycle_deg1 Q hQ Q.v₁ (by simp)).1, (D.fourCycle_deg1 Q hQ Q.v₃ (by simp)).1,
            hdeg2_of Q.v₃ Q.e₂₃ Q.e₃₄ (hnV Q.v₃ (by simp)) hndE.2.1.1 Q.es_not_pi.2.1 Q.es_not_pi.2.2.1
              (Q.e₂₃_ends ▸ Sym2.mem_mk_right _ _) (Q.e₃₄_ends ▸ Sym2.mem_mk_left _ _)
              (fun w hw => by rw [Q.e₂₃_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hnV _ (by simp))
              (fun w hw => by rw [Q.e₃₄_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hnV _ (by simp)),
            (hadj_np Q.es_not_pi.1 Q.e₁₂_ends).reachable.trans (hadj_np Q.es_not_pi.2.1 Q.e₂₃_ends).reachable⟩
        · refine ⟨hnd.2.1.2, hnV Q.v₂ (by simp), hnV Q.v₄ (by simp),
            (mem_setV3_iff D _).mpr (Or.inr (Or.inr ⟨Q, hQ, by simp⟩)),
            (mem_setV3_iff D _).mpr (Or.inr (Or.inr ⟨Q, hQ, by simp⟩)),
            (D.fourCycle_deg1 Q hQ Q.v₂ (by simp)).1, (D.fourCycle_deg1 Q hQ Q.v₄ (by simp)).1,
            hdeg2_of Q.v₄ Q.e₃₄ Q.e₄₁ (hnV Q.v₄ (by simp)) hndE.2.2.1 Q.es_not_pi.2.2.1 Q.es_not_pi.2.2.2
              (Q.e₃₄_ends ▸ Sym2.mem_mk_right _ _) (Q.e₄₁_ends ▸ Sym2.mem_mk_left _ _)
              (fun w hw => by rw [Q.e₃₄_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hnV _ (by simp))
              (fun w hw => by rw [Q.e₄₁_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hnV _ (by simp)),
            (hadj_np Q.es_not_pi.2.1 Q.e₂₃_ends).reachable.trans (hadj_np Q.es_not_pi.2.2.1 Q.e₃₄_ends).reachable⟩
      · simp at hmem
  · -- Pairwise disjointness across the three concatenated lists!
    have h1 : (D.oddCycles.filterMap fun C =>
        if C.side = false then some (C.vs[0]'(by have := C.len_ge; omega), C.vs[2]'(by have := C.len_ge; omega)) else none).Pairwise
        fun p₁ p₂ => p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2 := by
      have hpw_fm : ∀ {l : List (BadOddCycle G V₁ π F₃)} {f : BadOddCycle G V₁ π F₃ → Option (V × V)},
          l.Pairwise (fun C₁ C₂ => ∀ v ∈ C₁.vs, v ∉ C₂.vs) →
          (∀ C₁ C₂ p₁ p₂, (∀ v ∈ C₁.vs, v ∉ C₂.vs) → f C₁ = some p₁ → f C₂ = some p₂ →
            p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2) →
          (l.filterMap f).Pairwise fun p₁ p₂ => p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2 := by
        intro l f hl hRS; induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.pairwise_cons] at hl
          cases hf : f a with
          | none => simp [hf]; exact ih hl.2
          | some b =>
            simp only [List.filterMap_cons_some hf, List.pairwise_cons]
            refine ⟨fun b' hb' => ?_, ih hl.2⟩
            obtain ⟨a', ha', hf'⟩ := List.mem_filterMap.mp hb'
            exact hRS a a' b b' (hl.1 a' ha') hf hf'
      refine hpw_fm D.oddCycles_nodup fun C₁ C₂ p₁ p₂ hdisj h1 h2 => ?_
      split_ifs at h1; split_ifs at h2; cases h1; cases h2
      exact ⟨fun h => hdisj (C₁.vs[0]'(by have := C₁.len_ge; omega)) (List.getElem_mem _) (by dsimp only at h; rw [h]; exact List.getElem_mem _),
             fun h => hdisj (C₁.vs[0]'(by have := C₁.len_ge; omega)) (List.getElem_mem _) (by dsimp only at h; rw [h]; exact List.getElem_mem _),
             fun h => hdisj (C₁.vs[2]'(by have := C₁.len_ge; omega)) (List.getElem_mem _) (by dsimp only at h; rw [h]; exact List.getElem_mem _),
             fun h => hdisj (C₁.vs[2]'(by have := C₁.len_ge; omega)) (List.getElem_mem _) (by dsimp only at h; rw [h]; exact List.getElem_mem _)⟩
    have h2 : (D.badPaths.filterMap fun P => if P.side = false then some (P.v₁, P.v₃) else none).Pairwise
        fun p₁ p₂ => p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2 := by
      have hpw_fm : ∀ {l : List (BadPath G V₁ π F₁ F₂ F₃)} {f : BadPath G V₁ π F₁ F₂ F₃ → Option (V × V)},
          l.Pairwise (fun P₁ P₂ => ∀ v ∈ [P₁.v₁, P₁.v₂, P₁.v₃, P₁.v₄], v ∉ [P₂.v₁, P₂.v₂, P₂.v₃, P₂.v₄]) →
          (∀ P₁ P₂ p₁ p₂, (∀ v ∈ [P₁.v₁, P₁.v₂, P₁.v₃, P₁.v₄], v ∉ [P₂.v₁, P₂.v₂, P₂.v₃, P₂.v₄]) →
            f P₁ = some p₁ → f P₂ = some p₂ →
            p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2) →
          (l.filterMap f).Pairwise fun p₁ p₂ => p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2 := by
        intro l f hl hRS; induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.pairwise_cons] at hl
          cases hf : f a with
          | none => simp [hf]; exact ih hl.2
          | some b =>
            simp only [List.filterMap_cons_some hf, List.pairwise_cons]
            refine ⟨fun b' hb' => ?_, ih hl.2⟩
            obtain ⟨a', ha', hf'⟩ := List.mem_filterMap.mp hb'
            exact hRS a a' b b' (hl.1 a' ha') hf hf'
      refine hpw_fm D.badPaths_nodup fun P₁ P₂ p₁ p₂ hdisj h1 h2 => ?_
      split_ifs at h1; split_ifs at h2; cases h1; cases h2
      exact ⟨fun h => hdisj P₁.v₁ (by simp) (by dsimp only at h; rw [h]; simp),
             fun h => hdisj P₁.v₁ (by simp) (by dsimp only at h; rw [h]; simp),
             fun h => hdisj P₁.v₃ (by simp) (by dsimp only at h; rw [h]; simp),
             fun h => hdisj P₁.v₃ (by simp) (by dsimp only at h; rw [h]; simp)⟩
    have h3 : (D.fourCycles.flatMap fun Q => if Q.side = false then [(Q.v₁, Q.v₃), (Q.v₂, Q.v₄)] else []).Pairwise
        fun p₁ p₂ => p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2 := by
      have hpw_flat : ∀ {l : List (SpecialFourCycle G V₁ π F₁ F₂ F₃)} {f : SpecialFourCycle G V₁ π F₁ F₂ F₃ → List (V × V)},
          l.Pairwise (fun Q₁ Q₂ => ∀ v ∈ [Q₁.v₁, Q₁.v₂, Q₁.v₃, Q₁.v₄], v ∉ [Q₂.v₁, Q₂.v₂, Q₂.v₃, Q₂.v₄]) →
          (∀ Q ∈ l, (f Q).Pairwise fun p₁ p₂ => p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2) →
          (∀ Q₁ Q₂, (∀ v ∈ [Q₁.v₁, Q₁.v₂, Q₁.v₃, Q₁.v₄], v ∉ [Q₂.v₁, Q₂.v₂, Q₂.v₃, Q₂.v₄]) →
            ∀ p₁ ∈ f Q₁, ∀ p₂ ∈ f Q₂, p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2) →
          (l.flatMap f).Pairwise fun p₁ p₂ => p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2 := by
        intro l f hl hself hcross; induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.pairwise_cons] at hl
          rw [List.flatMap_cons, List.pairwise_append]
          refine ⟨hself a (List.mem_cons_self ..), ih hl.2 (fun a' ha' => hself a' (List.mem_cons_of_mem _ ha')), ?_⟩
          intro b₁ hb₁ b₂ hb₂
          obtain ⟨a₂, ha₂, hb₂'⟩ := List.mem_flatMap.mp hb₂
          exact hcross a a₂ (hl.1 a₂ ha₂) b₁ hb₁ b₂ hb₂'
      refine hpw_flat D.fourCycles_nodup (fun Q _ => ?_) (fun Q₁ Q₂ hdisj p₁ hp₁ p₂ hp₂ => ?_)
      · split_ifs
        · have hnd := Q.nodup
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
          simp [hnd.1.1, hnd.1.2.2, Ne.symm hnd.2.1.1, hnd.2.2.1]
        · simp
      · split_ifs at hp₁ hp₂
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
          rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
          · exact ⟨fun h => hdisj Q₁.v₁ (by simp) (by dsimp only at h; rw [h]; simp),
                   fun h => hdisj Q₁.v₁ (by simp) (by dsimp only at h; rw [h]; simp),
                   fun h => hdisj Q₁.v₃ (by simp) (by dsimp only at h; rw [h]; simp),
                   fun h => hdisj Q₁.v₃ (by simp) (by dsimp only at h; rw [h]; simp)⟩
          · exact ⟨fun h => hdisj Q₁.v₁ (by simp) (by dsimp only at h; rw [h]; simp),
                   fun h => hdisj Q₁.v₁ (by simp) (by dsimp only at h; rw [h]; simp),
                   fun h => hdisj Q₁.v₃ (by simp) (by dsimp only at h; rw [h]; simp),
                   fun h => hdisj Q₁.v₃ (by simp) (by dsimp only at h; rw [h]; simp)⟩
          · exact ⟨fun h => hdisj Q₁.v₂ (by simp) (by dsimp only at h; rw [h]; simp),
                   fun h => hdisj Q₁.v₂ (by simp) (by dsimp only at h; rw [h]; simp),
                   fun h => hdisj Q₁.v₄ (by simp) (by dsimp only at h; rw [h]; simp),
                   fun h => hdisj Q₁.v₄ (by simp) (by dsimp only at h; rw [h]; simp)⟩
          · exact ⟨fun h => hdisj Q₁.v₂ (by simp) (by dsimp only at h; rw [h]; simp),
                   fun h => hdisj Q₁.v₂ (by simp) (by dsimp only at h; rw [h]; simp),
                   fun h => hdisj Q₁.v₄ (by simp) (by dsimp only at h; rw [h]; simp),
                   fun h => hdisj Q₁.v₄ (by simp) (by dsimp only at h; rw [h]; simp)⟩
        · simp at hp₂
        · simp at hp₁
        · simp at hp₁
    simp only [shrinkPairs, List.pairwise_append]
    refine ⟨⟨h1, h2, ?_⟩, h3, ?_⟩
    · intro p₁ hp₁ p₂ hp₂
      obtain ⟨C, hC, hmk1⟩ := List.mem_filterMap.mp hp₁
      obtain ⟨P, hP, hmk2⟩ := List.mem_filterMap.mp hp₂
      split_ifs at hmk1; split_ifs at hmk2; cases hmk1; cases hmk2
      exact ⟨fun h => D.disj_odd_path C hC P hP _ (List.getElem_mem _) (by dsimp only at h; rw [h]; simp),
             fun h => D.disj_odd_path C hC P hP _ (List.getElem_mem _) (by dsimp only at h; rw [h]; simp),
             fun h => D.disj_odd_path C hC P hP _ (List.getElem_mem _) (by dsimp only at h; rw [h]; simp),
             fun h => D.disj_odd_path C hC P hP _ (List.getElem_mem _) (by dsimp only at h; rw [h]; simp)⟩
    · intro p₁ hp₁ p₂ hp₂
      obtain ⟨Q, hQ, hp₂'⟩ := List.mem_flatMap.mp hp₂
      split_ifs at hp₂'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₂'
        rcases List.mem_append.mp hp₁ with hC1 | hP1
        · obtain ⟨C, hC, hmk1⟩ := List.mem_filterMap.mp hC1
          split_ifs at hmk1; cases hmk1
          rcases hp₂' with rfl | rfl <;>
            exact ⟨fun h => D.disj_odd_four C hC Q hQ _ (List.getElem_mem _) (by dsimp only at h; rw [h]; simp),
                   fun h => D.disj_odd_four C hC Q hQ _ (List.getElem_mem _) (by dsimp only at h; rw [h]; simp),
                   fun h => D.disj_odd_four C hC Q hQ _ (List.getElem_mem _) (by dsimp only at h; rw [h]; simp),
                   fun h => D.disj_odd_four C hC Q hQ _ (List.getElem_mem _) (by dsimp only at h; rw [h]; simp)⟩
        · obtain ⟨P, hP, hmk1⟩ := List.mem_filterMap.mp hP1
          split_ifs at hmk1; cases hmk1
          rcases hp₂' with rfl | rfl <;>
            exact ⟨fun h => D.disj_path_four P hP Q hQ P.v₁ (by simp) (by dsimp only at h; rw [h]; simp),
                   fun h => D.disj_path_four P hP Q hQ P.v₁ (by simp) (by dsimp only at h; rw [h]; simp),
                   fun h => D.disj_path_four P hP Q hQ P.v₃ (by simp) (by dsimp only at h; rw [h]; simp),
                   fun h => D.disj_path_four P hP Q hQ P.v₃ (by simp) (by dsimp only at h; rw [h]; simp)⟩
      · simp at hp₂'

/-- Idempotent vertex-shrinking map `ψ : V → V`: maps `p.2 ↦ p.1` for each `p ∈ shrinkPairs D`
and leaves all other vertices fixed. -/
private def shrinkMap {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃) (v : V) : V :=
  match (shrinkPairs D).find? (fun p => decide (p.2 = v)) with
  | some p => p.1
  | none => v

/-- Complete fiber and invariance properties of `shrinkMap D`. -/
private lemma shrinkMap_props {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃) :
    (∀ p ∈ shrinkPairs D, shrinkMap D p.1 = p.1 ∧ shrinkMap D p.2 = p.1) ∧
    (∀ v : V, (∀ p ∈ shrinkPairs D, p.2 ≠ v) → shrinkMap D v = v) ∧
    (∀ v ∈ V₁, shrinkMap D v = v) ∧
    (∀ v : V, (shrinkMap D v ∈ V₁) ↔ (v ∈ V₁)) ∧
    (∀ u v : V, shrinkMap D u = shrinkMap D v → u ≠ v →
      ∃ p ∈ shrinkPairs D, (u = p.1 ∧ v = p.2) ∨ (u = p.2 ∧ v = p.1)) := by
  have hsp := shrinkPairs_spec D
  have hpair_ne : ∀ {p₁ p₂ : V × V}, p₁ ∈ shrinkPairs D → p₂ ∈ shrinkPairs D → p₁ ≠ p₂ →
      p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2 := fun {p₁ p₂} h1 h2 hne => by
    rcases List.pairwise_iff_forall_sublist.mp hsp.2 with _
    -- Symmetric extraction from `Pairwise`:
    have hsym : ∀ {l : List (V × V)} {R : (V × V) → (V × V) → Prop},
        (∀ x y, R x y → R y x) → l.Pairwise R → ∀ x ∈ l, ∀ y ∈ l, x ≠ y → R x y := by
      intro l R hR hpw
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.pairwise_cons] at hpw
        intro x hx y hy hxy
        simp only [List.mem_cons] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact absurd rfl hxy
        · exact hpw.1 y hy
        · exact hR _ _ (hpw.1 x hx)
        · exact ih hpw.2 x hx y hy hxy
    exact hsym (fun _ _ h => ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩) hsp.2 p₁ h1 p₂ h2 hne
  have hfind_none : ∀ v : V, (∀ p ∈ shrinkPairs D, p.2 ≠ v) → shrinkMap D v = v := by
    intro v hall; dsimp only [shrinkMap]
    cases hf : (shrinkPairs D).find? (fun p => decide (p.2 = v)) with
    | none => rfl
    | some p =>
      have h1 := List.mem_of_find?_eq_some hf
      have h2 := List.find?_some hf; simp only [decide_eq_true_eq] at h2
      exact absurd h2 (hall p h1)
  have hfind_pair : ∀ p ∈ shrinkPairs D, shrinkMap D p.1 = p.1 ∧ shrinkMap D p.2 = p.1 := by
    intro p hp; constructor
    · refine hfind_none p.1 fun q hq heq => ?_
      by_cases hpq : q = p
      · subst hpq; exact (hsp.1 q hq).1 heq.symm
      · exact (hpair_ne hq hp hpq).2.2.1 heq
    · dsimp only [shrinkMap]
      cases hf : (shrinkPairs D).find? (fun q => decide (q.2 = p.2)) with
      | none =>
        exact absurd (decide_eq_true rfl) (List.find?_eq_none.mp hf p hp)
      | some q =>
        have hq := List.mem_of_find?_eq_some hf
        have h2 := List.find?_some hf; simp only [decide_eq_true_eq] at h2
        by_cases hqp : q = p
        · rw [hqp]
        · exact absurd h2 (hpair_ne hq hp hqp).2.2.2
  have hV1_fix : ∀ v ∈ V₁, shrinkMap D v = v := fun v hv =>
    hfind_none v fun p hp heq => (hsp.1 p hp).2.2.1 (heq ▸ hv)
  refine ⟨hfind_pair, hfind_none, hV1_fix, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ V₁
    · rw [hV1_fix v hv]
    · simp only [hv, iff_false]
      dsimp only [shrinkMap]
      cases hf : (shrinkPairs D).find? (fun p => decide (p.2 = v)) with
      | none => exact hv
      | some p => exact (hsp.1 p (List.mem_of_find?_eq_some hf)).2.1
  · intro u v heq huv
    dsimp only [shrinkMap] at heq
    cases hfu : (shrinkPairs D).find? (fun p => decide (p.2 = u)) with
    | none =>
      rw [hfu] at heq
      cases hfv : (shrinkPairs D).find? (fun p => decide (p.2 = v)) with
      | none => rw [hfv] at heq; exact absurd heq huv
      | some q =>
        rw [hfv] at heq
        have hq := List.mem_of_find?_eq_some hfv
        have hqv := List.find?_some hfv; simp only [decide_eq_true_eq] at hqv
        exact ⟨q, hq, Or.inl ⟨heq, hqv.symm⟩⟩
    | some p =>
      rw [hfu] at heq
      have hp := List.mem_of_find?_eq_some hfu
      have hpu := List.find?_some hfu; simp only [decide_eq_true_eq] at hpu
      cases hfv : (shrinkPairs D).find? (fun q => decide (q.2 = v)) with
      | none =>
        rw [hfv] at heq
        exact ⟨p, hp, Or.inr ⟨hpu.symm, heq.symm⟩⟩
      | some q =>
        rw [hfv] at heq
        have hq := List.mem_of_find?_eq_some hfv
        have hqv := List.find?_some hfv; simp only [decide_eq_true_eq] at hqv
        by_cases hpq : p = q
        · subst hpq; exact absurd (hpu.symm.trans hqv) huv
        · exact absurd heq (hpair_ne hp hq hpq).1

/-- The shrunk multigraph `R₁` on vertex set `V` and edge set `{e : E // e ∈ F₁}`. -/
private def graphR1 {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃) : Multigraph V {e : E // e ∈ F₁} where
  ends e := (G.ends e.1).map (shrinkMap D)

/-- `R₁` is loopless, has `Δ(R₁) ≤ 2`, and satisfies `Δ(R₁(W₁)) ≤ 1` on `W₁ = V₁ \ V₃`. -/
private lemma graphR1_props {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃) :
    let R₁ := graphR1 D
    let W₁ : Set V := {v | v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃}
    R₁.IsLoopless ∧ R₁.MaxDegreeLE 2 ∧
    (∀ v ∈ W₁, ∀ e₁ e₂ : {e : E // e ∈ F₁},
      v ∈ R₁.ends e₁ → (∀ w ∈ R₁.ends e₁, w ∈ W₁) →
      v ∈ R₁.ends e₂ → (∀ w ∈ R₁.ends e₂, w ∈ W₁) → e₁ = e₂) := by
  have hsp := shrinkPairs_spec D
  have hsm := shrinkMap_props D
  refine ⟨?_, ?_, ?_⟩
  · -- `R₁.IsLoopless`
    intro ⟨e, he⟩ hdiag
    induction hend : G.ends e using Sym2.ind with
    | _ u v =>
      have heq : shrinkMap D u = shrinkMap D v := by
        simpa [graphR1, hend] using hdiag
      have huv : u ≠ v := hloop.ne_of_ends hend
      obtain ⟨p, hp, hcase⟩ := hsm.2.2.2.2 u v heq huv
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hcross := V3_F12_cross D (hsp.1 p hp).2.2.2.1 (Finset.mem_union_left _ he)
          (hend ▸ Sym2.mem_mk_left _ _) hend
        exact (hsp.1 p hp).2.2.1 (hcross.mpr (hsp.1 p hp).2.1)
      · have hcross := V3_F12_cross D (hsp.1 p hp).2.2.2.2.1 (Finset.mem_union_left _ he)
          (hend ▸ Sym2.mem_mk_left _ _) hend
        exact (hsp.1 p hp).2.1 (hcross.mpr (hsp.1 p hp).2.2.1)
  · -- `R₁.MaxDegreeLE 2`
    intro v
    rw [(graphR1 D).degree_eq_card_filter v]
    have hmem_R1 : ∀ (e : {e : E // e ∈ F₁}),
        v ∈ (graphR1 D).ends e ↔ ∃ u ∈ G.ends e.1, shrinkMap D u = v := fun e => by
      simp [graphR1, Sym2.mem_map]
    by_cases hp1 : ∃ p ∈ shrinkPairs D, p.1 = v
    · obtain ⟨p, hp, rfl⟩ := hp1
      have hsub : (Finset.univ.filter fun e : {e : E // e ∈ F₁} => p.1 ∈ (graphR1 D).ends e) ⊆
          (Finset.univ.filter fun e : {e : E // e ∈ F₁} => p.1 ∈ G.ends e.1) ∪
          (Finset.univ.filter fun e : {e : E // e ∈ F₁} => p.2 ∈ G.ends e.1) := by
        intro e he
        obtain ⟨u, hue, hsu⟩ := (hmem_R1 e).mp (Finset.mem_filter.mp he).2
        by_cases hu1 : u = p.1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1 ▸ hue⟩)
        · have heq' : shrinkMap D u = shrinkMap D p.1 := hsu.trans (hsm.1 p hp).1.symm
          obtain ⟨q, hq, hcase⟩ := hsm.2.2.2.2 u p.1 heq' hu1
          have hqp : q = p := by
            by_contra hne
            have hpw : ∀ {l : List (V × V)} {R : (V × V) → (V × V) → Prop},
                (∀ x y, R x y → R y x) → l.Pairwise R → ∀ x ∈ l, ∀ y ∈ l, x ≠ y → R x y := by
              intro l R hR hpw; induction l with
              | nil => simp
              | cons a t ih =>
                rw [List.pairwise_cons] at hpw; intro x hx y hy hxy
                rcases List.mem_cons.mp hx with rfl | hx'
                · rcases List.mem_cons.mp hy with rfl | hy'
                  · exact absurd rfl hxy
                  · exact hpw.1 y hy'
                · rcases List.mem_cons.mp hy with rfl | hy'
                  · exact hR _ _ (hpw.1 x hx')
                  · exact ih hpw.2 x hx' y hy' hxy
            have hne_all := hpw (fun _ _ h => ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩) hsp.2 q hq p hp hne
            rcases hcase with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact hne_all.2.2.1 h2.symm
            · exact hne_all.1 h2.symm
          subst hqp
          rcases hcase with ⟨_, h2⟩ | ⟨rfl, _⟩
          · exact absurd h2 (hsp.1 q hq).1
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hue⟩)
      have hcard_eq : ∀ w : V, (Finset.univ.filter fun e : {e : E // e ∈ F₁} => w ∈ G.ends e.1).card = G.subDegree F₁ w := fun w => by
        rw [G.subDegree_eq_card_filter]
        refine Finset.card_bij (fun e _ => e.1)
          (fun e he => Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, rfl⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [hcard_eq p.1, hcard_eq p.2, (hsp.1 p hp).2.2.2.2.2.1, (hsp.1 p hp).2.2.2.2.2.2.1] at hle
      exact hle
    · by_cases hp2 : ∃ p ∈ shrinkPairs D, p.2 = v
      · obtain ⟨p, hp, rfl⟩ := hp2
        have hempty : (Finset.univ.filter fun e : {e : E // e ∈ F₁} => p.2 ∈ (graphR1 D).ends e) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro e he
          obtain ⟨u, _, hsu⟩ := (hmem_R1 e).mp (Finset.mem_filter.mp he).2
          have hu_ne : u ≠ p.2 := fun h => (hsp.1 p hp).1 ((hsm.1 p hp).2.symm.trans (h ▸ hsu))
          dsimp only [shrinkMap] at hsu
          cases hf : (shrinkPairs D).find? (fun q => decide (q.2 = u)) with
          | none =>
            rw [hf] at hsu; exact hu_ne hsu
          | some q =>
            rw [hf] at hsu
            have hq := List.mem_of_find?_eq_some hf
            by_cases hqp : q = p
            · subst hqp; exact (hsp.1 q hq).1 hsu
            · have hpw : ∀ {l : List (V × V)} {R : (V × V) → (V × V) → Prop},
                  (∀ x y, R x y → R y x) → l.Pairwise R → ∀ x ∈ l, ∀ y ∈ l, x ≠ y → R x y := by
                intro l R hR hpw; induction l with
                | nil => simp
                | cons a t ih =>
                  rw [List.pairwise_cons] at hpw; intro x hx y hy hxy
                  simp only [List.mem_cons] at hx hy
                  rcases hx with rfl | hx <;> rcases hy with rfl | hy
                  · exact absurd rfl hxy
                  · exact hpw.1 y hy
                  · exact hR _ _ (hpw.1 x hx)
                  · exact ih hpw.2 x hx y hy hxy
              exact (hpw (fun _ _ h => ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩) hsp.2 q hq p hp hqp).2.1 hsu
        rw [hempty, Finset.card_empty]; omega
      · push Not at hp1 hp2
        have hsub : (Finset.univ.filter fun e : {e : E // e ∈ F₁} => v ∈ (graphR1 D).ends e) ⊆
            Finset.univ.filter fun e : {e : E // e ∈ F₁} => v ∈ G.ends e.1 := by
          intro e he
          obtain ⟨u, hue, hsu⟩ := (hmem_R1 e).mp (Finset.mem_filter.mp he).2
          have huv : u = v := by
            by_contra hne
            have hfix : shrinkMap D v = v := hsm.2.1 v fun p hp => hp2 p hp
            obtain ⟨p, hp, hcase⟩ := hsm.2.2.2.2 u v (hsu.trans hfix.symm) hne
            rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact hp2 p hp rfl
            · exact hp1 p hp rfl
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv ▸ hue⟩
        have hcard_eq : (Finset.univ.filter fun e : {e : E // e ∈ F₁} => v ∈ G.ends e.1).card = G.subDegree F₁ v := by
          rw [G.subDegree_eq_card_filter]
          refine Finset.card_bij (fun e _ => e.1)
            (fun e he => Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, rfl⟩)
        exact (Finset.card_le_card hsub).trans (hcard_eq ▸ (D.deg_le2 v).1)
  · -- `Δ(R₁(W₁)) ≤ 1`
    intro v hv e₁ e₂ hv1 hw1 hv2 hw2
    have hpre_V1 : ∀ (e : {e : E // e ∈ F₁}), (∀ w ∈ (graphR1 D).ends e, w ∈ V₁) →
        ∀ w ∈ G.ends e.1, w ∈ V₁ := fun e hall w hw =>
      (hsm.2.2.2.1 w).mp (hall (shrinkMap D w) (by simp [graphR1, Sym2.mem_map]; exact ⟨w, hw, rfl⟩))
    have h1_V1 : ∀ w ∈ G.ends e₁.1, w ∈ V₁ := hpre_V1 e₁ (fun w hw => (hw1 w hw).1)
    have h2_V1 : ∀ w ∈ G.ends e₂.1, w ∈ V₁ := hpre_V1 e₂ (fun w hw => (hw2 w hw).1)
    have hv_in : ∀ (e : {e : E // e ∈ F₁}), (∀ w ∈ G.ends e.1, w ∈ V₁) →
        v ∈ (graphR1 D).ends e → v ∈ G.ends e.1 := fun e hall hve => by
      simp only [graphR1, Sym2.mem_map] at hve
      obtain ⟨u, hue, hsu⟩ := hve
      rw [hsm.2.2.1 u (hall u hue)] at hsu
      exact hsu ▸ hue
    exact Subtype.ext (D.int_deg1_F1 v hv.1 e₁.1 e₁.2 e₂.1 e₂.2 (hv_in e₁ h1_V1 hv1) h1_V1 (hv_in e₂ h2_V1 hv2) h2_V1)

/-! ### 3. Stage 2: Auxiliary graph `S₁`, `K₄`-components, and `(R₁, W₁)`-good coloring -/

/-- In a loopless multigraph `H` with `Δ(H) ≤ 2` and `Δ(H(W₁)) ≤ 1`, a `[W₁, W₁ᶜ]`-path is
uniquely determined by its starting vertex. -/
private lemma cutPath_unique_of_start {V' E' : Type*} [Fintype V'] [Fintype E']
    [DecidableEq V'] [DecidableEq E']
    (H : Multigraph V' E') (hloop : H.IsLoopless) (hdeg2 : H.MaxDegreeLE 2)
    (W₁ : Set V')
    (hW1 : ∀ v ∈ W₁, ∀ e₁ e₂ : E',
      v ∈ H.ends e₁ → (∀ w ∈ H.ends e₁, w ∈ W₁) →
      v ∈ H.ends e₂ → (∀ w ∈ H.ends e₂, w ∈ W₁) → e₁ = e₂)
    {xs ys : List V'} (hxs : H.IsCutPath W₁ xs) (hys : H.IsCutPath W₁ ys)
    (h0 : xs[0]'(by have := hxs.len_ge; omega) = ys[0]'(by have := hys.len_ge; omega)) :
    xs = ys := by
  have hmemW_0 : xs[0]'(by have := hxs.len_ge; omega) ∈ W₁ := by
    by_contra h; have := (hxs.mem_iff 0 (by have := hxs.len_ge; omega)).mp h; omega
  have hmemW_1x : xs[1]'(by have := hxs.len_ge; omega) ∈ W₁ := by
    by_contra h; have := (hxs.mem_iff 1 (by have := hxs.len_ge; omega)).mp h; omega
  have hmemW_1y : ys[1]'(by have := hys.len_ge; omega) ∈ W₁ := by
    by_contra h; have := (hys.mem_iff 1 (by have := hys.len_ge; omega)).mp h; omega
  have hget : ∀ (k : ℕ) (hkx : k < xs.length) (hky : k < ys.length), xs[k]'hkx = ys[k]'hky := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkx hky
      match k with
      | 0 => exact h0
      | 1 =>
        obtain ⟨e₁, he₁⟩ := hxs.adj 0 (by have := hxs.len_ge; omega)
        obtain ⟨e₂, he₂⟩ := hys.adj 0 (by have := hys.len_ge; omega)
        rw [← h0] at he₂
        have heq : e₁ = e₂ := hW1 _ hmemW_0 e₁ e₂
          (he₁ ▸ Sym2.mem_mk_left _ _)
          (fun w hw => by rw [he₁, Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact hmemW_0; exact hmemW_1x)
          (he₂ ▸ Sym2.mem_mk_left _ _)
          (fun w hw => by rw [he₂, Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact hmemW_0; exact hmemW_1y)
        have hsym := he₁.symm.trans (heq ▸ he₂)
        rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨_, h2⟩
        · exact h
        · exact absurd (by rw [he₁, h2]; exact Sym2.mk_isDiag_iff.mpr rfl) (hloop e₁)
      | m + 2 =>
        have hm0 : xs[m]'(by omega) = ys[m]'(by omega) := ih m (by omega) (by omega) (by omega)
        have hm1 : xs[m + 1]'(by omega) = ys[m + 1]'(by omega) := ih (m + 1) (by omega) (by omega) (by omega)
        obtain ⟨ep, hep⟩ := hxs.adj m (by omega)
        obtain ⟨ea, hea⟩ := hxs.adj (m + 1) (by omega)
        obtain ⟨eb, heb⟩ := hys.adj (m + 1) (by omega)
        rw [← hm1] at heb
        have hne_ap : xs[m + 2]'hkx ≠ xs[m]'(by omega) := fun h => by
          have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hxs.nodup
            (a₁ := ⟨m + 2, hkx⟩) (a₂ := ⟨m, by omega⟩) h); dsimp at this; omega
        have hne_bp : ys[m + 2]'hky ≠ ys[m]'(by omega) := fun h => by
          have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hys.nodup
            (a₁ := ⟨m + 2, hky⟩) (a₂ := ⟨m, by omega⟩) h); dsimp at this; omega
        have hea_ne : ea ≠ ep := fun h => by
          have hsym := hea.symm.trans (h ▸ hep)
          rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hloop ep (by rw [hep, h1]; exact Sym2.mk_isDiag_iff.mpr rfl)
          · exact hne_ap h2
        have heb_ne : eb ≠ ep := fun h => by
          have hsym := heb.symm.trans (h ▸ hep)
          rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hloop ep (by rw [hep, h1]; exact Sym2.mk_isDiag_iff.mpr rfl)
          · exact hne_bp (h2.trans hm0)
        have hea_eq_eb : ea = eb := by
          by_contra hne_ab
          have hsub : ({ep, ea, eb} : Finset E') ⊆ Finset.univ.filter fun e => xs[m + 1]'(by omega) ∈ H.ends e := by
            intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hep ▸ Sym2.mem_mk_right _ _⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hea ▸ Sym2.mem_mk_left _ _⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heb ▸ Sym2.mem_mk_left _ _⟩
          have h3 : ({ep, ea, eb} : Finset E').card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hea_ne.symm, heb_ne.symm]), Finset.card_pair hne_ab]
          have h2 := hdeg2 (xs[m + 1]'(by omega))
          rw [H.degree_eq_card_filter] at h2
          have := (Finset.card_le_card hsub).trans h2
          omega
        have hsym := hea.symm.trans (hea_eq_eb ▸ heb)
        rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨_, h2⟩
        · exact h
        · exact absurd (by rw [hea, h2]; exact Sym2.mk_isDiag_iff.mpr rfl) (hloop ea)
  have hlen : xs.length = ys.length := by
    by_contra hne
    have hlo_x := hxs.len_odd; have hlo_y := hys.len_odd
    have hge_x := hxs.len_ge; have hge_y := hys.len_ge
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have heq := hget (xs.length - 1) (by omega) (by omega)
      have h1 : xs[xs.length - 1]'(by omega) ∈ W₁ := by
        by_contra h; have := (hxs.mem_iff (xs.length - 1) (by omega)).mp h; omega
      have h2 : ys[xs.length - 1]'(by omega) ∉ W₁ :=
        (hys.mem_iff (xs.length - 1) (by omega)).mpr ⟨by omega, by omega, by omega⟩
      exact h2 (heq ▸ h1)
    · have heq := hget (ys.length - 1) (by omega) (by omega)
      have h1 : ys[ys.length - 1]'(by omega) ∈ W₁ := by
        by_contra h; have := (hys.mem_iff (ys.length - 1) (by omega)).mp h; omega
      have h2 : xs[ys.length - 1]'(by omega) ∉ W₁ :=
        (hxs.mem_iff (ys.length - 1) (by omega)).mpr ⟨by omega, by omega, by omega⟩
      exact h2 (heq.symm ▸ h1)
  exact List.ext_getElem hlen fun i hi1 hi2 => hget i hi1 hi2

/-- Reachability in `R₁` implies reachability in `G \ π` (since every edge of `F₁` is outside `π`
and every shrunk pair `(p.1, p.2)` lies in the same connected component of `G \ π`). -/
private lemma R1_adj_reachable_G_np {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃) {a b : V}
    (hadj : (graphR1 D).Adj a b) :
    ((G.restrictEdges (Finset.univ \ π)).toSimpleGraph (fun e => hloop e.1)).Reachable a b := by
  let G_np := (G.restrictEdges (Finset.univ \ π)).toSimpleGraph (fun e => hloop e.1)
  have hsp := shrinkPairs_spec D
  have hsm := shrinkMap_props D
  have hreach_shrink : ∀ u : V, G_np.Reachable u (shrinkMap D u) := fun u => by
    by_cases heq : shrinkMap D u = u
    · rw [heq]
    · obtain ⟨p, hp, hcase⟩ := hsm.2.2.2.2 u (shrinkMap D u) (by
        have h1 := hsm.1; dsimp only [shrinkMap]
        cases hf : (shrinkPairs D).find? (fun p => decide (p.2 = u)) with
        | none => simp [shrinkMap, hf] at heq
        | some p => exact (h1 p (List.mem_of_find?_eq_some hf)).1.symm) (Ne.symm heq)
      rcases hcase with ⟨rfl, _⟩ | ⟨rfl, h2⟩
      · rw [(hsm.1 p hp).1]
      · rw [h2]; exact (hsp.1 p hp).2.2.2.2.2.2.2.2.symm
  obtain ⟨e, he⟩ := hadj
  induction hend : G.ends e.1 using Sym2.ind with
  | _ u v =>
    have he_npi : e.1 ∉ π := fun hpi =>
      Finset.disjoint_left.mp D.disj_pi hpi (Finset.mem_union_left _ (Finset.mem_union_left _ e.2))
    have huv_np : G_np.Adj u v := ⟨⟨e.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he_npi⟩⟩, hend⟩
    have hsym : s(shrinkMap D u, shrinkMap D v) = s(a, b) := by
      simpa [graphR1, hend] using he
    rcases Sym2.eq_iff.mp hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [← ha, ← hb]; exact (hreach_shrink u).symm.trans (huv_np.reachable.trans (hreach_shrink v))
    · rw [← ha, ← hb]; exact (hreach_shrink v).symm.trans (huv_np.symm.reachable.trans (hreach_shrink u))

/-- Auxiliary contradiction for Case 3 of Stage 2 when both cut-paths of a `K₄`-component have
length `5`: lifts the two `R₁`-common neighbors to a special `0`-bad `4`-cycle in `G`,
contradicting `D.zeroBad_not_special`. -/
private lemma stage2_k4_len5_false {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃)
    {u₁ u₂ u₃ u₄ : {v : V // v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃}}
    {f₁₂ f₂₃ f₃₄ f₄₁ : E} {P₁ P₂ : List V}
    (hnd_val : [u₁.1, u₂.1, u₃.1, u₄.1].Nodup)
    (hu13 : u₁ ≠ u₃) (hu24 : u₂ ≠ u₄)
    (hf12 : G.ends f₁₂ = s(u₁.1, u₂.1)) (hf23 : G.ends f₂₃ = s(u₂.1, u₃.1))
    (hf34 : G.ends f₃₄ = s(u₃.1, u₄.1)) (hf41 : G.ends f₄₁ = s(u₄.1, u₁.1))
    (hf12_1 : f₁₂ ∈ F₁) (hf34_1 : f₃₄ ∈ F₁)
    (h23_npi : f₂₃ ∉ π) (h41_npi : f₄₁ ∉ π)
    (hP1 : (graphR1 D).IsCutPath {v | v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃} P₁)
    (hP2 : (graphR1 D).IsCutPath {v | v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃} P₂)
    (hP1_0 : P₁[0]'(by have := hP1.len_ge; omega) = u₁.1)
    (hP1_last : P₁[P₁.length - 1]'(by have := hP1.len_ge; omega) = u₃.1)
    (hP2_0 : P₂[0]'(by have := hP2.len_ge; omega) = u₂.1)
    (hP2_last : P₂[P₂.length - 1]'(by have := hP2.len_ge; omega) = u₄.1)
    (hP1_len5 : P₁.length = 5) (hP2_len5 : P₂.length = 5) : False := by
  classical
  let R₁ := graphR1 D
  let W₁ : Set V := {v | v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃}
  have hR1 := graphR1_props D
  have hR1_loop : R₁.IsLoopless := hR1.1
  have hR1_W1 := hR1.2.2
  have hsm := shrinkMap_props D
  have hsp := shrinkPairs_spec D
  have hf12_npi : f₁₂ ∉ π := fun h => Finset.disjoint_left.mp D.disj_pi h (Finset.mem_union_left _ (Finset.mem_union_left _ hf12_1))
  have hf34_npi : f₃₄ ∉ π := fun h => Finset.disjoint_left.mp D.disj_pi h (Finset.mem_union_left _ (Finset.mem_union_left _ hf34_1))
  have hf12_nF3 : f₁₂ ∉ F₃ := fun h => u₁.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁₂, h, hf12 ▸ Sym2.mem_mk_left _ _⟩)
  have hside_u : ∀ v ∈ [u₁.1, u₂.1, u₃.1, u₄.1], v ∈ V₁ := fun v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact u₁.2.1
    · exact u₂.2.1
    · exact u₃.2.1
    · exact u₄.2.1
  have hR1_W1_uniq : ∀ (a b : W₁) (f : E), f ∈ F₁ → G.ends f = s(a.1, b.1) →
      ∀ z ∈ W₁, R₁.Adj a.1 z → z = b.1 := by
    intro a b f hf hfab z hz ⟨e, he⟩
    have hf_R1 : R₁.ends ⟨f, hf⟩ = s(a.1, b.1) := by
      simp [R₁, graphR1, hfab, hsm.2.2.1 a.1 a.2.1, hsm.2.2.1 b.1 b.2.1]
    have heq : e = ⟨f, hf⟩ := hR1_W1 a.1 a.2 e ⟨f, hf⟩
      (he ▸ Sym2.mem_mk_left _ _)
      (fun w hw => by rw [he, Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact a.2; exact hz)
      (hf_R1 ▸ Sym2.mem_mk_left _ _)
      (fun w hw => by rw [hf_R1, Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact a.2; exact b.2)
    rcases Sym2.eq_iff.mp (he.symm.trans (heq ▸ hf_R1)) with ⟨_, h⟩ | ⟨_, h2⟩
    · exact h
    · exact absurd (by rw [he, h2]; exact Sym2.mk_isDiag_iff.mpr rfl) (hR1_loop e)
  have hP1_1W : P₁[1]'(by omega) ∈ W₁ := by by_contra h; have := (hP1.mem_iff 1 (by omega)).mp h; omega
  have hP1_3W : P₁[3]'(by omega) ∈ W₁ := by by_contra h; have := (hP1.mem_iff 3 (by omega)).mp h; omega
  have hP2_1W : P₂[1]'(by omega) ∈ W₁ := by by_contra h; have := (hP2.mem_iff 1 (by omega)).mp h; omega
  have hP2_3W : P₂[3]'(by omega) ∈ W₁ := by by_contra h; have := (hP2.mem_iff 3 (by omega)).mp h; omega
  have hP1_1 : P₁[1]'(by omega) = u₂.1 := hR1_W1_uniq u₁ u₂ f₁₂ hf12_1 hf12 _ hP1_1W (hP1_0 ▸ hP1.adj 0 (by omega))
  have hP1_3 : P₁[3]'(by omega) = u₄.1 := hR1_W1_uniq u₃ u₄ f₃₄ hf34_1 hf34 _ hP1_3W (by
    have h4 := hP1.adj 3 (by omega)
    have h4eq : P₁[4]'(by omega) = u₃.1 := by simpa [hP1_len5] using hP1_last
    rw [h4eq] at h4; obtain ⟨e, he⟩ := h4; exact ⟨e, he.trans Sym2.eq_swap⟩)
  have hP2_1 : P₂[1]'(by omega) = u₁.1 := hR1_W1_uniq u₂ u₁ f₁₂ hf12_1 (hf12.trans Sym2.eq_swap) _ hP2_1W (hP2_0 ▸ hP2.adj 0 (by omega))
  have hP2_3 : P₂[3]'(by omega) = u₃.1 := hR1_W1_uniq u₄ u₃ f₃₄ hf34_1 (hf34.trans Sym2.eq_swap) _ hP2_3W (by
    have h4 := hP2.adj 3 (by omega)
    have h4eq : P₂[4]'(by omega) = u₄.1 := by simpa [hP2_len5] using hP2_last
    rw [h4eq] at h4; obtain ⟨e, he⟩ := h4; exact ⟨e, he.trans Sym2.eq_swap⟩)
  have hdeg2_u : ∀ (a b c : W₁) (e₁ e₂ : E), b ≠ c → e₁ ∉ π → e₂ ∉ π →
      G.ends e₁ = s(a.1, b.1) → G.ends e₂ = s(a.1, c.1) →
      (Finset.univ.filter fun f : E => f ∉ π ∧ a.1 ∈ G.ends f ∧ ∀ w ∈ G.ends f, w ∈ V₁).card = 2 := by
    intro a b c e₁ e₂ hbc hn1 hn2 h1 h2
    have hne12 : e₁ ≠ e₂ := fun h => by
      rcases Sym2.eq_iff.mp (h1.symm.trans (h ▸ h2)) with ⟨_, h'⟩ | ⟨_, h2'⟩
      · exact hbc (Subtype.ext h')
      · exact hloop e₁ (by rw [h1, h2']; exact Sym2.mk_isDiag_iff.mpr rfl)
    have hle := (Finset.card_le_card (show (Finset.univ.filter fun f : E => f ∉ π ∧ a.1 ∈ G.ends f ∧ ∀ w ∈ G.ends f, w ∈ V₁) ⊆
        Finset.univ.filter fun f : E => a.1 ∈ G.ends f ∧ ∀ w ∈ G.ends f, w ∈ V₁ by
          intro f hf; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2.2⟩)).trans (D.opt.deg1 a.1 a.2.1)
    have hge : ({e₁, e₂} : Finset E) ⊆ Finset.univ.filter fun f : E => f ∉ π ∧ a.1 ∈ G.ends f ∧ ∀ w ∈ G.ends f, w ∈ V₁ := by
      intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn1, h1 ▸ Sym2.mem_mk_left _ _, fun w hw => ?_⟩
        rw [h1, Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact a.2.1; exact b.2.1
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn2, h2 ▸ Sym2.mem_mk_left _ _, fun w hw => ?_⟩
        rw [h2, Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact a.2.1; exact c.2.1
    have := (Finset.card_pair hne12) ▸ Finset.card_le_card hge; omega
  have hd2_u1 := hdeg2_u u₁ u₂ u₄ f₁₂ f₄₁ hu24 hf12_npi h41_npi hf12 (hf41.trans Sym2.eq_swap)
  have hd2_u2 := hdeg2_u u₂ u₁ u₃ f₁₂ f₂₃ hu13 hf12_npi h23_npi (hf12.trans Sym2.eq_swap) hf23
  have hd2_u3 := hdeg2_u u₃ u₂ u₄ f₂₃ f₃₄ hu24 h23_npi hf34_npi (hf23.trans Sym2.eq_swap) hf34
  have hd2_u4 := hdeg2_u u₄ u₃ u₁ f₃₄ f₄₁ hu13.symm hf34_npi h41_npi (hf34.trans Sym2.eq_swap) hf41
  have lift_common : ∀ (a b : W₁) (z : V) (ea eb : {e : E // e ∈ F₁}),
      z ∉ W₁ → R₁.ends ea = s(a.1, z) → R₁.ends eb = s(b.1, z) →
      (Finset.univ.filter fun f : E => f ∉ π ∧ a.1 ∈ G.ends f ∧ ∀ w ∈ G.ends f, w ∈ V₁).card = 2 →
      (Finset.univ.filter fun f : E => f ∉ π ∧ b.1 ∈ G.ends f ∧ ∀ w ∈ G.ends f, w ∈ V₁).card = 2 →
      ∃ z' : V, z' ∉ V₁ ∧ G.ends ea.1 = s(z', a.1) ∧ G.ends eb.1 = s(z', b.1) := by
    intro a b z ea eb hz_nW hea heb hda hdb
    have lift1 : ∀ (u : W₁) (e : {e : E // e ∈ F₁}), R₁.ends e = s(u.1, z) →
        ∃ z' : V, z' ∉ V₁ ∧ shrinkMap D z' = z ∧ G.ends e.1 = s(z', u.1) := by
      intro u e he
      induction hg : G.ends e.1 using Sym2.ind with
      | _ x₁ x₂ =>
        have hsym : s(shrinkMap D x₁, shrinkMap D x₂) = s(u.1, z) := by simpa [R₁, graphR1, hg] using he
        have hnot_V1 : ∀ w : V, shrinkMap D w = z → w ∉ V₁ := fun w hw hw1 => by
          rw [hsm.2.2.1 w hw1] at hw; subst hw
          have hw3 : w ∈ setV3 (G := G) F₃ := by by_contra hn3; exact hz_nW ⟨hw1, hn3⟩
          rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hu1 : x₁ ∈ V₁ := (hsm.2.2.2.1 x₁).mp (h1 ▸ u.2.1)
            have hw2 : x₂ = w := by rw [← hsm.2.2.1 x₂ ((hsm.2.2.2.1 x₂).mp (h2 ▸ hw1))]; exact h2
            have hcr := V3_F12_cross D (hw2 ▸ hw3) (Finset.mem_union_left _ e.2)
              (hg ▸ Sym2.mem_mk_right _ _) (hg.trans Sym2.eq_swap)
            exact hcr.mp hu1 (hw2 ▸ hw1)
          · have hu2 : x₂ ∈ V₁ := (hsm.2.2.2.1 x₂).mp (h2 ▸ u.2.1)
            have hw1' : x₁ = w := by rw [← hsm.2.2.1 x₁ ((hsm.2.2.2.1 x₁).mp (h1 ▸ hw1))]; exact h1
            have hcr := V3_F12_cross D (hw1' ▸ hw3) (Finset.mem_union_left _ e.2)
              (hg ▸ Sym2.mem_mk_left _ _) hg
            exact hcr.mp hu2 (hw1' ▸ hw1)
        rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hx1 : x₁ = u.1 := by rw [← hsm.2.2.1 x₁ ((hsm.2.2.2.1 x₁).mp (h1 ▸ u.2.1))]; exact h1
          exact ⟨x₂, hnot_V1 x₂ h2, h2, by rw [hx1]; exact Sym2.eq_swap⟩
        · have hx2 : x₂ = u.1 := by rw [← hsm.2.2.1 x₂ ((hsm.2.2.2.1 x₂).mp (h2 ▸ u.2.1))]; exact h2
          exact ⟨x₁, hnot_V1 x₁ h1, h1, by rw [hx2]⟩
    obtain ⟨za, hza_nV, hza_s, hza_e⟩ := lift1 a ea hea
    obtain ⟨zb, hzb_nV, hzb_s, hzb_e⟩ := lift1 b eb heb
    have hza_eq_zb : za = zb := by
      by_contra hne
      obtain ⟨p, hp, hcase⟩ := hsm.2.2.2.2 za zb (hza_s.trans hzb_s.symm) hne
      have hea_npi : ea.1 ∉ π := fun h => Finset.disjoint_left.mp D.disj_pi h (Finset.mem_union_left _ (Finset.mem_union_left _ ea.2))
      have heb_npi : eb.1 ∉ π := fun h => Finset.disjoint_left.mp D.disj_pi h (Finset.mem_union_left _ (Finset.mem_union_left _ eb.2))
      rcases hcase with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact D.opt.no_deg2_cross eb.1 heb_npi b.1 p.2 (hzb_e.trans Sym2.eq_swap) b.2.1 hzb_nV ⟨hdb, (hsp.1 p hp).2.2.2.2.2.2.2.1⟩
      · exact D.opt.no_deg2_cross ea.1 hea_npi a.1 p.2 (hza_e.trans Sym2.eq_swap) a.2.1 hza_nV ⟨hda, (hsp.1 p hp).2.2.2.2.2.2.2.1⟩
    exact ⟨za, hza_nV, hza_e, hza_eq_zb ▸ hzb_e⟩
  obtain ⟨ey₂, hey2⟩ := hP1.adj 1 (by omega)
  obtain ⟨ey₄, hey4⟩ := hP1.adj 2 (by omega)
  obtain ⟨ex₁, hex1⟩ := hP2.adj 1 (by omega)
  obtain ⟨ex₃, hex3⟩ := hP2.adj 2 (by omega)
  rw [hP1_1] at hey2; rw [hP1_3] at hey4
  rw [hP2_1] at hex1; rw [hP2_3] at hex3
  have hy_nW : P₁[2]'(by omega) ∉ W₁ := (hP1.mem_iff 2 (by omega)).mpr ⟨by omega, by omega, by omega⟩
  have hx_nW : P₂[2]'(by omega) ∉ W₁ := (hP2.mem_iff 2 (by omega)).mpr ⟨by omega, by omega, by omega⟩
  obtain ⟨y', hy'_nV, hey2_G, hey4_G⟩ := lift_common u₂ u₄ (P₁[2]'(by omega)) ey₂ ey₄ hy_nW hey2 (hey4.trans Sym2.eq_swap) hd2_u2 hd2_u4
  obtain ⟨x', hx'_nV, hex1_G, hex3_G⟩ := lift_common u₁ u₃ (P₂[2]'(by omega)) ex₁ ex₃ hx_nW hex1 (hex3.trans Sym2.eq_swap) hd2_u1 hd2_u3
  have hside_t : ∀ v ∈ [u₁.1, u₂.1, u₃.1, u₄.1], (v ∈ V₁) ↔ true = true := fun v hv => by
    simp only [iff_true]; exact hside_u v hv
  exact D.zeroBad_not_special true u₁.1 u₂.1 u₃.1 u₄.1 f₁₂ f₂₃ f₃₄ f₄₁ hnd_val hside_t
    hf12_npi h23_npi hf34_npi h41_npi hf12 hf23 hf34 hf41 hf12_nF3
    ⟨x', y', ex₁.1, ex₃.1, ey₂.1, ey₄.1,
     fun h => hx'_nV (hside_u x' h), fun h => hy'_nV (hside_u y' h),
     hex1_G, hex3_G, hey2_G, hey4_G, ⟨ex₁.2, ex₃.2, ey₂.2, ey₄.2⟩⟩

open Classical in
/-- Auxiliary coloring for Case 3 of Stage 2 when one of the two cut-paths `P` of a `K₄`-component
has length `≥ 7`: assigns the Brooks color `φ(P[3])` to the `M`-diagonal `{a, b}` and the other
two colors to `{d₁, d₂}`. -/
private lemma stage2_k4_mk_diag_col {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃)
    {GW₁ M : SimpleGraph {v : V // v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃}}
    {W₁_good : Set {v : V // v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃}}
    (φ : W₁_good → Fin 3)
    (hM_iff : ∀ u w, M.Adj u w ↔ ∃ xs : List V, ∃ hxs : (graphR1 D).IsCutPath {v | v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃} xs,
      xs[0]'(by have := hxs.len_ge; omega) = u.1 ∧
      xs[xs.length - 1]'(by have := hxs.len_ge; omega) = w.1)
    (hnot_good_Mdeg1 : ∀ u, u ∉ W₁_good → M.degree u = 1)
    {s : Finset {v : V // v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃}}
    (hdeg_s : ∀ u ∈ s, GW₁.degree u = 2 ∧ M.degree u = 1 ∧
      Disjoint (GW₁.neighborFinset u) (M.neighborFinset u) ∧
      GW₁.neighborFinset u ∪ M.neighborFinset u = s.erase u)
    {a b d₁ d₂ : {v : V // v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃}}
    {P : List V} (hP : (graphR1 D).IsCutPath {v | v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃} P)
    (hnd_d : [a, d₁, b, d₂].Nodup) (hs_d : s = {a, d₁, b, d₂})
    (hMab : M.Adj a b) (hMd12 : M.Adj d₁ d₂)
    (hP0 : P[0]'(by have := hP.len_ge; omega) = a.1)
    (hPlast : P[P.length - 1]'(by have := hP.len_ge; omega) = b.1)
    (hlen7 : 7 ≤ P.length) :
    ∃ f_s : {v : V // v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃} → Fin 3,
      (∀ x ∈ s, ∀ y ∈ s, GW₁.Adj x y → f_s x ≠ f_s y) ∧
      (∀ (xs : List V) (hxs : (graphR1 D).IsCutPath {v | v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃} xs)
          (h0W : xs[0]'(by have := hxs.len_ge; omega) ∈ {v | v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃})
          (hrW : xs[xs.length - 1]'(by have := hxs.len_ge; omega) ∈ {v | v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃}),
        ⟨xs[0]'(by have := hxs.len_ge; omega), h0W⟩ ∈ s →
        f_s ⟨xs[0]'(by have := hxs.len_ge; omega), h0W⟩ ≠
          f_s ⟨xs[xs.length - 1]'(by have := hxs.len_ge; omega), hrW⟩ ∨
        ∃ (j : ℕ) (hj : j < xs.length), 3 ≤ j ∧ j + 3 ≤ xs.length - 1 ∧ j % 2 = 1 ∧
          ∃ (hjW : xs[j]'hj ∈ {v | v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃}) (hjG : ⟨xs[j]'hj, hjW⟩ ∈ W₁_good),
            φ ⟨⟨xs[j]'hj, hjW⟩, hjG⟩ = f_s ⟨xs[0]'(by have := hxs.len_ge; omega), h0W⟩) := by
  classical
  let R₁ := graphR1 D
  let W₁ : Set V := {v | v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃}
  have hR1 := graphR1_props D
  have hR1_loop : R₁.IsLoopless := hR1.1
  have hR1_deg2 : R₁.MaxDegreeLE 2 := hR1.2.1
  have hR1_W1 := hR1.2.2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_d
  have hx3W : P[3]'(by omega) ∈ W₁ := by
    by_contra h; have := (hP.mem_iff 3 (by omega)).mp h; omega
  have hx2_nW : P[2]'(by omega) ∉ W₁ := (hP.mem_iff 2 (by omega)).mpr ⟨by omega, by omega, by omega⟩
  have hx4_nW : P[4]'(by omega) ∉ W₁ := (hP.mem_iff 4 (by omega)).mpr ⟨by omega, by omega, by omega⟩
  have hx3G : ⟨P[3]'(by omega), hx3W⟩ ∈ W₁_good := by
    by_contra hng
    have hdm_s' : M.degree ⟨P[3]'(by omega), hx3W⟩ = 1 := hnot_good_Mdeg1 _ hng
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [M.card_neighborFinset_eq_degree, hdm_s']; omega)
    obtain ⟨ys, hys, hy0, _⟩ := (hM_iff _ w).mp ((M.mem_neighborFinset _ w).mp hw)
    obtain ⟨ew, hew⟩ := hys.adj 0 (by have := hys.len_ge; omega)
    have hy1W : ys[1]'(by have := hys.len_ge; omega) ∈ W₁ := by
      by_contra h; have := (hys.mem_iff 1 (by have := hys.len_ge; omega)).mp h; omega
    obtain ⟨e2, he2⟩ := hP.adj 2 (by omega)
    obtain ⟨e4, he4⟩ := hP.adj 3 (by omega)
    have hne24 : e2 ≠ e4 := fun h => by
      rcases Sym2.eq_iff.mp (he2.symm.trans (h ▸ he4)) with ⟨h1, _⟩ | ⟨h1, _⟩
      · have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hP.nodup (a₁ := ⟨2, by omega⟩) (a₂ := ⟨3, by omega⟩) h1); dsimp at this; omega
      · have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hP.nodup (a₁ := ⟨2, by omega⟩) (a₂ := ⟨4, by omega⟩) h1); dsimp at this; omega
    have hnew2 : ew ≠ e2 := fun h => by
      have hmem : P[2]'(by omega) ∈ R₁.ends ew := h ▸ he2 ▸ Sym2.mem_mk_left _ _
      rw [hew, hy0, Sym2.mem_iff] at hmem
      rcases hmem with h1 | h1
      · exact hx2_nW (h1 ▸ hx3W)
      · exact hx2_nW (h1 ▸ hy1W)
    have hnew4 : ew ≠ e4 := fun h => by
      have hmem : P[4]'(by omega) ∈ R₁.ends ew := h ▸ he4 ▸ Sym2.mem_mk_right _ _
      rw [hew, hy0, Sym2.mem_iff] at hmem
      rcases hmem with h1 | h1
      · exact hx4_nW (h1 ▸ hx3W)
      · exact hx4_nW (h1 ▸ hy1W)
    have hsub : ({ew, e2, e4} : Finset {e : E // e ∈ F₁}) ⊆ Finset.univ.filter fun e => P[3]'(by omega) ∈ R₁.ends e := by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hew ▸ hy0 ▸ Sym2.mem_mk_left _ _⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2 ▸ Sym2.mem_mk_right _ _⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he4 ▸ Sym2.mem_mk_left _ _⟩
    have h3 : ({ew, e2, e4} : Finset {e : E // e ∈ F₁}).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hnew2, hnew4]), Finset.card_pair hne24]
    have h2 := hR1_deg2 (P[3]'(by omega))
    rw [R₁.degree_eq_card_filter] at h2
    have := (Finset.card_le_card hsub).trans h2; omega
  let c : Fin 3 := φ ⟨⟨P[3]'(by omega), hx3W⟩, hx3G⟩
  let c₁ : Fin 3 := ⟨(c.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
  let c₂ : Fin 3 := ⟨(c.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
  have hc_ne1 : c ≠ c₁ := fun h => by have := congrArg Fin.val h; dsimp [c₁] at this; omega
  have hc_ne2 : c ≠ c₂ := fun h => by have := congrArg Fin.val h; dsimp [c₂] at this; omega
  have hc1_ne2 : c₁ ≠ c₂ := fun h => by have := congrArg Fin.val h; dsimp [c₁, c₂] at this; omega
  let f_s : W₁ → Fin 3 := fun x =>
    if x = a ∨ x = b then c else if x = d₁ then c₁ else c₂
  refine ⟨f_s, ?_, ?_⟩
  · intro x hx y hy hxy
    have hM_noG : ∀ u w : W₁, u ∈ s → M.Adj u w → ¬ GW₁.Adj u w := fun u w hu hM hG =>
      Finset.disjoint_left.mp (hdeg_s u hu).2.2.1
        ((GW₁.mem_neighborFinset u w).mpr hG) ((M.mem_neighborFinset u w).mpr hM)
    rw [hs_d] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hxy.ne | exact absurd hxy (hM_noG _ _ (hs_d ▸ by simp) hMab) |
        exact absurd hxy (hM_noG _ _ (hs_d ▸ by simp) hMab.symm) |
        exact absurd hxy (hM_noG _ _ (hs_d ▸ by simp) hMd12) |
        exact absurd hxy (hM_noG _ _ (hs_d ▸ by simp) hMd12.symm) |
        (simp only [f_s, hnd_d.1.2.1, hnd_d.2.1.1,
          Ne.symm hnd_d.1.1, Ne.symm hnd_d.1.2.1, Ne.symm hnd_d.1.2.2,
          Ne.symm hnd_d.2.1.2, Ne.symm hnd_d.2.2.1,
          or_self, true_or, or_true, ↓reduceIte];
         first | exact hc_ne1 | exact hc_ne1.symm | exact hc_ne2 | exact hc_ne2.symm)
  · intro xs hxs h0W hrW h0s
    have hMxs : M.Adj ⟨xs[0]'(by have := hxs.len_ge; omega), h0W⟩ ⟨xs[xs.length - 1]'(by have := hxs.len_ge; omega), hrW⟩ :=
      (hM_iff _ _).mpr ⟨xs, hxs, rfl, rfl⟩
    have hM_uniq : ∀ u w₁ w₂ : W₁, u ∈ s → M.Adj u w₁ → M.Adj u w₂ → w₁ = w₂ := fun u w₁ w₂ hu h1 h2 =>
      Finset.card_le_one.mp (by rw [M.card_neighborFinset_eq_degree]; exact (hdeg_s u hu).2.1.le)
        w₁ ((M.mem_neighborFinset u w₁).mpr h1) w₂ ((M.mem_neighborFinset u w₂).mpr h2)
    rw [hs_d] at h0s; simp only [Finset.mem_insert, Finset.mem_singleton] at h0s
    rcases h0s with h0eq | h0eq | h0eq | h0eq
    · have hxs_eq : xs = P := cutPath_unique_of_start R₁ hR1_loop hR1_deg2 W₁ hR1_W1 hxs hP
        ((congrArg Subtype.val h0eq).trans hP0.symm)
      have hxs_len : xs.length = P.length := congrArg List.length hxs_eq
      right
      refine ⟨3, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
      · simpa [W₁, hxs_eq] using hx3W
      · simpa [hxs_eq] using hx3G
      · have hval : f_s ⟨xs[0]'(by have := hxs.len_ge; omega), h0W⟩ = c := by
          rw [h0eq]; simp [f_s]
        rw [hval]; subst hxs_eq; rfl
    · have hreq : ⟨xs[xs.length - 1]'(by have := hxs.len_ge; omega), hrW⟩ = d₂ :=
        hM_uniq d₁ _ d₂ (hs_d ▸ by simp) (h0eq ▸ hMxs) hMd12
      left; rw [h0eq, hreq]
      simp [f_s, Ne.symm hnd_d.1.1, hnd_d.2.1.1, Ne.symm hnd_d.1.2.2, Ne.symm hnd_d.2.2.1, Ne.symm hnd_d.2.1.2, hc1_ne2]
    · have hPrev : R₁.IsCutPath W₁ P.reverse := by
        refine ⟨List.nodup_reverse.mpr hP.nodup, by simp; omega, by simp [hP.len_odd], ?_, ?_⟩
        · intro i hi; simp only [List.length_reverse] at hi
          rw [List.getElem_reverse, List.getElem_reverse]
          have hidx : P.length - 1 - i = (P.length - 1 - (i + 1)) + 1 := by omega
          obtain ⟨e, he⟩ := hP.adj (P.length - 1 - (i + 1)) (by omega)
          exact ⟨e, by simpa [hidx] using he.trans Sym2.eq_swap⟩
        · intro i hi; simp only [List.length_reverse] at hi
          rw [List.getElem_reverse]
          have hm := hP.mem_iff (P.length - 1 - i) (by omega)
          have hlo := hP.len_odd
          constructor
          · intro h; have := hm.mp h; simp only [List.length_reverse]; omega
          · intro h; simp only [List.length_reverse] at h; exact hm.mpr ⟨by omega, by omega, by omega⟩
      have hPrev_0 : P.reverse[0]'(by simp; omega) = b.1 := by simp [List.getElem_reverse, hPlast]
      have hxs_eq : xs = P.reverse := cutPath_unique_of_start R₁ hR1_loop hR1_deg2 W₁ hR1_W1 hxs hPrev
        ((congrArg Subtype.val h0eq).trans hPrev_0.symm)
      have hlo := hP.len_odd
      let j := P.length - 4
      have hj_lt : j < xs.length := by rw [hxs_eq, List.length_reverse]; omega
      have hj_get : xs[j]'hj_lt = P[3]'(by omega) := by
        subst hxs_eq; rw [List.getElem_reverse]; congr 1; omega
      have hsub_eq : (⟨xs[j]'hj_lt, hj_get.symm ▸ hx3W⟩ : W₁) = ⟨P[3]'(by omega), hx3W⟩ := Subtype.ext hj_get
      have hjG : (⟨xs[j]'hj_lt, hj_get.symm ▸ hx3W⟩ : W₁) ∈ W₁_good := hsub_eq ▸ hx3G
      right
      refine ⟨j, hj_lt, by omega, by rw [hxs_eq, List.length_reverse]; omega, by omega,
        hj_get.symm ▸ hx3W, hjG, ?_⟩
      · have hval : f_s ⟨xs[0]'(by have := hxs.len_ge; omega), h0W⟩ = c := by
          rw [h0eq]; simp [f_s]
        rw [hval]
        exact congrArg φ (Subtype.ext hsub_eq)
    · have hreq : ⟨xs[xs.length - 1]'(by have := hxs.len_ge; omega), hrW⟩ = d₁ :=
        hM_uniq d₂ _ d₁ (hs_d ▸ by simp) (h0eq ▸ hMxs) hMd12.symm
      left; rw [h0eq, hreq]
      simp [f_s, Ne.symm hnd_d.1.1, hnd_d.2.1.1, Ne.symm hnd_d.1.2.2, Ne.symm hnd_d.2.2.1, Ne.symm hnd_d.2.1.2, hc1_ne2.symm]

open Classical in
/-- Oriented `K₄`-component coloring helper for Stage 2: given `(u₁, u₂, u₃, u₄)` with
`f₁₂, f₃₄ ∈ F₁` and `f₂₃, f₄₁ ∉ F₁`, rules out 2-bad and 1-bad cases via `D.twoBad_diff` /
`D.markedBadPath_edges`, and solves the 0-bad case via `stage2_k4_mk_diag_col` and
`stage2_k4_len5_false`. -/
private lemma stage2_k4_solve_oriented {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃)
    {GW₁ M : SimpleGraph {v : V // v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃}}
    {W₁_good : Set {v : V // v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃}}
    (φ : W₁_good → Fin 3)
    (hM_iff : ∀ u w, M.Adj u w ↔ ∃ xs : List V, ∃ hxs : (graphR1 D).IsCutPath {v | v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃} xs,
      xs[0]'(by have := hxs.len_ge; omega) = u.1 ∧
      xs[xs.length - 1]'(by have := hxs.len_ge; omega) = w.1)
    (hnot_good_Mdeg1 : ∀ u, u ∉ W₁_good → M.degree u = 1)
    {s : Finset {v : V // v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃}}
    (hdeg_s : ∀ u ∈ s, GW₁.degree u = 2 ∧ M.degree u = 1 ∧
      Disjoint (GW₁.neighborFinset u) (M.neighborFinset u) ∧
      GW₁.neighborFinset u ∪ M.neighborFinset u = s.erase u)
    (u₁ u₂ u₃ u₄ : {v : V // v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃}) (f₁₂ f₂₃ f₃₄ f₄₁ : E)
    (hnd_u : [u₁, u₂, u₃, u₄].Nodup) (hs_u : s = {u₁, u₂, u₃, u₄})
    (hMu13 : M.Adj u₁ u₃) (hMu24 : M.Adj u₂ u₄)
    (hf12 : G.ends f₁₂ = s(u₁.1, u₂.1)) (hf23 : G.ends f₂₃ = s(u₂.1, u₃.1))
    (hf34 : G.ends f₃₄ = s(u₃.1, u₄.1)) (hf41 : G.ends f₄₁ = s(u₄.1, u₁.1))
    (hf12_1 : f₁₂ ∈ F₁) (hf34_1 : f₃₄ ∈ F₁) :
    ∃ f_s : {v : V // v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃} → Fin 3,
      (∀ a ∈ s, ∀ b ∈ s, GW₁.Adj a b → f_s a ≠ f_s b) ∧
      (∀ (xs : List V) (hxs : (graphR1 D).IsCutPath {v | v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃} xs)
          (h0W : xs[0]'(by have := hxs.len_ge; omega) ∈ {v | v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃})
          (hrW : xs[xs.length - 1]'(by have := hxs.len_ge; omega) ∈ {v | v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃}),
        ⟨xs[0]'(by have := hxs.len_ge; omega), h0W⟩ ∈ s →
        f_s ⟨xs[0]'(by have := hxs.len_ge; omega), h0W⟩ ≠
          f_s ⟨xs[xs.length - 1]'(by have := hxs.len_ge; omega), hrW⟩ ∨
        ∃ (j : ℕ) (hj : j < xs.length), 3 ≤ j ∧ j + 3 ≤ xs.length - 1 ∧ j % 2 = 1 ∧
          ∃ (hjW : xs[j]'hj ∈ {v | v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃}) (hjG : ⟨xs[j]'hj, hjW⟩ ∈ W₁_good),
            φ ⟨⟨xs[j]'hj, hjW⟩, hjG⟩ = f_s ⟨xs[0]'(by have := hxs.len_ge; omega), h0W⟩) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_u
  have hnd_val : [u₁.1, u₂.1, u₃.1, u₄.1].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨⟨fun h => hnd_u.1.1 (Subtype.ext h), fun h => hnd_u.1.2.1 (Subtype.ext h), fun h => hnd_u.1.2.2 (Subtype.ext h)⟩,
      ⟨fun h => hnd_u.2.1.1 (Subtype.ext h), fun h => hnd_u.2.1.2 (Subtype.ext h)⟩,
      fun h => hnd_u.2.2.1 (Subtype.ext h), not_false, List.nodup_nil⟩
  have hf12_npi : f₁₂ ∉ π := fun h => Finset.disjoint_left.mp D.disj_pi h (Finset.mem_union_left _ (Finset.mem_union_left _ hf12_1))
  have hf34_npi : f₃₄ ∉ π := fun h => Finset.disjoint_left.mp D.disj_pi h (Finset.mem_union_left _ (Finset.mem_union_left _ hf34_1))
  have hf12_nF3 : f₁₂ ∉ F₃ := fun h => u₁.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁₂, h, hf12 ▸ Sym2.mem_mk_left _ _⟩)
  have hf34_nF3 : f₃₄ ∉ F₃ := fun h => u₃.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₃₄, h, hf34 ▸ Sym2.mem_mk_left _ _⟩)
  have hside_u : ∀ v ∈ [u₁.1, u₂.1, u₃.1, u₄.1], v ∈ V₁ := fun v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact u₁.2.1
    · exact u₂.2.1
    · exact u₃.2.1
    · exact u₄.2.1
  obtain ⟨P₁, hP1, hP1_0, hP1_last⟩ := (hM_iff _ _).mp hMu13
  obtain ⟨P₂, hP2, hP2_0, hP2_last⟩ := (hM_iff _ _).mp hMu24
  have hreach13 : ((G.restrictEdges (Finset.univ \ π)).toSimpleGraph (fun e => hloop e.1)).Reachable u₁.1 u₃.1 := by
    have hwalk : ∀ (k : ℕ) (hk : k < P₁.length),
        ((G.restrictEdges (Finset.univ \ π)).toSimpleGraph (fun e => hloop e.1)).Reachable
          (P₁[0]'(by have := hP1.len_ge; omega)) (P₁[k]'hk) := by
      intro k; induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        intro hk
        exact (ih (by omega)).trans (R1_adj_reachable_G_np D (hP1.adj k hk))
    simpa [hP1_0, hP1_last] using hwalk (P₁.length - 1) (by have := hP1.len_ge; omega)
  by_cases h23_pi : f₂₃ ∈ π
  · by_cases h41_pi : f₄₁ ∈ π
    · exfalso
      rcases D.twoBad_diff u₁.1 u₂.1 u₃.1 u₄.1 f₄₁ f₂₃ f₁₂ f₃₄ hnd_val (Or.inl hside_u)
        h41_pi h23_pi hf12_npi hf34_npi (hf41.trans Sym2.eq_swap) hf23 hf12 hf34 hreach13 with ⟨_, h2⟩ | ⟨h2, _⟩
      · exact Finset.disjoint_left.mp D.disj12 hf34_1 h2
      · exact Finset.disjoint_left.mp D.disj12 hf12_1 h2
    · exfalso
      have hnd_rot : [u₃.1, u₄.1, u₁.1, u₂.1].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_val ⊢
        exact ⟨⟨hnd_val.2.2.1, Ne.symm hnd_val.1.2.1, Ne.symm hnd_val.2.1.1⟩,
          ⟨Ne.symm hnd_val.1.2.2, Ne.symm hnd_val.2.1.2⟩, hnd_val.1.1, not_false, List.nodup_nil⟩
      have hside_rot : ∀ v ∈ [u₃.1, u₄.1, u₁.1, u₂.1], (v ∈ V₁) ↔ true = true := fun v hv => by
        simp only [iff_true, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl
        · exact u₃.2.1
        · exact u₄.2.1
        · exact u₁.2.1
        · exact u₂.2.1
      have hmb := D.markedBadPath_edges true u₃.1 u₄.1 u₁.1 u₂.1 f₂₃ f₃₄ f₄₁ f₁₂ hnd_rot hside_rot
        h23_pi hf34_npi h41_pi hf12_npi (hf23.trans Sym2.eq_swap) hf34 hf41 hf12 hf34_nF3
      exact Finset.disjoint_left.mp D.disj12 hf34_1 hmb.1
  · by_cases h41_pi : f₄₁ ∈ π
    · exfalso
      have hside_t : ∀ v ∈ [u₁.1, u₂.1, u₃.1, u₄.1], (v ∈ V₁) ↔ true = true := fun v hv => by
        simp only [iff_true]; exact hside_u v hv
      have hmb := D.markedBadPath_edges true u₁.1 u₂.1 u₃.1 u₄.1 f₄₁ f₁₂ f₂₃ f₃₄ hnd_val hside_t
        h41_pi hf12_npi h23_pi hf34_npi (hf41.trans Sym2.eq_swap) hf12 hf23 hf34 hf12_nF3
      exact Finset.disjoint_left.mp D.disj12 hf12_1 hmb.1
    · by_cases hP1_ge7 : 7 ≤ P₁.length
      · exact stage2_k4_mk_diag_col D φ hM_iff hnot_good_Mdeg1 hdeg_s hP1 (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hnd_u)
          hs_u hMu13 hMu24 hP1_0 hP1_last hP1_ge7
      · by_cases hP2_ge7 : 7 ≤ P₂.length
        · exact stage2_k4_mk_diag_col D φ hM_iff hnot_good_Mdeg1 hdeg_s hP2 (by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨⟨Ne.symm hnd_u.1.1, hnd_u.2.1.2, hnd_u.2.1.1⟩,
              ⟨hnd_u.1.2.2, hnd_u.1.2.1⟩, Ne.symm hnd_u.2.2.1, not_false, List.nodup_nil⟩)
            (by rw [hs_u]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro (rfl | rfl | rfl | rfl) <;> simp
                · rintro (rfl | rfl | rfl | rfl) <;> simp) hMu24 hMu13 hP2_0 hP2_last hP2_ge7
        · exfalso
          have hP1_len5 : P₁.length = 5 := by have := hP1.len_ge; have := hP1.len_odd; omega
          have hP2_len5 : P₂.length = 5 := by have := hP2.len_ge; have := hP2.len_odd; omega
          exact stage2_k4_len5_false D hnd_val hnd_u.1.2.1 hnd_u.2.1.2
            hf12 hf23 hf34 hf41 hf12_1 hf34_1 h23_pi h41_pi
            hP1 hP2 hP1_0 hP1_last hP2_0 hP2_last hP1_len5 hP2_len5

open Classical in
/-- Stage 2 `K₄`-component coloring helper: every `K₄` component `s` of `GW₁ ⊔ M` admits a valid
`3`-coloring `f_s` compatible with the Brooks coloring `φ` on `W₁_good`. -/
private lemma stage2_k4_coloring {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃)
    {GW₁ M : SimpleGraph {v : V // v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃}}
    {W₁_good : Set {v : V // v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃}}
    (φ : W₁_good → Fin 3)
    (hGW1_iff : ∀ u w, GW₁.Adj u w ↔ ∃ e : E, G.ends e = s(u.1, w.1))
    (hM_iff : ∀ u w, M.Adj u w ↔ ∃ xs : List V, ∃ hxs : (graphR1 D).IsCutPath {v | v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃} xs,
      xs[0]'(by have := hxs.len_ge; omega) = u.1 ∧
      xs[xs.length - 1]'(by have := hxs.len_ge; omega) = w.1)
    (hGW1_deg : ∀ u, GW₁.degree u ≤ 2)
    (hM_deg : ∀ u, M.degree u ≤ 1)
    (hnot_good_Mdeg1 : ∀ u, u ∉ W₁_good → M.degree u = 1)
    (s : Finset {v : V // v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃})
    (hs_card : s.card = 4)
    (hs_adj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → GW₁.Adj a b ∨ M.Adj a b)
    (hs_closed : ∀ a ∈ s, ∀ b, (GW₁.Adj a b ∨ M.Adj a b) → b ∈ s) :
    ∃ f_s : {v : V // v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃} → Fin 3,
      (∀ a ∈ s, ∀ b ∈ s, GW₁.Adj a b → f_s a ≠ f_s b) ∧
      (∀ (xs : List V) (hxs : (graphR1 D).IsCutPath {v | v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃} xs)
          (h0W : xs[0]'(by have := hxs.len_ge; omega) ∈ {v | v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃})
          (hrW : xs[xs.length - 1]'(by have := hxs.len_ge; omega) ∈ {v | v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃}),
        ⟨xs[0]'(by have := hxs.len_ge; omega), h0W⟩ ∈ s →
        f_s ⟨xs[0]'(by have := hxs.len_ge; omega), h0W⟩ ≠
          f_s ⟨xs[xs.length - 1]'(by have := hxs.len_ge; omega), hrW⟩ ∨
        ∃ (j : ℕ) (hj : j < xs.length), 3 ≤ j ∧ j + 3 ≤ xs.length - 1 ∧ j % 2 = 1 ∧
          ∃ (hjW : xs[j]'hj ∈ {v | v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃}) (hjG : ⟨xs[j]'hj, hjW⟩ ∈ W₁_good),
            φ ⟨⟨xs[j]'hj, hjW⟩, hjG⟩ = f_s ⟨xs[0]'(by have := hxs.len_ge; omega), h0W⟩) := by
  let R₁ := graphR1 D
  let W₁ : Set V := {v | v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃}
  have hsm := shrinkMap_props D
  have hdeg_s : ∀ u ∈ s, GW₁.degree u = 2 ∧ M.degree u = 1 ∧
      Disjoint (GW₁.neighborFinset u) (M.neighborFinset u) ∧
      GW₁.neighborFinset u ∪ M.neighborFinset u = s.erase u := by
    intro u hu
    have hunion : GW₁.neighborFinset u ∪ M.neighborFinset u = s.erase u := by
      ext w; simp only [Finset.mem_union, GW₁.mem_neighborFinset, M.mem_neighborFinset, Finset.mem_erase]
      constructor
      · rintro (h | h)
        · exact ⟨h.ne.symm, hs_closed u hu w (Or.inl h)⟩
        · exact ⟨h.ne.symm, hs_closed u hu w (Or.inr h)⟩
      · rintro ⟨hne, hw⟩
        exact hs_adj u hu w hw hne.symm
    have hcu := Finset.card_union_add_card_inter (GW₁.neighborFinset u) (M.neighborFinset u)
    rw [hunion, Finset.card_erase_of_mem hu, hs_card,
        GW₁.card_neighborFinset_eq_degree, M.card_neighborFinset_eq_degree] at hcu
    have hdg := hGW1_deg u; have hdm := hM_deg u
    refine ⟨by omega, by omega, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega)), hunion⟩
  obtain ⟨v₁, hv1⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  obtain ⟨v₃, hv3_M⟩ := Finset.card_pos.mp (by rw [M.card_neighborFinset_eq_degree, (hdeg_s v₁ hv1).2.1]; omega)
  have hM13 : M.Adj v₁ v₃ := (M.mem_neighborFinset v₁ v₃).mp hv3_M
  have hv3 : v₃ ∈ s := hs_closed v₁ hv1 v₃ (Or.inr hM13)
  have h13 : v₁ ≠ v₃ := hM13.ne
  have hcard_G1 : (GW₁.neighborFinset v₁).card = 2 := by rw [GW₁.card_neighborFinset_eq_degree]; exact (hdeg_s v₁ hv1).1
  obtain ⟨v₂, v₄, h24, hG1_eq⟩ := Finset.card_eq_two.mp hcard_G1
  have hG12 : GW₁.Adj v₁ v₂ := (GW₁.mem_neighborFinset v₁ v₂).mp (hG1_eq ▸ Finset.mem_insert_self _ _)
  have hG14 : GW₁.Adj v₁ v₄ := (GW₁.mem_neighborFinset v₁ v₄).mp (hG1_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hv2 : v₂ ∈ s := hs_closed v₁ hv1 v₂ (Or.inl hG12)
  have hv4 : v₄ ∈ s := hs_closed v₁ hv1 v₄ (Or.inl hG14)
  have h12 : v₁ ≠ v₂ := hG12.ne
  have h14 : v₁ ≠ v₄ := hG14.ne
  have h23 : v₂ ≠ v₃ := fun h => Finset.disjoint_left.mp (hdeg_s v₁ hv1).2.2.1
    ((GW₁.mem_neighborFinset v₁ v₂).mpr hG12) (h ▸ hv3_M)
  have h34 : v₃ ≠ v₄ := fun h => Finset.disjoint_left.mp (hdeg_s v₁ hv1).2.2.1
    ((GW₁.mem_neighborFinset v₁ v₄).mpr hG14) (h.symm ▸ hv3_M)
  have hs_eq : s = {v₁, v₂, v₃, v₄} := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · have hne : x ∈ s.erase v₁ ∨ x = v₁ := by by_cases h : x = v₁; exact Or.inr h; exact Or.inl (Finset.mem_erase.mpr ⟨h, hx⟩)
      rcases hne with he | rfl
      · rw [← (hdeg_s v₁ hv1).2.2.2] at he
        rcases Finset.mem_union.mp he with hG | hM
        · rw [hG1_eq] at hG; simp only [Finset.mem_insert, Finset.mem_singleton] at hG ⊢; tauto
        · have : x = v₃ := Finset.card_le_one.mp (by rw [M.card_neighborFinset_eq_degree]; exact (hdeg_s v₁ hv1).2.1.le) x hM v₃ hv3_M
          subst this; simp
      · simp
    · rw [hs_card, Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
          Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
  have hM3_uniq : ∀ w, M.Adj v₃ w → w = v₁ := fun w hw =>
    Finset.card_le_one.mp (by rw [M.card_neighborFinset_eq_degree]; exact (hdeg_s v₃ hv3).2.1.le)
      w ((M.mem_neighborFinset v₃ w).mpr hw) v₁ ((M.mem_neighborFinset v₃ v₁).mpr hM13.symm)
  have hG23 : GW₁.Adj v₂ v₃ := (hs_adj v₂ hv2 v₃ hv3 h23).resolve_right (fun h => h12 (hM3_uniq v₂ h.symm).symm)
  have hG34 : GW₁.Adj v₃ v₄ := (hs_adj v₃ hv3 v₄ hv4 h34).resolve_right (fun h => h14 (hM3_uniq v₄ h).symm)
  have hG2_eq : GW₁.neighborFinset v₂ = {v₁, v₃} := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [GW₁.card_neighborFinset_eq_degree, (hdeg_s v₂ hv2).1, Finset.card_pair h13]) |>.symm
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    · rw [hx]; exact (GW₁.mem_neighborFinset v₂ v₁).mpr hG12.symm
    · rw [hx]; exact (GW₁.mem_neighborFinset v₂ v₃).mpr hG23
  have hM24 : M.Adj v₂ v₄ := (hs_adj v₂ hv2 v₄ hv4 h24).resolve_left fun h => by
    have hm : v₄ ∈ ({v₁, v₃} : Finset W₁) := hG2_eq ▸ (GW₁.mem_neighborFinset v₂ v₄).mpr h
    simp [h14.symm, h34.symm] at hm
  obtain ⟨e₁₂, he12⟩ := (hGW1_iff _ _).mp hG12
  obtain ⟨e₂₃, he23⟩ := (hGW1_iff _ _).mp hG23
  obtain ⟨e₃₄, he34⟩ := (hGW1_iff _ _).mp hG34
  obtain ⟨e₄₁, he41⟩ := (hGW1_iff _ _).mp hG14.symm
  have hG_int2 : ∀ (a b c : W₁) (e₁ e₂ f : E), b ≠ c →
      G.ends e₁ = s(a.1, b.1) → G.ends e₂ = s(a.1, c.1) →
      a.1 ∈ G.ends f → (∀ w ∈ G.ends f, w ∈ V₁) → f = e₁ ∨ f = e₂ := by
    intro a b c e₁ e₂ f hbc h1 h2 haf hall
    have hne12 : e₁ ≠ e₂ := fun h => by
      rcases Sym2.eq_iff.mp (h1.symm.trans (h ▸ h2)) with ⟨_, h'⟩ | ⟨_, h'⟩
      · exact hbc (Subtype.ext h')
      · exact hloop e₁ (by rw [h1, h']; exact Sym2.mk_isDiag_iff.mpr rfl)
    by_contra hnot; push Not at hnot
    have hsub : ({f, e₁, e₂} : Finset E) ⊆ Finset.univ.filter fun e => a.1 ∈ G.ends e ∧ ∀ w ∈ G.ends e, w ∈ V₁ := by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, haf, hall⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ Sym2.mem_mk_left _ _, fun w hw => ?_⟩
        rw [h1, Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact a.2.1; exact b.2.1
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2 ▸ Sym2.mem_mk_left _ _, fun w hw => ?_⟩
        rw [h2, Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact a.2.1; exact c.2.1
    have h3 : ({f, e₁, e₂} : Finset E).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hnot.1, hnot.2]), Finset.card_pair hne12]
    have := (Finset.card_le_card hsub).trans (D.opt.deg1 a.1 a.2.1); omega
  have hM_has_F1 : ∀ u w : W₁, M.Adj u w → ∃ e ∈ F₁, u.1 ∈ G.ends e ∧ ∀ z ∈ G.ends e, z ∈ V₁ := by
    intro u w hMuw
    obtain ⟨xs, hxs, h0, _⟩ := (hM_iff u w).mp hMuw
    obtain ⟨e, he⟩ := hxs.adj 0 (by have := hxs.len_ge; omega)
    have h1W : xs[1]'(by have := hxs.len_ge; omega) ∈ W₁ := by
      by_contra h; have := (hxs.mem_iff 1 (by have := hxs.len_ge; omega)).mp h; omega
    have hall_V1 : ∀ z ∈ G.ends e.1, z ∈ V₁ := fun z hz => by
      have hsz : shrinkMap D z ∈ R₁.ends e := by simp [R₁, graphR1, Sym2.mem_map]; exact ⟨z, hz, rfl⟩
      rw [he, Sym2.mem_iff] at hsz
      rcases hsz with h | h
      · exact (hsm.2.2.2.1 z).mp (h ▸ h0 ▸ u.2.1)
      · exact (hsm.2.2.2.1 z).mp (h ▸ h1W.1)
    have he_G : G.ends e.1 = s(u.1, xs[1]'(by have := hxs.len_ge; omega)) := by
      induction hg : G.ends e.1 using Sym2.ind with
      | _ a b =>
        have ha : a ∈ V₁ := hall_V1 a (hg ▸ Sym2.mem_mk_left _ _)
        have hb : b ∈ V₁ := hall_V1 b (hg ▸ Sym2.mem_mk_right _ _)
        have hm : s(shrinkMap D a, shrinkMap D b) = s(xs[0]'(by have := hxs.len_ge; omega), xs[1]'(by have := hxs.len_ge; omega)) := by
          simpa [R₁, graphR1, hg] using he
        rw [hsm.2.2.1 a ha, hsm.2.2.1 b hb, h0] at hm
        exact hm
    exact ⟨e.1, e.2, he_G ▸ Sym2.mem_mk_left _ _, hall_V1⟩
  have hF1_v1 : e₁₂ ∈ F₁ ∨ e₄₁ ∈ F₁ := by
    obtain ⟨e, heF, hv, hall⟩ := hM_has_F1 v₁ v₃ hM13
    rcases hG_int2 v₁ v₂ v₄ e₁₂ e₄₁ e h24 he12 (he41.trans Sym2.eq_swap) hv hall with rfl | rfl
    · exact Or.inl heF
    · exact Or.inr heF
  have hF1_v3 : e₂₃ ∈ F₁ ∨ e₃₄ ∈ F₁ := by
    obtain ⟨e, heF, hv, hall⟩ := hM_has_F1 v₃ v₁ hM13.symm
    rcases hG_int2 v₃ v₂ v₄ e₂₃ e₃₄ e h24 (he23.trans Sym2.eq_swap) he34 hv hall with rfl | rfl
    · exact Or.inl heF
    · exact Or.inr heF
  have hF1_v2 : e₁₂ ∈ F₁ ∨ e₂₃ ∈ F₁ := by
    obtain ⟨e, heF, hv, hall⟩ := hM_has_F1 v₂ v₄ hM24
    rcases hG_int2 v₂ v₁ v₃ e₁₂ e₂₃ e h13 (he12.trans Sym2.eq_swap) he23 hv hall with rfl | rfl
    · exact Or.inl heF
    · exact Or.inr heF
  have hne_12_23 : e₁₂ ≠ e₂₃ := fun h => by
    rcases Sym2.eq_iff.mp (he12.symm.trans (h ▸ he23)) with ⟨h', _⟩ | ⟨h', _⟩
    · exact h12 (Subtype.ext h')
    · exact h13 (Subtype.ext h')
  have hne_41_12 : e₄₁ ≠ e₁₂ := fun h => by
    rcases Sym2.eq_iff.mp (he41.symm.trans (h ▸ he12)) with ⟨h', _⟩ | ⟨h', _⟩
    · exact h14 (Subtype.ext h'.symm)
    · exact h24 (Subtype.ext h'.symm)
  have hno_both : ∀ (a b c : W₁) (e₁ e₂ : E), e₁ ≠ e₂ →
      G.ends e₁ = s(a.1, b.1) → G.ends e₂ = s(a.1, c.1) → e₁ ∈ F₁ → e₂ ∈ F₁ → False :=
    fun a b c e₁ e₂ hne h1 h2 hf1 hf2 => hne (D.int_deg1_F1 a.1 a.2.1 e₁ hf1 e₂ hf2
      (h1 ▸ Sym2.mem_mk_left _ _) (fun w hw => by rw [h1, Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact a.2.1; exact b.2.1)
      (h2 ▸ Sym2.mem_mk_left _ _) (fun w hw => by rw [h2, Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact a.2.1; exact c.2.1))
  rcases hF1_v1 with h12_1 | h41_1
  · have h23_n1 : e₂₃ ∉ F₁ := fun h => hno_both v₂ v₁ v₃ e₁₂ e₂₃ hne_12_23 (he12.trans Sym2.eq_swap) he23 h12_1 h
    have h34_1 : e₃₄ ∈ F₁ := hF1_v3.resolve_left h23_n1
    exact stage2_k4_solve_oriented D φ hM_iff hnot_good_Mdeg1 hdeg_s v₁ v₂ v₃ v₄ e₁₂ e₂₃ e₃₄ e₄₁
      (by simp [h12, h13, h14, h23, h24, h34]) hs_eq hM13 hM24 he12 he23 he34 he41 h12_1 h34_1
  · have h12_n1 : e₁₂ ∉ F₁ := fun h => hno_both v₁ v₂ v₄ e₁₂ e₄₁ hne_41_12.symm he12 (he41.trans Sym2.eq_swap) h h41_1
    have h23_1 : e₂₃ ∈ F₁ := hF1_v2.resolve_left h12_n1
    exact stage2_k4_solve_oriented D φ hM_iff hnot_good_Mdeg1 hdeg_s v₁ v₄ v₃ v₂ e₄₁ e₃₄ e₂₃ e₁₂
      (by simp [h14, h13, h12, h34.symm, h24.symm, h23.symm])
      (by rw [hs_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl | rfl) <;> simp)
      hM13 hM24.symm (he41.trans Sym2.eq_swap) (he34.trans Sym2.eq_swap) (he23.trans Sym2.eq_swap) (he12.trans Sym2.eq_swap)
      h41_1 h23_1

/-- Induced subgraph `G(W₁)` used in Stage 2. -/
private def stage2_GW1 {G : Multigraph V E} {hloop : G.IsLoopless}
    {V₁ : Finset V} {F₃ : Finset E} :
    SimpleGraph {v : V // v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃} :=
  (G.toSimpleGraph hloop).induce {v | v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃}

/-- Matching `M` of endpoints of `[W₁, W₁ᶜ]`-cut-paths in `R₁`, used in Stage 2. -/
private def stage2_M {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃) :
    SimpleGraph {v : V // v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃} where
  Adj u w := ∃ xs : List V, ∃ hxs : (graphR1 D).IsCutPath {v | v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃} xs,
    xs[0]'(by have := hxs.len_ge; omega) = u.1 ∧
    xs[xs.length - 1]'(by have := hxs.len_ge; omega) = w.1
  symm := ⟨by
    rintro u w ⟨xs, hxs, h0, hlast⟩
    have hlen := hxs.len_ge
    have hodd := hxs.len_odd
    refine ⟨xs.reverse, ⟨List.nodup_reverse.mpr hxs.nodup, by simp [hlen], by simp [hodd], ?_, ?_⟩, ?_, ?_⟩
    · intro i hi
      simp only [List.length_reverse] at hi
      rw [List.getElem_reverse, List.getElem_reverse]
      have hidx : xs.length - 1 - i = (xs.length - 1 - (i + 1)) + 1 := by omega
      obtain ⟨e, he⟩ := hxs.adj (xs.length - 1 - (i + 1)) (by omega)
      exact ⟨e, by simpa [hidx] using he.trans Sym2.eq_swap⟩
    · intro i hi
      simp only [List.length_reverse] at hi
      rw [List.getElem_reverse]
      have hm := hxs.mem_iff (xs.length - 1 - i) (by omega)
      constructor
      · intro h; have := hm.mp h; simp only [List.length_reverse]; omega
      · intro h; simp only [List.length_reverse] at h; exact hm.mpr ⟨by omega, by omega, by omega⟩
    · simp [List.getElem_reverse, hlast]
    · simp [List.getElem_reverse, h0]⟩
  loopless := ⟨by
    rintro u ⟨xs, hxs, h0, hlast⟩
    have hlen := hxs.len_ge
    have h := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hxs.nodup
      (a₁ := ⟨0, by omega⟩) (a₂ := ⟨xs.length - 1, by omega⟩) (h0.trans hlast.symm))
    dsimp only at h; omega⟩

open Classical in
/-- Degree bounds for `GW₁`, `M`, and `S₁ = GW₁ ⊔ M` in Stage 2:
`Δ(GW₁) ≤ 2`, `Δ(M) ≤ 1`, and `Δ(GW₁ ⊔ M) ≤ 3`. -/
private lemma stage2_deg_bounds {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃) :
    (∀ u, (stage2_GW1 (hloop := hloop) (V₁ := V₁) (F₃ := F₃)).degree u ≤ 2) ∧
    (∀ u, (stage2_M D).degree u ≤ 1) ∧
    (∀ u, ((stage2_GW1 (hloop := hloop) (V₁ := V₁) (F₃ := F₃)) ⊔ (stage2_M D)).degree u ≤ 3) := by
  let R₁ := graphR1 D
  let W₁ : Set V := {v | v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃}
  let GW₁ := stage2_GW1 (G := G) (hloop := hloop) (V₁ := V₁) (F₃ := F₃)
  let M := stage2_M D
  let S₁ := GW₁ ⊔ M
  have hR1 := graphR1_props D
  have hGW1_deg : ∀ u : W₁, GW₁.degree u ≤ 2 := by
    intro u
    rw [← GW₁.card_neighborFinset_eq_degree]
    have hinj : ∀ w ∈ GW₁.neighborFinset u,
        ∃ e ∈ Finset.univ.filter (fun e : E => u.1 ∈ G.ends e ∧ ∀ z ∈ G.ends e, z ∈ V₁),
          G.ends e = s(u.1, w.1) := by
      intro w hw
      obtain ⟨e, he⟩ := (GW₁.mem_neighborFinset u w).mp hw
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ Sym2.mem_mk_left _ _, fun z hz => ?_⟩, he⟩
      rw [he, Sym2.mem_iff] at hz; rcases hz with rfl | rfl; exact u.2.1; exact w.2.1
    choose f hf_mem hf_ends using hinj
    have hcard : (GW₁.neighborFinset u).card ≤
        (Finset.univ.filter fun e : E => u.1 ∈ G.ends e ∧ ∀ z ∈ G.ends e, z ∈ V₁).card := by
      by_cases hne : (GW₁.neighborFinset u).Nonempty
      · obtain ⟨w₀, hw₀⟩ := hne
        refine Finset.card_le_card_of_injOn (fun w => if hw : w ∈ GW₁.neighborFinset u then f w hw else f w₀ hw₀)
          (fun w hw => by
            have hw' : w ∈ GW₁.neighborFinset u := Finset.mem_coe.mp hw
            simp only [hw', ↓reduceDIte, Finset.mem_coe]; exact hf_mem w hw') ?_
        intro w₁ hw₁ w₂ hw₂ heq
        have hw₁' : w₁ ∈ GW₁.neighborFinset u := Finset.mem_coe.mp hw₁
        have hw₂' : w₂ ∈ GW₁.neighborFinset u := Finset.mem_coe.mp hw₂
        simp only [hw₁', hw₂', ↓reduceDIte] at heq
        have hsym := (hf_ends w₁ hw₁').symm.trans (heq ▸ hf_ends w₂ hw₂')
        rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨_, h2⟩
        · exact Subtype.ext h
        · exact absurd (by rw [hf_ends w₁ hw₁', h2]; exact Sym2.mk_isDiag_iff.mpr rfl) (hloop (f w₁ hw₁'))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    exact hcard.trans (D.opt.deg1 u.1 u.2.1)
  have hM_deg : ∀ u : W₁, M.degree u ≤ 1 := by
    intro u
    rw [← M.card_neighborFinset_eq_degree, Finset.card_le_one]
    intro w₁ hw₁ w₂ hw₂
    obtain ⟨xs₁, h1, h0₁, he₁⟩ := (M.mem_neighborFinset u w₁).mp hw₁
    obtain ⟨xs₂, h2, h0₂, he₂⟩ := (M.mem_neighborFinset u w₂).mp hw₂
    exact Subtype.ext (cutPath_endpoints_matching R₁ hR1.1 hR1.2.1 W₁ hR1.2.2 h1 h2 h0₁ h0₂ he₁ he₂)
  have hS1_deg : ∀ u : W₁, S₁.degree u ≤ 3 := by
    intro u
    rw [← S₁.card_neighborFinset_eq_degree]
    have hsub : S₁.neighborFinset u ⊆ GW₁.neighborFinset u ∪ M.neighborFinset u := by
      intro w hw
      rcases (S₁.mem_neighborFinset u w).mp hw with hG | hM
      · exact Finset.mem_union_left _ ((GW₁.mem_neighborFinset u w).mpr hG)
      · exact Finset.mem_union_right _ ((M.mem_neighborFinset u w).mpr hM)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [GW₁.card_neighborFinset_eq_degree, M.card_neighborFinset_eq_degree] at hle
    have := hGW1_deg u; have := hM_deg u; omega
  exact ⟨hGW1_deg, hM_deg, hS1_deg⟩

open Classical in
/-- Stage 2 for side 1 `(V₁, F₁)`: produces a partial `3`-coloring `fv` of `W₁ = V₁ \ V₃`
proper on `G`, and a compatible proper `3`-edge-coloring `fe` of `R₁` (hence of `F₁`
preserving Stage 2 (2)–(4) shrinking inequalities). -/
private lemma stage2_half_coloring {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃) :
    ∃ (fv : V → Option (Fin 3)) (fe : {e : E // e ∈ F₁} → Fin 3),
      (∀ v, (fv v).isSome ↔ (v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃)) ∧
      (∀ e u v, G.ends e = s(u, v) → ∀ c₁ c₂, fv u = some c₁ → fv v = some c₂ → c₁ ≠ c₂) ∧
      (graphR1 D).IsCompatibleEdgeColoring fv fe := by
  let R₁ := graphR1 D
  let W₁ : Set V := {v | v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃}
  have hR1 := graphR1_props D
  have hR1_loop : R₁.IsLoopless := hR1.1
  have hR1_deg2 : R₁.MaxDegreeLE 2 := hR1.2.1
  have hR1_W1 : ∀ v ∈ W₁, ∀ e₁ e₂ : {e : E // e ∈ F₁},
      v ∈ R₁.ends e₁ → (∀ w ∈ R₁.ends e₁, w ∈ W₁) →
      v ∈ R₁.ends e₂ → (∀ w ∈ R₁.ends e₂, w ∈ W₁) → e₁ = e₂ := hR1.2.2
  have hsm := shrinkMap_props D
  let GW₁ : SimpleGraph W₁ := stage2_GW1 (hloop := hloop) (V₁ := V₁) (F₃ := F₃)
  let M : SimpleGraph W₁ := stage2_M D
  let S₁ : SimpleGraph W₁ := GW₁ ⊔ M
  obtain ⟨hGW1_deg, hM_deg, hS1_deg⟩ := stage2_deg_bounds D
  -- Define `K₄`-components of `S₁` and `W₁_good := W₁ \ W₁'`.
  let isK4 (s : Finset W₁) : Prop := s.card = 4 ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → S₁.Adj a b
  have isK4_closed : ∀ {s : Finset W₁}, isK4 s → ∀ a ∈ s, ∀ b : W₁, S₁.Adj a b → b ∈ s := by
    intro s hs a ha b hab
    have hsub : s.erase a ⊆ S₁.neighborFinset a := by
      intro x hx; rw [S₁.mem_neighborFinset]
      exact hs.2 a ha x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx).symm
    have hcard_e : (s.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, hs.1]
    have hcard_n : (S₁.neighborFinset a).card ≤ 3 := by rw [S₁.card_neighborFinset_eq_degree]; exact hS1_deg a
    have heq : s.erase a = S₁.neighborFinset a := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hb_in : b ∈ s.erase a := heq ▸ (S₁.mem_neighborFinset a b).mpr hab
    exact Finset.mem_of_mem_erase hb_in
  have isK4_eq : ∀ {s₁ s₂ : Finset W₁}, isK4 s₁ → isK4 s₂ → ∀ u, u ∈ s₁ → u ∈ s₂ → s₁ = s₂ := by
    intro s₁ s₂ hs₁ hs₂ u hu1 hu2
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [hs₁.1, hs₂.1])
    by_cases hxu : x = u
    · exact hxu ▸ hu2
    · exact isK4_closed hs₂ u hu2 x (hs₁.2 u hu1 x hx (Ne.symm hxu))
  let W₁_good : Set W₁ := {u | ¬ ∃ s : Finset W₁, isK4 s ∧ u ∈ s}
  have hgood_closed : ∀ u v : W₁, S₁.Adj u v → (u ∈ W₁_good ↔ v ∈ W₁_good) := fun u v huv => by
    constructor <;> intro h ⟨s, hs, hmem⟩
    · exact h ⟨s, hs, isK4_closed hs v hmem u huv.symm⟩
    · exact h ⟨s, hs, isK4_closed hs u hmem v huv⟩
  -- Apply Brooks' theorem to `S₁.induce W₁_good`!
  let : Fintype W₁_good := Fintype.ofFinite W₁_good
  let S₁_good := S₁.induce W₁_good
  let : DecidableRel S₁_good.Adj := Classical.decRel _
  have hS1g_deg : ∀ u : W₁_good, S₁_good.degree u ≤ 3 := by
    intro u
    rw [← S₁_good.card_neighborFinset_eq_degree]
    have hle : (S₁_good.neighborFinset u).card ≤ (S₁.neighborFinset u.1).card := by
      refine Finset.card_le_card_of_injOn Subtype.val
        (fun w hw => (S₁.mem_neighborFinset u.1 w.1).mpr ((S₁_good.mem_neighborFinset u w).mp hw))
        (fun _ _ _ _ h => Subtype.ext h)
    rw [S₁.card_neighborFinset_eq_degree] at hle
    exact hle.trans (hS1_deg u.1)
  have hS1g_noK4 : S₁_good.CliqueFree 4 := by
    intro t ⟨hcl, hcard⟩
    let s : Finset W₁ := t.image Subtype.val
    have hs_card : s.card = 4 := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, hcard]
    have hs_K4 : isK4 s := ⟨hs_card, fun a ha b hb hab => by
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
      exact hcl ha' hb' (fun h => hab (congrArg Subtype.val h))⟩
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
    exact u.2 ⟨s, hs_K4, Finset.mem_image_of_mem _ hu⟩
  obtain ⟨φ, hφ⟩ := TotalColoring.brooks_maxDegree_le_three S₁_good hS1g_deg hS1g_noK4
  have hnot_good_Mdeg1 : ∀ u : W₁, u ∉ W₁_good → M.degree u = 1 := by
    intro u hng
    have hex : ∃ s' : Finset W₁, isK4 s' ∧ u ∈ s' := by by_contra h; exact hng h
    obtain ⟨s', hs', hus'⟩ := hex
    have hun : GW₁.neighborFinset u ∪ M.neighborFinset u = s'.erase u := by
      ext w; simp only [Finset.mem_union, GW₁.mem_neighborFinset, M.mem_neighborFinset, Finset.mem_erase]
      constructor
      · rintro (h | h); exact ⟨h.ne.symm, isK4_closed hs' u hus' w (Or.inl h)⟩; exact ⟨h.ne.symm, isK4_closed hs' u hus' w (Or.inr h)⟩
      · rintro ⟨hne, hw⟩; exact hs'.2 u hus' w hw hne.symm
    have hc := Finset.card_union_le (GW₁.neighborFinset u) (M.neighborFinset u)
    rw [hun, Finset.card_erase_of_mem hus', hs'.1, GW₁.card_neighborFinset_eq_degree, M.card_neighborFinset_eq_degree] at hc
    have : GW₁.degree u ≤ 2 := hGW1_deg u
    have : M.degree u ≤ 1 := hM_deg u
    omega
  -- Now prove that EVERY `K₄` component `s` admits a valid 3-coloring `f_s` compatible with `φ`!
  have k4_coloring : ∀ (s : Finset W₁), isK4 s →
      ∃ f_s : W₁ → Fin 3,
        (∀ a ∈ s, ∀ b ∈ s, GW₁.Adj a b → f_s a ≠ f_s b) ∧
        (∀ (xs : List V) (hxs : R₁.IsCutPath W₁ xs)
            (h0W : xs[0]'(by have := hxs.len_ge; omega) ∈ W₁)
            (hrW : xs[xs.length - 1]'(by have := hxs.len_ge; omega) ∈ W₁),
          ⟨xs[0]'(by have := hxs.len_ge; omega), h0W⟩ ∈ s →
          f_s ⟨xs[0]'(by have := hxs.len_ge; omega), h0W⟩ ≠
            f_s ⟨xs[xs.length - 1]'(by have := hxs.len_ge; omega), hrW⟩ ∨
          ∃ (j : ℕ) (hj : j < xs.length), 3 ≤ j ∧ j + 3 ≤ xs.length - 1 ∧ j % 2 = 1 ∧
            ∃ (hjW : xs[j]'hj ∈ W₁) (hjG : ⟨xs[j]'hj, hjW⟩ ∈ W₁_good),
              φ ⟨⟨xs[j]'hj, hjW⟩, hjG⟩ = f_s ⟨xs[0]'(by have := hxs.len_ge; omega), h0W⟩) :=
    fun s hs => stage2_k4_coloring D (fun x => φ x) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
      hGW1_deg hM_deg hnot_good_Mdeg1 s hs.1 hs.2 (isK4_closed hs)
  -- Assemble the global partial vertex coloring `fv` on `W₁`!
  let k4Set (u : W₁) : Finset W₁ := if h : ∃ s : Finset W₁, isK4 s ∧ u ∈ s then h.choose else ∅
  have hk4Set_spec : ∀ u : W₁, u ∉ W₁_good → isK4 (k4Set u) ∧ u ∈ k4Set u := fun u hu => by
    have hex : ∃ s : Finset W₁, isK4 s ∧ u ∈ s := by by_contra hn; exact hu hn
    dsimp only [k4Set]; simp only [hex, ↓reduceDIte]; exact hex.choose_spec
  have hk4Set_eq : ∀ u w : W₁, u ∉ W₁_good → w ∈ k4Set u → k4Set w = k4Set u := fun u w hu hw => by
    have hsu := hk4Set_spec u hu
    have hw_ng : w ∉ W₁_good := fun h => h ⟨k4Set u, hsu.1, hw⟩
    have hsw := hk4Set_spec w hw_ng
    exact isK4_eq hsw.1 hsu.1 w hsw.2 hw
  let k4Col (s : Finset W₁) : W₁ → Fin 3 :=
    if hs : isK4 s then (k4_coloring s hs).choose else fun _ => 0
  let fv : V → Option (Fin 3) := fun v =>
    if hv : v ∈ W₁ then
      if hg : ⟨v, hv⟩ ∈ W₁_good then some (φ ⟨⟨v, hv⟩, hg⟩)
      else some (k4Col (k4Set ⟨v, hv⟩) ⟨v, hv⟩)
    else none
  have hfv_supp : ∀ v, (fv v).isSome ↔ (v ∈ V₁ ∧ v ∉ setV3 (G := G) F₃) := fun v => by
    dsimp only [fv]; by_cases hv : v ∈ W₁
    · simp only [hv, ↓reduceDIte]; split_ifs <;> simp [hv.1, hv.2]
    · simp only [hv, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true, false_iff]; exact hv
  have hfv_proper_G : ∀ e u v, G.ends e = s(u, v) → ∀ c₁ c₂, fv u = some c₁ → fv v = some c₂ → c₁ ≠ c₂ := by
    intro e u v he c₁ c₂ h1 h2
    have huW : u ∈ W₁ := by
      have h := (hfv_supp u).mp (by rw [h1]; rfl); exact h
    have hvW : v ∈ W₁ := by
      have h := (hfv_supp v).mp (by rw [h2]; rfl); exact h
    have hadj_G : GW₁.Adj ⟨u, huW⟩ ⟨v, hvW⟩ := ⟨e, he⟩
    have hadj_S : S₁.Adj ⟨u, huW⟩ ⟨v, hvW⟩ := Or.inl hadj_G
    dsimp only [fv] at h1 h2
    simp only [huW, ↓reduceDIte] at h1; simp only [hvW, ↓reduceDIte] at h2
    by_cases hug : ⟨u, huW⟩ ∈ W₁_good
    · have hvg : ⟨v, hvW⟩ ∈ W₁_good := (hgood_closed _ _ hadj_S).mp hug
      simp only [hug, ↓reduceDIte] at h1; simp only [hvg, ↓reduceDIte] at h2
      rw [← Option.some.inj h1, ← Option.some.inj h2]
      exact hφ _ _ hadj_S
    · have hvg : ⟨v, hvW⟩ ∉ W₁_good := fun h => hug ((hgood_closed _ _ hadj_S).mpr h)
      simp only [hug, ↓reduceDIte] at h1; simp only [hvg, ↓reduceDIte] at h2
      have hsu := hk4Set_spec ⟨u, huW⟩ hug
      have hv_in : ⟨v, hvW⟩ ∈ k4Set ⟨u, huW⟩ := isK4_closed hsu.1 _ hsu.2 _ hadj_S
      have hseq : k4Set ⟨v, hvW⟩ = k4Set ⟨u, huW⟩ := hk4Set_eq _ _ hug hv_in
      rw [← Option.some.inj h1, ← Option.some.inj h2, hseq]
      dsimp only [k4Col]; simp only [hsu.1, ↓reduceDIte]
      exact (k4_coloring (k4Set ⟨u, huW⟩) hsu.1).choose_spec.1 _ hsu.2 _ hv_in hadj_G
  have hgood : R₁.IsGoodPartialColoring W₁ fv := by
    refine ⟨?_, ?_, ?_⟩
    · intro v c hfc; exact (hfv_supp v).mp (by rw [hfc]; rfl)
    · intro e u v he c₁ c₂ h1 h2
      have huW : u ∈ W₁ := (hfv_supp u).mp (by rw [h1]; rfl)
      have hvW : v ∈ W₁ := (hfv_supp v).mp (by rw [h2]; rfl)
      have heG : G.ends e.1 = s(u, v) := by
        induction hg : G.ends e.1 using Sym2.ind with
        | _ a b =>
          have hsym : s(shrinkMap D a, shrinkMap D b) = s(u, v) := by simpa [R₁, graphR1, hg] using he
          rcases Sym2.eq_iff.mp hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have ha1 : a = u := by rw [← hsm.2.2.1 a ((hsm.2.2.2.1 a).mp (ha ▸ huW.1))]; exact ha
            have hb1 : b = v := by rw [← hsm.2.2.1 b ((hsm.2.2.2.1 b).mp (hb ▸ hvW.1))]; exact hb
            rw [ha1, hb1]
          · have ha1 : a = v := by rw [← hsm.2.2.1 a ((hsm.2.2.2.1 a).mp (ha ▸ hvW.1))]; exact ha
            have hb1 : b = u := by rw [← hsm.2.2.1 b ((hsm.2.2.2.1 b).mp (hb ▸ huW.1))]; exact hb
            rw [ha1, hb1]; exact Sym2.eq_swap
      exact hfv_proper_G e.1 u v heG c₁ c₂ h1 h2
    · intro xs hxs
      right
      intro c₀ cr h0 hlast
      have hlen := hxs.len_ge
      have h0W : xs[0]'(by omega) ∈ W₁ := (hfv_supp _).mp (by rw [h0]; rfl)
      have hrW : xs[xs.length - 1]'(by omega) ∈ W₁ := (hfv_supp _).mp (by rw [hlast]; rfl)
      have hM0r : M.Adj ⟨xs[0]'(by omega), h0W⟩ ⟨xs[xs.length - 1]'(by omega), hrW⟩ := ⟨xs, hxs, rfl, rfl⟩
      have hS0r : S₁.Adj ⟨xs[0]'(by omega), h0W⟩ ⟨xs[xs.length - 1]'(by omega), hrW⟩ := Or.inr hM0r
      dsimp only [fv] at h0 hlast
      simp only [h0W, ↓reduceDIte] at h0; simp only [hrW, ↓reduceDIte] at hlast
      by_cases h0g : ⟨xs[0]'(by omega), h0W⟩ ∈ W₁_good
      · have hrg : ⟨xs[xs.length - 1]'(by omega), hrW⟩ ∈ W₁_good := (hgood_closed _ _ hS0r).mp h0g
        simp only [h0g, ↓reduceDIte] at h0; simp only [hrg, ↓reduceDIte] at hlast
        left; rw [← Option.some.inj h0, ← Option.some.inj hlast]
        exact hφ _ _ hS0r
      · have hrg : ⟨xs[xs.length - 1]'(by omega), hrW⟩ ∉ W₁_good := fun h => h0g ((hgood_closed _ _ hS0r).mpr h)
        simp only [h0g, ↓reduceDIte] at h0; simp only [hrg, ↓reduceDIte] at hlast
        have hs0 := hk4Set_spec ⟨xs[0]'(by omega), h0W⟩ h0g
        have hr_in : ⟨xs[xs.length - 1]'(by omega), hrW⟩ ∈ k4Set ⟨xs[0]'(by omega), h0W⟩ :=
          isK4_closed hs0.1 _ hs0.2 _ hS0r
        have hseq : k4Set ⟨xs[xs.length - 1]'(by omega), hrW⟩ = k4Set ⟨xs[0]'(by omega), h0W⟩ :=
          hk4Set_eq _ _ h0g hr_in
        rw [← Option.some.inj h0, ← Option.some.inj hlast, hseq]
        dsimp only [k4Col]; simp only [hs0.1, ↓reduceDIte]
        rcases (k4_coloring (k4Set ⟨xs[0]'(by omega), h0W⟩) hs0.1).choose_spec.2 xs hxs h0W hrW hs0.2 with hne | ⟨j, hj, h3, h3r, hodd, hjW, hjG, hjcol⟩
        · exact Or.inl hne
        · right
          refine ⟨j, hj, h3, h3r, hodd, ?_⟩
          dsimp only [fv]; simp only [hjW, hjG, ↓reduceDIte, hjcol]
  obtain ⟨fe, hfe⟩ := R₁.lemma3_good_coloring hR1_loop hR1_deg2 W₁ hR1_W1 fv hgood
  exact ⟨fv, fe, hfv_supp, hfv_proper_G, hfe⟩

/-! ### 4. Stages 3 and 4: Coloring bad odd cycles and bad paths on side 1 -/

private lemma exists_fin3_avoiding_two_opt (a b : Option (Fin 3)) :
    ∃ c : Fin 3, (∀ x, a = some x → c ≠ x) ∧ (∀ y, b = some y → c ≠ y) := by
  cases a with
  | none =>
    cases b with
    | none => exact ⟨0, by simp, by simp⟩
    | some y =>
      fin_cases y
      · exact ⟨1, by simp, by decide⟩
      · exact ⟨0, by simp, by decide⟩
      · exact ⟨0, by simp, by decide⟩
  | some x =>
    cases b with
    | none =>
      fin_cases x
      · exact ⟨1, by decide, by simp⟩
      · exact ⟨0, by decide, by simp⟩
      · exact ⟨0, by decide, by simp⟩
    | some y =>
      fin_cases x <;> fin_cases y <;> first | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩

private lemma exists_fin3_ne_two (a b : Fin 3) : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  obtain ⟨c, hc1, hc2⟩ := exists_fin3_avoiding_two_opt (some a) (some b)
  exact ⟨c, hc1 a rfl, hc2 b rfl⟩

/-- For any vertex `v ∈ V₁ ∩ V₃` with `G.subDegree F₁ v = 1`, `v` has a unique incident edge
`ev` in `R₁`, `ev` crosses from `v` to `V₁ᶜ`, and `ev` has at most `1` adjacent edge in `R₁`. -/
private lemma R1_deg1_edge_props {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃)
    {v : V} (hv1 : v ∈ V₁) (hv3 : v ∈ setV3 (G := G) F₃) (hdeg1 : G.subDegree F₁ v = 1) :
    ∃ ev : {e : E // e ∈ F₁},
      v ∈ (graphR1 D).ends ev ∧
      v ∈ G.ends ev.1 ∧
      (∀ e : {e : E // e ∈ F₁}, v ∈ (graphR1 D).ends e → e = ev) ∧
      (∀ e : {e : E // e ∈ F₁}, v ∈ G.ends e.1 → e = ev) ∧
      (∀ w ∈ (graphR1 D).ends ev, w ∈ V₁ → w = v) ∧
      (∀ w ∈ G.ends ev.1, w ∈ V₁ → w = v) ∧
      (Finset.univ.filter fun e : {e : E // e ∈ F₁} =>
        e ≠ ev ∧ ∃ z : V, z ∈ (graphR1 D).ends e ∧ z ∈ (graphR1 D).ends ev).card ≤ 1 := by
  classical
  have hsm := shrinkMap_props D
  have hR1 := graphR1_props D
  rw [G.subDegree_eq_card_filter] at hdeg1
  obtain ⟨e₀, he₀_f⟩ := Finset.card_pos.mp (by omega : 0 < (F₁.filter fun e => v ∈ G.ends e).card)
  obtain ⟨he₀_F1, hv_e₀⟩ := Finset.mem_filter.mp he₀_f
  let ev : {e : E // e ∈ F₁} := ⟨e₀, he₀_F1⟩
  have huniq_G : ∀ e : {e : E // e ∈ F₁}, v ∈ G.ends e.1 → e = ev := fun e hve =>
    Subtype.ext (Finset.card_le_one.mp hdeg1.le e.1 (Finset.mem_filter.mpr ⟨e.2, hve⟩) e₀ he₀_f)
  have hv_R1_iff : ∀ e : {e : E // e ∈ F₁}, v ∈ (graphR1 D).ends e ↔ v ∈ G.ends e.1 := fun e => by
    simp only [graphR1, Sym2.mem_map]
    constructor
    · rintro ⟨u, hue, hsu⟩
      have hu1 : u ∈ V₁ := (hsm.2.2.2.1 u).mp (hsu ▸ hv1)
      rw [hsm.2.2.1 u hu1] at hsu; exact hsu ▸ hue
    · intro hve; exact ⟨v, hve, hsm.2.2.1 v hv1⟩
  have huniq_R1 : ∀ e : {e : E // e ∈ F₁}, v ∈ (graphR1 D).ends e → e = ev :=
    fun e hve => huniq_G e ((hv_R1_iff e).mp hve)
  obtain ⟨u, hu_G⟩ := G.ends_eq_otherEnd_any hv_e₀
  have hu_nV1 : u ∉ V₁ := fun hu1 => (V3_F12_cross D hv3 (Finset.mem_union_left _ he₀_F1) hv_e₀ hu_G).mp hu1 hv1
  have hsu_nV1 : shrinkMap D u ∉ V₁ := fun h => hu_nV1 ((hsm.2.2.2.1 u).mp h)
  have hev_R1 : (graphR1 D).ends ev = s(v, shrinkMap D u) := by
    simp [graphR1, ev, hu_G, hsm.2.2.1 v hv1]
  refine ⟨ev, (hv_R1_iff ev).mpr hv_e₀, hv_e₀, huniq_R1, huniq_G, ?_, ?_, ?_⟩
  · intro w hw hw1; rw [hev_R1, Sym2.mem_iff] at hw
    rcases hw with rfl | rfl; rfl; exact absurd hw1 hsu_nV1
  · intro w hw hw1; rw [hu_G, Sym2.mem_iff] at hw
    rcases hw with rfl | rfl; rfl; exact absurd hw1 hu_nV1
  · -- Any edge `e ≠ ev` sharing a vertex with `ev` in `R₁` MUST contain `shrinkMap D u`!
    have hsub : (Finset.univ.filter fun e : {e : E // e ∈ F₁} =>
        e ≠ ev ∧ ∃ z : V, z ∈ (graphR1 D).ends e ∧ z ∈ (graphR1 D).ends ev) ⊆
        (Finset.univ.filter fun e : {e : E // e ∈ F₁} => shrinkMap D u ∈ (graphR1 D).ends e).erase ev := by
      intro e he
      obtain ⟨hne, z, hze, hzev⟩ := (Finset.mem_filter.mp he).2
      rw [hev_R1, Sym2.mem_iff] at hzev
      rcases hzev with rfl | rfl
      · exact absurd (huniq_R1 e hze) hne
      · exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hze⟩⟩
    have hmem_u : ev ∈ Finset.univ.filter fun e : {e : E // e ∈ F₁} => shrinkMap D u ∈ (graphR1 D).ends e :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev_R1 ▸ Sym2.mem_mk_right _ _⟩
    have hdeg_u := hR1.2.1 (shrinkMap D u)
    rw [(graphR1 D).degree_eq_card_filter] at hdeg_u
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hmem_u] at hle
    omega

/-- Recoloring a single `R₁`-edge `ev` (incident to `v ∈ V₁ ∩ V₃` with `deg_{F₁}(v) = 1`)
to avoid a given color `c` while preserving properness of `fe` on `R₁`. -/
private lemma recolor_deg1_single {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃)
    (fe : {e : E // e ∈ F₁} → Fin 3)
    (hfe : ∀ e₁ e₂ : {e : E // e ∈ F₁}, e₁ ≠ e₂ →
      (∃ z : V, z ∈ (graphR1 D).ends e₁ ∧ z ∈ (graphR1 D).ends e₂) → fe e₁ ≠ fe e₂)
    {ev : {e : E // e ∈ F₁}}
    (hadj_le1 : (Finset.univ.filter fun e : {e : E // e ∈ F₁} =>
      e ≠ ev ∧ ∃ z : V, z ∈ (graphR1 D).ends e ∧ z ∈ (graphR1 D).ends ev).card ≤ 1)
    (c : Fin 3) :
    ∃ fe' : {e : E // e ∈ F₁} → Fin 3,
      (∀ e, e ≠ ev → fe' e = fe e) ∧
      fe' ev ≠ c ∧
      (∀ e₁ e₂ : {e : E // e ∈ F₁}, e₁ ≠ e₂ →
        (∃ z : V, z ∈ (graphR1 D).ends e₁ ∧ z ∈ (graphR1 D).ends e₂) → fe' e₁ ≠ fe' e₂) := by
  classical
  let adjS := Finset.univ.filter fun e : {e : E // e ∈ F₁} =>
    e ≠ ev ∧ ∃ z : V, z ∈ (graphR1 D).ends e ∧ z ∈ (graphR1 D).ends ev
  have hadjS_le1 : adjS.card ≤ 1 := by convert hadj_le1
  let forb : Finset (Fin 3) := insert c (adjS.image fe)
  have hcard : forb.card ≤ 2 := by
    have h1 := Finset.card_insert_le c (adjS.image fe)
    have h2 := Finset.card_image_le (f := fe) (s := adjS)
    change (insert c (adjS.image fe)).card ≤ 2
    omega
  have hlt : forb.card < (Finset.univ : Finset (Fin 3)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨col, _, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hcol_ne_c : col ≠ c := fun h => hcol (h ▸ Finset.mem_insert_self _ _)
  have hcol_ne_adj : ∀ e ∈ adjS, col ≠ fe e := fun e he h =>
    hcol (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e, he, h.symm⟩))
  let fe' := Function.update fe ev col
  refine ⟨fe', fun e hne => Function.update_of_ne hne col fe, by simpa [fe'] using hcol_ne_c, ?_⟩
  intro e₁ e₂ hne hinc
  dsimp only [fe']
  by_cases h1 : e₁ = ev
  · subst h1
    have h2 : e₂ ≠ e₁ := hne.symm
    rw [Function.update_self, Function.update_of_ne h2]
    exact hcol_ne_adj e₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, by rcases hinc with ⟨z, hz1, hz2⟩; exact ⟨z, hz2, hz1⟩⟩)
  · by_cases h2 : e₂ = ev
    · subst h2
      rw [Function.update_of_ne h1, Function.update_self]
      exact (hcol_ne_adj e₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hinc⟩)).symm
    · rw [Function.update_of_ne h1, Function.update_of_ne h2]
      exact hfe e₁ e₂ hne hinc

/-- Kostochka's simultaneous 2-vertex + 1-edge + 2-recolored-`F₁`-edge step (used in EVERY step of
Stage 3 and in the `(v₄, v₃)` step of Stage 4!). -/
private lemma recolor_deg1_pair {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃)
    (fe : {e : E // e ∈ F₁} → Fin 3)
    (hfe : ∀ e₁ e₂ : {e : E // e ∈ F₁}, e₁ ≠ e₂ →
      (∃ z : V, z ∈ (graphR1 D).ends e₁ ∧ z ∈ (graphR1 D).ends e₂) → fe e₁ ≠ fe e₂)
    {ev ew : {e : E // e ∈ F₁}} (hne_ew : ev ≠ ew)
    (hadj_v : (Finset.univ.filter fun e : {e : E // e ∈ F₁} =>
      e ≠ ev ∧ ∃ z : V, z ∈ (graphR1 D).ends e ∧ z ∈ (graphR1 D).ends ev).card ≤ 1)
    (hadj_w : (Finset.univ.filter fun e : {e : E // e ∈ F₁} =>
      e ≠ ew ∧ ∃ z : V, z ∈ (graphR1 D).ends e ∧ z ∈ (graphR1 D).ends ew).card ≤ 1)
    (forbV : Option (Fin 3)) :
    ∃ (cv cw ce : Fin 3) (fe' : {e : E // e ∈ F₁} → Fin 3),
      cv ≠ cw ∧ ce ≠ cv ∧ ce ≠ cw ∧
      (∀ a, forbV = some a → cv ≠ a) ∧
      (∀ e, e ≠ ev → e ≠ ew → fe' e = fe e) ∧
      fe' ev = cw ∧ fe' ew = cv ∧
      (∀ e₁ e₂ : {e : E // e ∈ F₁}, e₁ ≠ e₂ →
        (∃ z : V, z ∈ (graphR1 D).ends e₁ ∧ z ∈ (graphR1 D).ends e₂) → fe' e₁ ≠ fe' e₂) := by
  classical
  let adjV := Finset.univ.filter fun e : {e : E // e ∈ F₁} =>
    e ≠ ev ∧ ∃ z : V, z ∈ (graphR1 D).ends e ∧ z ∈ (graphR1 D).ends ev
  let adjW := Finset.univ.filter fun e : {e : E // e ∈ F₁} =>
    e ≠ ew ∧ ∃ z : V, z ∈ (graphR1 D).ends e ∧ z ∈ (graphR1 D).ends ew
  by_cases hshare : ∃ z : V, z ∈ (graphR1 D).ends ev ∧ z ∈ (graphR1 D).ends ew
  · -- Case 1: `ev` and `ew` share a vertex in `R₁`, so `adjV = {ew}` and `adjW = {ev}`!
    have hadjV_only : ∀ e ∈ adjV, e = ew := fun e he =>
      Finset.card_le_one.mp hadj_v e he ew (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_ew.symm, by rcases hshare with ⟨z, h1, h2⟩; exact ⟨z, h2, h1⟩⟩)
    have hadjW_only : ∀ e ∈ adjW, e = ev := fun e he =>
      Finset.card_le_one.mp hadj_w e he ev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_ew, hshare⟩)
    obtain ⟨cv, hcv_forb, _⟩ := exists_fin3_avoiding_two_opt forbV none
    obtain ⟨cw, hcw_ne, _⟩ := exists_fin3_ne_two cv cv
    obtain ⟨ce, hce_v, hce_w⟩ := exists_fin3_ne_two cv cw
    let fe' := Function.update (Function.update fe ev cw) ew cv
    refine ⟨cv, cw, ce, fe', hcw_ne.symm, hce_v, hce_w, hcv_forb,
      fun e h1 h2 => by simp [fe', h1, h2],
      by simp [fe', hne_ew], by simp [fe'], ?_⟩
    intro e₁ e₂ hne hinc
    by_cases h1w : e₁ = ew
    · subst h1w
      have h2v : e₂ = ev := hadjW_only e₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, by rcases hinc with ⟨z, h1, h2⟩; exact ⟨z, h2, h1⟩⟩)
      subst h2v; simp [fe', hne_ew, hcw_ne.symm]
    · by_cases h2w : e₂ = ew
      · subst h2w
        have h1v : e₁ = ev := hadjW_only e₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hinc⟩)
        subst h1v; simp [fe', hne_ew, hcw_ne]
      · by_cases h1v : e₁ = ev
        · subst h1v
          exact absurd (hadjV_only e₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, by rcases hinc with ⟨z, h1, h2⟩; exact ⟨z, h2, h1⟩⟩)) h2w
        · by_cases h2v : e₂ = ev
          · subst h2v
            exact absurd (hadjV_only e₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hinc⟩)) h1w
          · simp only [fe', Function.update_of_ne h1w, Function.update_of_ne h2w,
              Function.update_of_ne h1v, Function.update_of_ne h2v]
            exact hfe e₁ e₂ hne hinc
  · -- Case 2: `ev` and `ew` do NOT share any vertex in `R₁`!
    let colOpt (s : Finset {e : E // e ∈ F₁}) : Option (Fin 3) :=
      if h : s.Nonempty then some (fe h.choose) else none
    have hcolOpt_eq : ∀ {s : Finset {e : E // e ∈ F₁}}, s.card ≤ 1 → ∀ e ∈ s, colOpt s = some (fe e) := by
      intro s hs e he
      have hne : s.Nonempty := ⟨e, he⟩
      dsimp only [colOpt]; simp only [hne, ↓reduceDIte]
      congr 1; exact congrArg fe (Finset.card_le_one.mp hs hne.choose hne.choose_spec e he)
    obtain ⟨cv, hcv_forb, hcv_w⟩ := exists_fin3_avoiding_two_opt forbV (colOpt adjW)
    obtain ⟨cw, hcw_v, hcw_adjv⟩ := exists_fin3_avoiding_two_opt (some cv) (colOpt adjV)
    obtain ⟨ce, hce_v, hce_w⟩ := exists_fin3_ne_two cv cw
    let fe' := Function.update (Function.update fe ev cw) ew cv
    refine ⟨cv, cw, ce, fe', (hcw_v cv rfl).symm, hce_v, hce_w, hcv_forb,
      fun e h1 h2 => by simp [fe', h1, h2],
      by simp [fe', hne_ew], by simp [fe'], ?_⟩
    intro e₁ e₂ hne hinc
    by_cases h1w : e₁ = ew
    · subst h1w
      have h2v : e₂ ≠ ev := fun h => hshare (by subst h; rcases hinc with ⟨z, h1, h2⟩; exact ⟨z, h2, h1⟩)
      simp only [fe', Function.update_self, Function.update_of_ne hne.symm, Function.update_of_ne h2v]
      exact hcv_w (fe e₂) (hcolOpt_eq hadj_w e₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, by rcases hinc with ⟨z, h1, h2⟩; exact ⟨z, h2, h1⟩⟩))
    · by_cases h2w : e₂ = ew
      · subst h2w
        have h1v : e₁ ≠ ev := fun h => hshare (by subst h; exact hinc)
        simp only [fe', Function.update_self, Function.update_of_ne h1w, Function.update_of_ne h1v]
        exact (hcv_w (fe e₁) (hcolOpt_eq hadj_w e₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1w, hinc⟩))).symm
      · by_cases h1v : e₁ = ev
        · subst h1v
          simp only [fe', Function.update_of_ne h1w, Function.update_of_ne h2w,
            Function.update_self, Function.update_of_ne hne.symm]
          exact hcw_adjv (fe e₂) (hcolOpt_eq hadj_v e₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, by rcases hinc with ⟨z, h1, h2⟩; exact ⟨z, h2, h1⟩⟩))
        · by_cases h2v : e₂ = ev
          · subst h2v
            simp only [fe', Function.update_of_ne h1w, Function.update_of_ne h2w,
              Function.update_of_ne h1v, Function.update_self]
            exact (hcw_adjv (fe e₁) (hcolOpt_eq hadj_v e₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1v, hinc⟩))).symm
          · simp only [fe', Function.update_of_ne h1w, Function.update_of_ne h2w,
              Function.update_of_ne h1v, Function.update_of_ne h2v]
            exact hfe e₁ e₂ hne hinc

/-- State carried through Stages 2 → 3 → 4 on side 1 `(V₁, F₁)` in `Fin 3`. -/
private structure HalfColorState {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃) where
  fv : V → Option (Fin 3)
  fe1 : {e : E // e ∈ F₁} → Fin 3
  fe3 : E → Option (Fin 3)
  fv_sub_V1 : ∀ v c, fv v = some c → v ∈ V₁
  fe1_proper_R1 : ∀ e₁ e₂ : {e : E // e ∈ F₁}, e₁ ≠ e₂ →
    (∃ z : V, z ∈ (graphR1 D).ends e₁ ∧ z ∈ (graphR1 D).ends e₂) → fe1 e₁ ≠ fe1 e₂
  fe1_compat_fv : ∀ v e c, v ∈ (graphR1 D).ends e → fv v = some c → fe1 e ≠ c
  fv_proper_G : ∀ e u v, G.ends e = s(u, v) → ∀ c₁ c₂, fv u = some c₁ → fv v = some c₂ → c₁ ≠ c₂
  fe3_sub_F3 : ∀ e c, fe3 e = some c → e ∈ F₃
  fe3_in_V1 : ∀ e c, fe3 e = some c → ∀ w ∈ G.ends e, w ∈ V₁
  fe3_compat_fv : ∀ v e c₁ c₂, v ∈ G.ends e → fv v = some c₁ → fe3 e = some c₂ → c₁ ≠ c₂
  fe3_proper : ∀ e₁ e₂ c₁ c₂, e₁ ≠ e₂ → (∃ v, v ∈ G.ends e₁ ∧ v ∈ G.ends e₂) →
    fe3 e₁ = some c₁ → fe3 e₂ = some c₂ → c₁ ≠ c₂
  fe3_compat_fe1 : ∀ (e₁ : {e : E // e ∈ F₁}) (e₃ : E) (c₃ : Fin 3),
    (∃ v, v ∈ G.ends e₁.1 ∧ v ∈ G.ends e₃) → fe3 e₃ = some c₃ → fe1 e₁ ≠ c₃

/-- Every edge of `G(V₁)` incident to a vertex `v ∈ V₁` of an odd cycle `C` (`C.side = true`)
belongs to `C.es` (because `C` already uses 2 internal edges at `v` and `D.opt.deg1` bounds internal
degree by 2). -/
private lemma oddCycle_int_edges_only {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃)
    {C : BadOddCycle G V₁ π F₃} (hside : C.side = true)
    {e : E} {u v : V} (he : G.ends e = s(u, v)) (huC : u ∈ C.vs) (hv1 : v ∈ V₁) :
    e ∈ C.es := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp huC
  have hlen := C.len_ge; have heq := C.len_eq
  let j := (i + C.vs.length - 1) % C.vs.length
  have hj : j < C.vs.length := Nat.mod_lt _ (by omega)
  have hj_step : (j + 1) % C.vs.length = i := by
    dsimp only [j]; rw [Nat.mod_add_mod]
    have h1 : i + C.vs.length - 1 + 1 = i + C.vs.length := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hji : j ≠ i := fun h => by
    have h1 := hj_step; rw [h] at h1
    by_cases hlt : i + 1 < C.vs.length
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · have : i + 1 = C.vs.length := by omega
      rw [this, Nat.mod_self] at h1; omega
  let e₁ := C.es[i]'(by omega); let e₂ := C.es[j]'(by omega)
  have hne12 : e₁ ≠ e₂ := fun h =>
    hji (congrArg Fin.val (List.nodup_iff_injective_getElem.mp C.es_nodup
      (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) h)).symm
  have hu1 : C.vs[i]'hi ∈ V₁ := (C.vs_side _ (List.getElem_mem hi)).mpr hside
  have hall_C : ∀ (k : ℕ) (hk : k < C.vs.length), ∀ w ∈ G.ends (C.es[k]'(by omega)), w ∈ V₁ := fun k hk w hw => by
    rw [C.ends_ok k hk, Sym2.mem_iff] at hw
    rcases hw with rfl | rfl <;> exact (C.vs_side _ (List.getElem_mem _)).mpr hside
  by_contra hnot
  have hne1 : e ≠ e₁ := fun h => hnot (h ▸ List.getElem_mem _)
  have hne2 : e ≠ e₂ := fun h => hnot (h ▸ List.getElem_mem _)
  have hsub : ({e, e₁, e₂} : Finset E) ⊆ Finset.univ.filter fun f => C.vs[i]'hi ∈ G.ends f ∧ ∀ w ∈ G.ends f, w ∈ V₁ := by
    intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ Sym2.mem_mk_left _ _, fun w hw => ?_⟩
      rw [he, Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact hu1; exact hv1
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (C.ends_ok i hi) ▸ Sym2.mem_mk_left _ _, hall_C i hi⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (C.ends_ok j hj) ▸ by simp [hj_step], hall_C j hj⟩
  have h3 : ({e, e₁, e₂} : Finset E).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne12]
  have := (Finset.card_le_card hsub).trans (D.opt.deg1 _ hu1); omega

/-- Every edge of `G(V₁)` incident to a vertex `u` of a bad path `P` (`P.side = true`) belongs
to `{P.e₁₂, P.e₂₃, P.e₃₄, P.e₄₁}`. -/
private lemma badPath_int_edges_only {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃)
    {P : BadPath G V₁ π F₁ F₂ F₃} (hside : P.side = true)
    {e : E} {u v : V} (he : G.ends e = s(u, v))
    (huP : u ∈ [P.v₁, P.v₂, P.v₃, P.v₄]) (hv1 : v ∈ V₁) :
    e ∈ [P.e₁₂, P.e₂₃, P.e₃₄, P.e₄₁] := by
  have hndE := P.edges_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndE
  have hV1 : ∀ w ∈ [P.v₁, P.v₂, P.v₃, P.v₄], w ∈ V₁ := fun w hw => (P.v_side w hw).mpr hside
  have h2of : ∀ (a : V) (e₁ e₂ : E), a ∈ V₁ → e₁ ≠ e₂ →
      a ∈ G.ends e₁ → a ∈ G.ends e₂ →
      (∀ w ∈ G.ends e₁, w ∈ V₁) → (∀ w ∈ G.ends e₂, w ∈ V₁) →
      G.ends e = s(a, v) → e = e₁ ∨ e = e₂ := by
    intro a e₁ e₂ ha hne12 ha1 ha2 hall1 hall2 hea
    by_contra hnot; push Not at hnot
    have hsub : ({e, e₁, e₂} : Finset E) ⊆ Finset.univ.filter fun f => a ∈ G.ends f ∧ ∀ w ∈ G.ends f, w ∈ V₁ := by
      intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hea ▸ Sym2.mem_mk_left _ _, fun w hw => ?_⟩
        rw [hea, Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact ha; exact hv1
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1, hall1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2, hall2⟩
    have h3 : ({e, e₁, e₂} : Finset E).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hnot.1, hnot.2]), Finset.card_pair hne12]
    have := (Finset.card_le_card hsub).trans (D.opt.deg1 a ha); omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at huP ⊢
  rcases huP with rfl | rfl | rfl | rfl
  · rcases h2of P.v₁ P.e₁₂ P.e₄₁ (hV1 _ (by simp)) hndE.1.2.2 (P.e₁₂_ends ▸ Sym2.mem_mk_left _ _) (P.e₄₁_ends ▸ Sym2.mem_mk_right _ _)
      (fun w hw => by rw [P.e₁₂_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hV1 _ (by simp))
      (fun w hw => by rw [P.e₄₁_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hV1 _ (by simp)) he with rfl | rfl <;> simp
  · rcases h2of P.v₂ P.e₁₂ P.e₂₃ (hV1 _ (by simp)) hndE.1.1 (P.e₁₂_ends ▸ Sym2.mem_mk_right _ _) (P.e₂₃_ends ▸ Sym2.mem_mk_left _ _)
      (fun w hw => by rw [P.e₁₂_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hV1 _ (by simp))
      (fun w hw => by rw [P.e₂₃_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hV1 _ (by simp)) he with rfl | rfl <;> simp
  · rcases h2of P.v₃ P.e₂₃ P.e₃₄ (hV1 _ (by simp)) hndE.2.1.1 (P.e₂₃_ends ▸ Sym2.mem_mk_right _ _) (P.e₃₄_ends ▸ Sym2.mem_mk_left _ _)
      (fun w hw => by rw [P.e₂₃_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hV1 _ (by simp))
      (fun w hw => by rw [P.e₃₄_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hV1 _ (by simp)) he with rfl | rfl <;> simp
  · rcases h2of P.v₄ P.e₃₄ P.e₄₁ (hV1 _ (by simp)) hndE.2.2.1 (P.e₃₄_ends ▸ Sym2.mem_mk_right _ _) (P.e₄₁_ends ▸ Sym2.mem_mk_left _ _)
      (fun w hw => by rw [P.e₃₄_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hV1 _ (by simp))
      (fun w hw => by rw [P.e₄₁_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact hV1 _ (by simp)) he with rfl | rfl <;> simp

/-- Stage 3 on a single odd cycle `C ∈ D.oddCycles` (`C.side = true`): colors all vertices of `C`
and all matching edges `C.es[2j]` (`1 ≤ j ≤ t`) while recoloring only `F₁`-edges incident to `C`. -/
private lemma stage3_process_oddCycle {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃)
    (st : HalfColorState D)
    {C : BadOddCycle G V₁ π F₃} (hC : C ∈ D.oddCycles) (hside : C.side = true)
    (hfresh_v : ∀ v ∈ C.vs, st.fv v = none)
    (hfresh_e : ∀ v ∈ C.vs, ∀ e c, v ∈ G.ends e → st.fe3 e = some c → False) :
    ∃ st' : HalfColorState D,
      (∀ v, v ∉ C.vs → st'.fv v = st.fv v) ∧
      (∀ v ∈ C.vs, (st'.fv v).isSome) ∧
      (∀ e, e ∉ C.es → st'.fe3 e = st.fe3 e) ∧
      (∀ (k : ℕ) (hk : k < C.es.length),
        (st'.fe3 (C.es[k]'hk)).isSome ↔ (2 ≤ k ∧ k % 2 = 0)) := by
  classical
  have hlen_ge := C.len_ge; have hlen_odd := C.len_odd; have hlen_eq := C.len_eq
  let t : ℕ := C.vs.length / 2
  have ht_eq : C.vs.length = 2 * t + 1 := by omega
  have ht_ge1 : 1 ≤ t := by omega
  -- Helper: unique `R₁`-edge at any `v ∈ C.vs`!
  have hV1_C : ∀ v ∈ C.vs, v ∈ V₁ := fun v hv => (C.vs_side v hv).mpr hside
  have hV3_C : ∀ v ∈ C.vs, v ∈ setV3 (G := G) F₃ := fun v hv => (mem_setV3_iff D v).mpr (Or.inl ⟨C, hC, hv⟩)
  have hdeg1_C : ∀ v ∈ C.vs, G.subDegree F₁ v = 1 := fun v hv => (D.oddCycle_deg1 C hC v hv).1
  -- Inductive loop over `r = 0, ..., t`: after `r` steps, pairs `0..r-1` (indices `2..2r+1` mod `2t+1`)
  -- and edges `C.es[2], C.es[4], ..., C.es[2r]` are colored!
  let idxSet (r : ℕ) : Set V := {v | ∃ m < 2 * r, v = C.vs[(m + 2) % C.vs.length]'(Nat.mod_lt _ (by omega))}
  let edgeIdxSet (r : ℕ) : Set E := {e | ∃ (j : ℕ) (hj : j < r) (hje : 2 * j + 2 < C.es.length), e = C.es[2 * j + 2]'hje}
  have hloop_r : ∀ (r : ℕ) (hr : r ≤ t),
      ∃ st_r : HalfColorState D,
        (∀ v, v ∉ idxSet r → st_r.fv v = st.fv v) ∧
        (∀ v, v ∈ idxSet r → (st_r.fv v).isSome) ∧
        (∀ e, e ∉ edgeIdxSet r → st_r.fe3 e = st.fe3 e) ∧
        (∀ e, e ∈ edgeIdxSet r → (st_r.fe3 e).isSome) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨st, fun _ _ => rfl, ?_, fun _ _ => rfl, ?_⟩
      · rintro _ ⟨m, hm, _⟩; omega
      · rintro _ ⟨j, hj, _, _⟩; omega
    | succ r ih =>
      intro hr
      obtain ⟨cur, hfv_out, hfv_in, hfe3_out, hfe3_in⟩ := ih (by omega)
      let ia := 2 * r + 2
      let ib := (2 * r + 3) % C.vs.length
      have hia : ia < C.vs.length := by omega
      have hib : ib < C.vs.length := Nat.mod_lt _ (by omega)
      let va := C.vs[ia]'hia
      let vb := C.vs[ib]'hib
      let eab := C.es[ia]'(by omega)
      have hia_ne_ib : ia ≠ ib := by
        dsimp only [ia, ib]
        by_cases hlt : 2 * r + 3 < C.vs.length
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have : 2 * r + 3 = C.vs.length := by omega
          rw [this, Nat.mod_self]; omega
      have hva_ne_vb : va ≠ vb := fun h =>
        hia_ne_ib (congrArg Fin.val (List.nodup_iff_injective_getElem.mp C.vs_nodup
          (a₁ := ⟨ia, hia⟩) (a₂ := ⟨ib, hib⟩) h))
      have heab_ends : G.ends eab = s(va, vb) := C.ends_ok ia hia
      have hva_not_idx : va ∉ idxSet r := by
        rintro ⟨m, hm, heq⟩
        have hlt : m + 2 < C.vs.length := by omega
        simp only [Nat.mod_eq_of_lt hlt] at heq
        have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp C.vs_nodup
          (a₁ := ⟨ia, hia⟩) (a₂ := ⟨m + 2, hlt⟩) heq)
        dsimp at this; omega
      have hvb_not_idx : vb ∉ idxSet r := by
        rintro ⟨m, hm, heq⟩
        have hlt : m + 2 < C.vs.length := by omega
        simp only [Nat.mod_eq_of_lt hlt] at heq
        have hidx := congrArg Fin.val (List.nodup_iff_injective_getElem.mp C.vs_nodup
          (a₁ := ⟨ib, hib⟩) (a₂ := ⟨m + 2, hlt⟩) heq)
        dsimp only [ib] at hidx
        by_cases hlt2 : 2 * r + 3 < C.vs.length
        · rw [Nat.mod_eq_of_lt hlt2] at hidx; omega
        · have : 2 * r + 3 = C.vs.length := by omega
          rw [this, Nat.mod_self] at hidx; omega
      have hva_none : cur.fv va = none := (hfv_out va hva_not_idx).trans (hfresh_v va (List.getElem_mem hia))
      have hvb_none : cur.fv vb = none := (hfv_out vb hvb_not_idx).trans (hfresh_v vb (List.getElem_mem hib))
      -- Neither `va` nor `vb` has any `cur.fe3`-colored incident edge yet!
      have hno_fe3 : ∀ u ∈ ({va, vb} : Finset V), ∀ e c, u ∈ G.ends e → cur.fe3 e = some c → False := by
        intro u hu e c hue hce
        by_cases he_in : e ∈ edgeIdxSet r
        · obtain ⟨j, hj, hje, rfl⟩ := he_in
          have hendj := C.ends_ok (2 * j + 2) (by omega)
          rw [hendj, Sym2.mem_iff] at hue
          have hlt2 : 2 * j + 3 < C.vs.length := by omega
          simp only [Nat.mod_eq_of_lt hlt2] at hue
          have hu_in : u ∈ idxSet r := by
            rcases hue with rfl | rfl
            · exact ⟨2 * j, by omega, by simp [Nat.mod_eq_of_lt (by omega : 2 * j + 2 < C.vs.length)]⟩
            · exact ⟨2 * j + 1, by omega, by simp [Nat.mod_eq_of_lt hlt2]⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl; exact hva_not_idx hu_in; exact hvb_not_idx hu_in
        · rw [hfe3_out e he_in] at hce
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact hfresh_e va (List.getElem_mem hia) e c hue hce
          · exact hfresh_e vb (List.getElem_mem hib) e c hue hce
      -- Obtain `eva` and `evb` in `R₁` via `R1_deg1_edge_props`!
      obtain ⟨eva, heva_R1, heva_G, heva_uR1, heva_uG, heva_cR1, heva_cG, heva_adj⟩ :=
        R1_deg1_edge_props D (hV1_C va (List.getElem_mem hia)) (hV3_C va (List.getElem_mem hia)) (hdeg1_C va (List.getElem_mem hia))
      obtain ⟨evb, hevb_R1, hevb_G, hevb_uR1, hevb_uG, hevb_cR1, hevb_cG, hevb_adj⟩ :=
        R1_deg1_edge_props D (hV1_C vb (List.getElem_mem hib)) (hV3_C vb (List.getElem_mem hib)) (hdeg1_C vb (List.getElem_mem hib))
      have heva_ne_evb : eva ≠ evb := fun h =>
        hva_ne_vb (heva_cR1 vb (h ▸ hevb_R1) (hV1_C vb (List.getElem_mem hib))).symm
      -- Forbidden color for `va`: `cur.fv (C.vs[2 * r + 1])` (which is `none` if `r = 0`, and `some c` if `r ≥ 1`)!
      let forbA : Option (Fin 3) := cur.fv (C.vs[2 * r + 1]'(by omega))
      obtain ⟨ca, cb, ce, fe1', hca_ne_cb, hce_ne_ca, hce_ne_cb, hca_forb, hfe1'_eq, hfe1'_a, hfe1'_b, hfe1'_prop⟩ :=
        recolor_deg1_pair D cur.fe1 cur.fe1_proper_R1 heva_ne_evb heva_adj hevb_adj forbA
      -- Verify NO already-colored vertex in `cur.fv` is adjacent to `vb` in `G(V₁)` (and ONLY `C.vs[2r+1]` can be adjacent to `va`!)
      have hnb_va : ∀ w c, (∃ e, G.ends e = s(va, w)) → cur.fv w = some c → w = C.vs[2 * r + 1]'(by omega) := by
        intro w c ⟨e, he⟩ hcw
        have he_C := oddCycle_int_edges_only D hside he (List.getElem_mem hia) (cur.fv_sub_V1 w c hcw)
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he_C
        have hk' : k < C.vs.length := by omega
        have hendk := C.ends_ok k hk'
        rcases Sym2.eq_iff.mp (he.symm.trans hendk) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hkia : k = ia := (congrArg Fin.val (List.nodup_iff_injective_getElem.mp C.vs_nodup
            (a₁ := ⟨ia, hia⟩) (a₂ := ⟨k, hk'⟩) h1)).symm
          subst hkia; rw [h2] at hcw
          exact absurd hcw (by rw [hvb_none]; simp)
        · have hstep : (k + 1) % C.vs.length = ia := (congrArg Fin.val (List.nodup_iff_injective_getElem.mp C.vs_nodup
            (a₁ := ⟨ia, hia⟩) (a₂ := ⟨(k + 1) % C.vs.length, Nat.mod_lt _ (by omega)⟩) h1)).symm
          have hk_eq : k = 2 * r + 1 := by
            by_cases hlt : k + 1 < C.vs.length
            · rw [Nat.mod_eq_of_lt hlt] at hstep; omega
            · have : k + 1 = C.vs.length := by omega
              rw [this, Nat.mod_self] at hstep; omega
          subst hk_eq; exact h2
      have hnb_vb : ∀ w c, (∃ e, G.ends e = s(vb, w)) → cur.fv w = some c → False := by
        intro w c ⟨e, he⟩ hcw
        have he_C := oddCycle_int_edges_only D hside he (List.getElem_mem hib) (cur.fv_sub_V1 w c hcw)
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he_C
        have hk' : k < C.vs.length := by omega
        have hendk := C.ends_ok k hk'
        rcases Sym2.eq_iff.mp (he.symm.trans hendk) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hkib : k = ib := (congrArg Fin.val (List.nodup_iff_injective_getElem.mp C.vs_nodup
            (a₁ := ⟨ib, hib⟩) (a₂ := ⟨k, hk'⟩) h1)).symm
          subst hkib; rw [h2] at hcw
          -- `(ib + 1) % len` is EITHER `1` (if `r + 1 = t`, uncolored!) OR `2r + 4` (not in `idxSet r`, uncolored!)
          have hnot_idx : C.vs[(ib + 1) % C.vs.length]'(Nat.mod_lt _ (by omega)) ∉ idxSet r := by
            rintro ⟨m, hm, heq⟩
            have hlt : m + 2 < C.vs.length := by omega
            simp only [Nat.mod_eq_of_lt hlt] at heq
            have hidx := congrArg Fin.val (List.nodup_iff_injective_getElem.mp C.vs_nodup
              (a₁ := ⟨(ib + 1) % C.vs.length, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨m + 2, hlt⟩) heq)
            dsimp only [ib] at hidx
            by_cases hlt2 : 2 * r + 3 < C.vs.length
            · rw [Nat.mod_eq_of_lt hlt2] at hidx
              by_cases hlt3 : 2 * r + 4 < C.vs.length
              · rw [Nat.mod_eq_of_lt hlt3] at hidx; omega
              · have : 2 * r + 4 = C.vs.length := by omega
                rw [this, Nat.mod_self] at hidx; omega
            · have h23 : 2 * r + 3 = C.vs.length := by omega
              rw [h23, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : 1 < C.vs.length)] at hidx; omega
          rw [hfv_out _ hnot_idx, hfresh_v _ (List.getElem_mem _)] at hcw; cases hcw
        · have hstep : (k + 1) % C.vs.length = ib := (congrArg Fin.val (List.nodup_iff_injective_getElem.mp C.vs_nodup
            (a₁ := ⟨ib, hib⟩) (a₂ := ⟨(k + 1) % C.vs.length, Nat.mod_lt _ (by omega)⟩) h1)).symm
          have hkia : k = ia := by
            dsimp only [ib, ia] at hstep ⊢
            by_cases hlt : k + 1 < C.vs.length
            · rw [Nat.mod_eq_of_lt hlt] at hstep
              by_cases hlt2 : 2 * r + 3 < C.vs.length
              · rw [Nat.mod_eq_of_lt hlt2] at hstep; omega
              · have : 2 * r + 3 = C.vs.length := by omega
                rw [this, Nat.mod_self] at hstep; omega
            · have hk1 : k + 1 = C.vs.length := by omega
              rw [hk1, Nat.mod_self] at hstep
              by_cases hlt2 : 2 * r + 3 < C.vs.length
              · rw [Nat.mod_eq_of_lt hlt2] at hstep; omega
              · omega
          subst hkia; rw [h2, hva_none] at hcw; cases hcw
      let fv' := Function.update (Function.update cur.fv va (some ca)) vb (some cb)
      let fe3' := Function.update cur.fe3 eab (some ce)
      let nxt : HalfColorState D :=
        { fv := fv', fe1 := fe1', fe3 := fe3'
          fv_sub_V1 := fun v c h => by
            dsimp only [fv'] at h
            by_cases hvb : v = vb
            · subst hvb; exact hV1_C _ (List.getElem_mem hib)
            · rw [Function.update_of_ne hvb] at h
              by_cases hva : v = va
              · subst hva; exact hV1_C _ (List.getElem_mem hia)
              · rw [Function.update_of_ne hva] at h; exact cur.fv_sub_V1 v c h
          fe1_proper_R1 := hfe1'_prop
          fe1_compat_fv := fun v e c hve hvc => by
            have hv1 : v ∈ V₁ := by
              dsimp only [fv'] at hvc
              by_cases hvb : v = vb
              · subst hvb; exact hV1_C _ (List.getElem_mem hib)
              · rw [Function.update_of_ne hvb] at hvc
                by_cases hva : v = va
                · subst hva; exact hV1_C _ (List.getElem_mem hia)
                · rw [Function.update_of_ne hva] at hvc; exact cur.fv_sub_V1 v c hvc
            by_cases hvb : v = vb
            · subst hvb
              have he_eq : e = evb := hevb_uR1 e hve
              subst he_eq; simp only [fv', Function.update_self] at hvc
              rw [hfe1'_b, ← Option.some.inj hvc]; exact hca_ne_cb
            · by_cases hva : v = va
              · subst hva
                have he_eq : e = eva := heva_uR1 e hve
                subst he_eq; simp only [fv', Function.update_of_ne hvb, Function.update_self] at hvc
                rw [hfe1'_a, ← Option.some.inj hvc]; exact hca_ne_cb.symm
              · simp only [fv', Function.update_of_ne hvb, Function.update_of_ne hva] at hvc
                have he_nea : e ≠ eva := fun h => hva (heva_cR1 v (h ▸ hve) hv1)
                have he_neb : e ≠ evb := fun h => hvb (hevb_cR1 v (h ▸ hve) hv1)
                rw [hfe1'_eq e he_nea he_neb]
                exact cur.fe1_compat_fv v e c hve hvc
          fv_proper_G := fun e u v he c₁ c₂ h1 h2 => by
            have hstep_uv : ∀ (x y : V) (cx cy : Fin 3), G.ends e = s(x, y) → fv' x = some cx → fv' y = some cy →
                (x = va ∨ x = vb) → cx ≠ cy := by
              intro x y cx cy hxy hx hy hxab
              rcases hxab with rfl | rfl
              · simp only [fv', Function.update_of_ne hva_ne_vb, Function.update_self] at hx
                rw [← Option.some.inj hx]
                by_cases hyb : y = vb
                · subst hyb; simp only [fv', Function.update_self] at hy
                  rw [← Option.some.inj hy]; exact hca_ne_cb
                · have hya : y ≠ va := fun h => hloop e (by rw [hxy, h]; exact Sym2.mk_isDiag_iff.mpr rfl)
                  simp only [fv', Function.update_of_ne hyb, Function.update_of_ne hya] at hy
                  have hy_eq := hnb_va y cy ⟨e, hxy⟩ hy
                  exact hca_forb cy (by dsimp only [forbA]; rw [← hy_eq]; exact hy)
              · simp only [fv', Function.update_self] at hx
                rw [← Option.some.inj hx]
                by_cases hya : y = va
                · subst hya; simp only [fv', Function.update_of_ne hva_ne_vb, Function.update_self] at hy
                  rw [← Option.some.inj hy]; exact hca_ne_cb.symm
                · have hyb : y ≠ vb := fun h => hloop e (by rw [hxy, h]; exact Sym2.mk_isDiag_iff.mpr rfl)
                  simp only [fv', Function.update_of_ne hyb, Function.update_of_ne hya] at hy
                  exact False.elim (hnb_vb y cy ⟨e, hxy⟩ hy)
            by_cases hu : u = va ∨ u = vb
            · exact hstep_uv u v c₁ c₂ he h1 h2 hu
            · by_cases hv : v = va ∨ v = vb
              · exact (hstep_uv v u c₂ c₁ (he.trans Sym2.eq_swap) h2 h1 hv).symm
              · push Not at hu hv
                simp only [fv', Function.update_of_ne hu.2, Function.update_of_ne hu.1,
                  Function.update_of_ne hv.2, Function.update_of_ne hv.1] at h1 h2
                exact cur.fv_proper_G e u v he c₁ c₂ h1 h2
          fe3_sub_F3 := fun e c h => by
            dsimp only [fe3'] at h
            by_cases h1 : e = eab
            · subst h1; exact C.es_in_F3 _ (List.getElem_mem _)
            · rw [Function.update_of_ne h1] at h; exact cur.fe3_sub_F3 e c h
          fe3_in_V1 := fun e c h w hw => by
            dsimp only [fe3'] at h
            by_cases h1 : e = eab
            · subst h1; rw [heab_ends, Sym2.mem_iff] at hw
              rcases hw with rfl | rfl; exact hV1_C _ (List.getElem_mem hia); exact hV1_C _ (List.getElem_mem hib)
            · rw [Function.update_of_ne h1] at h; exact cur.fe3_in_V1 e c h w hw
          fe3_compat_fv := fun v e c₁ c₂ hve hvc hec => by
            by_cases heq : e = eab
            · subst heq
              simp only [fe3', Function.update_self] at hec; rw [← Option.some.inj hec]
              rw [heab_ends, Sym2.mem_iff] at hve
              rcases hve with rfl | rfl
              · simp only [fv', Function.update_of_ne hva_ne_vb, Function.update_self] at hvc
                rw [← Option.some.inj hvc]; exact hce_ne_ca.symm
              · simp only [fv', Function.update_self] at hvc
                rw [← Option.some.inj hvc]; exact hce_ne_cb.symm
            · simp only [fe3', Function.update_of_ne heq] at hec
              by_cases hvb : v = vb
              · subst hvb; exact False.elim (hno_fe3 vb (by simp) e c₂ hve hec)
              · by_cases hva : v = va
                · subst hva; exact False.elim (hno_fe3 va (by simp) e c₂ hve hec)
                · simp only [fv', Function.update_of_ne hvb, Function.update_of_ne hva] at hvc
                  exact cur.fe3_compat_fv v e c₁ c₂ hve hvc hec
          fe3_proper := fun e₁ e₂ c₁ c₂ hne hinc h1 h2 => by
            by_cases h1e : e₁ = eab
            · subst h1e; simp only [fe3', Function.update_of_ne hne.symm] at h2
              rcases hinc with ⟨v, hv1, hv2⟩; rw [heab_ends, Sym2.mem_iff] at hv1
              rcases hv1 with rfl | rfl
              · exact False.elim (hno_fe3 va (by simp) e₂ c₂ hv2 h2)
              · exact False.elim (hno_fe3 vb (by simp) e₂ c₂ hv2 h2)
            · by_cases h2e : e₂ = eab
              · subst h2e; simp only [fe3', Function.update_of_ne h1e] at h1
                rcases hinc with ⟨v, hv1, hv2⟩; rw [heab_ends, Sym2.mem_iff] at hv2
                rcases hv2 with rfl | rfl
                · exact False.elim (hno_fe3 va (by simp) e₁ c₁ hv1 h1)
                · exact False.elim (hno_fe3 vb (by simp) e₁ c₁ hv1 h1)
              · simp only [fe3', Function.update_of_ne h1e, Function.update_of_ne h2e] at h1 h2
                exact cur.fe3_proper e₁ e₂ c₁ c₂ hne hinc h1 h2
          fe3_compat_fe1 := fun e₁ e₃ c₃ hinc hc3 => by
            obtain ⟨v, hv1, hv3⟩ := hinc
            by_cases he3 : e₃ = eab
            · subst he3; simp only [fe3', Function.update_self] at hc3; rw [← Option.some.inj hc3]
              rw [heab_ends, Sym2.mem_iff] at hv3
              rcases hv3 with rfl | rfl
              · rw [heva_uG e₁ hv1, hfe1'_a]; exact hce_ne_cb.symm
              · rw [hevb_uG e₁ hv1, hfe1'_b]; exact hce_ne_ca.symm
            · simp only [fe3', Function.update_of_ne he3] at hc3
              have hv_V1 : v ∈ V₁ := cur.fe3_in_V1 e₃ c₃ hc3 v hv3
              have he1_nea : e₁ ≠ eva := fun h => by
                have hva : v = va := heva_cG v (h ▸ hv1) hv_V1
                exact hno_fe3 va (by simp) e₃ c₃ (hva ▸ hv3) hc3
              have he1_neb : e₁ ≠ evb := fun h => by
                have hvb : v = vb := hevb_cG v (h ▸ hv1) hv_V1
                exact hno_fe3 vb (by simp) e₃ c₃ (hvb ▸ hv3) hc3
              rw [hfe1'_eq e₁ he1_nea he1_neb]
              exact cur.fe3_compat_fe1 e₁ e₃ c₃ ⟨v, hv1, hv3⟩ hc3 }
      refine ⟨nxt, ?_, ?_, ?_, ?_⟩
      · intro v hv
        have hnea : v ≠ va := fun h => hv ⟨2 * r, by omega, by simpa [ia, Nat.mod_eq_of_lt hia] using h⟩
        have hneb : v ≠ vb := fun h => hv ⟨2 * r + 1, by omega, by simpa [ib] using h⟩
        have hnot_r : v ∉ idxSet r := fun ⟨m, hm, hm_eq⟩ => hv ⟨m, by omega, hm_eq⟩
        simp only [nxt, fv', Function.update_of_ne hneb, Function.update_of_ne hnea]
        exact hfv_out v hnot_r
      · intro v ⟨m, hm, hm_eq⟩
        by_cases hm_lt : m < 2 * r
        · have hne_a : v ≠ va := fun h => hva_not_idx ⟨m, hm_lt, h.symm.trans hm_eq⟩
          have hne_b : v ≠ vb := fun h => hvb_not_idx ⟨m, hm_lt, h.symm.trans hm_eq⟩
          simp only [nxt, fv', Function.update_of_ne hne_b, Function.update_of_ne hne_a]
          exact hfv_in v ⟨m, hm_lt, hm_eq⟩
        · have hcases : m = 2 * r ∨ m = 2 * r + 1 := by omega
          rcases hcases with rfl | rfl
          · have : v = va := by simpa [va, ia, Nat.mod_eq_of_lt hia] using hm_eq
            subst this; simp [nxt, fv', hva_ne_vb]
          · have : v = vb := by simpa [vb, ib] using hm_eq
            subst this; simp [nxt, fv']
      · intro e he
        have hne : e ≠ eab := fun h => he ⟨r, by omega, by omega, h⟩
        have hnot_r : e ∉ edgeIdxSet r := fun ⟨j, hj, hje, hj_eq⟩ => he ⟨j, by omega, hje, hj_eq⟩
        simp only [nxt, fe3', Function.update_of_ne hne]
        exact hfe3_out e hnot_r
      · intro e ⟨j, hj, hje, hj_eq⟩
        by_cases hj_lt : j < r
        · by_cases heq : e = eab
          · subst heq; simp [nxt, fe3']
          · simp only [nxt, fe3', Function.update_of_ne heq]; exact hfe3_in e ⟨j, hj_lt, hje, hj_eq⟩
        · have hjeq : j = r := by omega
          subst hjeq; rw [hj_eq]; simp [nxt, fe3', eab, ia]
  -- After Step `t`, ALL vertices of `C` EXCEPT `C.vs[1]` are colored! Now color `C.vs[1]` and recolor `e₁(C.vs[1])`!
  obtain ⟨mid, hmid_fv_out, hmid_fv_in, hmid_fe3_out, hmid_fe3_in⟩ := hloop_r t le_rfl
  let v₀ := C.vs[0]'(by omega)
  let v₁ := C.vs[1]'(by omega)
  let v₂ := C.vs[2]'(by omega)
  have hv1_not_idx : v₁ ∉ idxSet t := by
    rintro ⟨m, hm, heq⟩
    have hidx := congrArg Fin.val (List.nodup_iff_injective_getElem.mp C.vs_nodup
      (a₁ := ⟨1, by omega⟩) (a₂ := ⟨(m + 2) % C.vs.length, Nat.mod_lt _ (by omega)⟩) heq)
    dsimp only at hidx
    by_cases hlt : m + 2 < C.vs.length
    · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
    · have : m + 2 = C.vs.length := by omega
      rw [this, Nat.mod_self] at hidx; omega
  have hv0_in_idx : v₀ ∈ idxSet t :=
    ⟨2 * t - 1, by omega, by
      have h1 : 2 * t - 1 + 2 = C.vs.length := by omega
      simp [v₀, h1, Nat.mod_self]⟩
  have hv2_in_idx : v₂ ∈ idxSet t :=
    ⟨0, by omega, by simp [v₂, Nat.mod_eq_of_lt (by omega : 2 < C.vs.length)]⟩
  have hv1_none : mid.fv v₁ = none := (hmid_fv_out v₁ hv1_not_idx).trans (hfresh_v v₁ (List.getElem_mem _))
  obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.mp (hmid_fv_in v₀ hv0_in_idx)
  obtain ⟨c2, hc2⟩ := Option.isSome_iff_exists.mp (hmid_fv_in v₂ hv2_in_idx)
  obtain ⟨c1, hc1_ne0, hc1_ne2⟩ := exists_fin3_ne_two c0 c2
  obtain ⟨ev1, hev1_R1, hev1_G, hev1_uR1, hev1_uG, hev1_cR1, hev1_cG, hev1_adj⟩ :=
    R1_deg1_edge_props D (hV1_C v₁ (List.getElem_mem _)) (hV3_C v₁ (List.getElem_mem _)) (hdeg1_C v₁ (List.getElem_mem _))
  obtain ⟨fe1', hfe1'_eq, hfe1'_ne1, hfe1'_prop⟩ :=
    recolor_deg1_single D mid.fe1 mid.fe1_proper_R1 hev1_adj c1
  -- Neither `C.es[0]` nor `C.es[1]` is in `edgeIdxSet t`, so `v₁` has NO `mid.fe3`-colored incident edge!
  have hv1_no_fe3 : ∀ e c, v₁ ∈ G.ends e → mid.fe3 e = some c → False := by
    intro e c hv1e hce
    by_cases he_in : e ∈ edgeIdxSet t
    · obtain ⟨j, hj, hje, rfl⟩ := he_in
      have hendj := C.ends_ok (2 * j + 2) (by omega)
      rw [hendj, Sym2.mem_iff] at hv1e
      rcases hv1e with h | h
      · have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp C.vs_nodup
          (a₁ := ⟨1, by omega⟩) (a₂ := ⟨2 * j + 2, by omega⟩) h); dsimp at this; omega
      · have hidx := congrArg Fin.val (List.nodup_iff_injective_getElem.mp C.vs_nodup
          (a₁ := ⟨1, by omega⟩) (a₂ := ⟨(2 * j + 3) % C.vs.length, Nat.mod_lt _ (by omega)⟩) h)
        dsimp only at hidx
        by_cases hlt : 2 * j + 3 < C.vs.length
        · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
        · have : 2 * j + 3 = C.vs.length := by omega
          rw [this, Nat.mod_self] at hidx; omega
    · rw [hmid_fe3_out e he_in] at hce
      exact hfresh_e v₁ (List.getElem_mem _) e c hv1e hce
  have hnb_v1 : ∀ w c, (∃ e, G.ends e = s(v₁, w)) → mid.fv w = some c → w = v₀ ∨ w = v₂ := by
    intro w c ⟨e, he⟩ hcw
    have he_C := oddCycle_int_edges_only D hside he (List.getElem_mem _) (mid.fv_sub_V1 w c hcw)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he_C
    have hk' : k < C.vs.length := by omega
    have hendk := C.ends_ok k hk'
    rcases Sym2.eq_iff.mp (he.symm.trans hendk) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hk1 : k = 1 := (congrArg Fin.val (List.nodup_iff_injective_getElem.mp C.vs_nodup
        (a₁ := ⟨1, by omega⟩) (a₂ := ⟨k, hk'⟩) h1)).symm
      subst hk1; right; simpa [v₂, Nat.mod_eq_of_lt (by omega : 2 < C.vs.length)] using h2
    · have hstep : (k + 1) % C.vs.length = 1 := (congrArg Fin.val (List.nodup_iff_injective_getElem.mp C.vs_nodup
        (a₁ := ⟨1, by omega⟩) (a₂ := ⟨(k + 1) % C.vs.length, Nat.mod_lt _ (by omega)⟩) h1)).symm
      have hk0 : k = 0 := by
        by_cases hlt : k + 1 < C.vs.length
        · rw [Nat.mod_eq_of_lt hlt] at hstep; omega
        · have : k + 1 = C.vs.length := by omega
          rw [this, Nat.mod_self] at hstep; omega
      subst hk0; left; exact h2
  let fv_fin := Function.update mid.fv v₁ (some c1)
  let finSt : HalfColorState D :=
    { fv := fv_fin, fe1 := fe1', fe3 := mid.fe3
      fv_sub_V1 := fun v c h => by
        dsimp only [fv_fin] at h
        by_cases h1 : v = v₁
        · subst h1; exact hV1_C _ (List.getElem_mem _)
        · rw [Function.update_of_ne h1] at h; exact mid.fv_sub_V1 v c h
      fe1_proper_R1 := hfe1'_prop
      fe1_compat_fv := fun v e c hve hvc => by
        by_cases h1 : v = v₁
        · subst h1; rw [hev1_uR1 e hve]
          simp only [fv_fin, Function.update_self] at hvc
          rw [← Option.some.inj hvc]; exact hfe1'_ne1
        · simp only [fv_fin, Function.update_of_ne h1] at hvc
          have hv1 : v ∈ V₁ := mid.fv_sub_V1 v c hvc
          have he_ne : e ≠ ev1 := fun h => h1 (hev1_cR1 v (h ▸ hve) hv1)
          rw [hfe1'_eq e he_ne]; exact mid.fe1_compat_fv v e c hve hvc
      fv_proper_G := fun e u v he c₁ c₂ h1 h2 => by
        by_cases hu : u = v₁
        · subst hu
          have hv : v ≠ v₁ := fun h => hloop e (by rw [he, h]; exact Sym2.mk_isDiag_iff.mpr rfl)
          simp only [fv_fin, Function.update_self, Function.update_of_ne hv] at h1 h2
          rw [← Option.some.inj h1]
          rcases hnb_v1 v c₂ ⟨e, he⟩ h2 with rfl | rfl
          · rw [hc0] at h2; rw [← Option.some.inj h2]; exact hc1_ne0
          · rw [hc2] at h2; rw [← Option.some.inj h2]; exact hc1_ne2
        · by_cases hv : v = v₁
          · subst hv
            simp only [fv_fin, Function.update_self, Function.update_of_ne hu] at h1 h2
            rw [← Option.some.inj h2]
            rcases hnb_v1 u c₁ ⟨e, he.trans Sym2.eq_swap⟩ h1 with rfl | rfl
            · rw [hc0] at h1; rw [← Option.some.inj h1]; exact hc1_ne0.symm
            · rw [hc2] at h1; rw [← Option.some.inj h1]; exact hc1_ne2.symm
          · simp only [fv_fin, Function.update_of_ne hu, Function.update_of_ne hv] at h1 h2
            exact mid.fv_proper_G e u v he c₁ c₂ h1 h2
      fe3_sub_F3 := mid.fe3_sub_F3
      fe3_in_V1 := mid.fe3_in_V1
      fe3_compat_fv := fun v e c₁ c₂ hve hvc hec => by
        by_cases h1 : v = v₁
        · subst h1; exact False.elim (hv1_no_fe3 e c₂ hve hec)
        · simp only [fv_fin, Function.update_of_ne h1] at hvc
          exact mid.fe3_compat_fv v e c₁ c₂ hve hvc hec
      fe3_proper := mid.fe3_proper
      fe3_compat_fe1 := fun e₁ e₃ c₃ ⟨v, hv1, hv3⟩ hc3 => by
        have hv_V1 : v ∈ V₁ := mid.fe3_in_V1 e₃ c₃ hc3 v hv3
        have he_ne : e₁ ≠ ev1 := fun h => by
          have hv1_eq : v = v₁ := hev1_cG v (h ▸ hv1) hv_V1
          exact hv1_no_fe3 e₃ c₃ (hv1_eq ▸ hv3) hc3
        rw [hfe1'_eq e₁ he_ne]
        exact mid.fe3_compat_fe1 e₁ e₃ c₃ ⟨v, hv1, hv3⟩ hc3 }
  refine ⟨finSt, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hne1 : v ≠ v₁ := fun h => hv (h ▸ List.getElem_mem _)
    have hnot_t : v ∉ idxSet t := fun ⟨m, hm, hm_eq⟩ => hv (hm_eq ▸ List.getElem_mem _)
    simp only [finSt, fv_fin, Function.update_of_ne hne1]
    exact hmid_fv_out v hnot_t
  · intro v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    by_cases hk1 : k = 1
    · subst hk1; simp [finSt, fv_fin, v₁]
    · have hne1 : C.vs[k]'hk ≠ v₁ := fun h =>
        hk1 (congrArg Fin.val (List.nodup_iff_injective_getElem.mp C.vs_nodup (a₁ := ⟨k, hk⟩) (a₂ := ⟨1, by omega⟩) h))
      simp only [finSt, fv_fin, Function.update_of_ne hne1]
      refine hmid_fv_in _ ?_
      by_cases hk0 : k = 0
      · subst hk0; exact hv0_in_idx
      · exact ⟨k - 2, by omega, by
          have h1 : (k - 2 + 2) % C.vs.length = k := by
            rw [Nat.sub_add_cancel (by omega : 2 ≤ k), Nat.mod_eq_of_lt hk]
          simp [h1]⟩
  · intro e he
    have hnot_t : e ∉ edgeIdxSet t := fun ⟨j, hj, hje, hj_eq⟩ => he (hj_eq ▸ List.getElem_mem _)
    exact hmid_fe3_out e hnot_t
  · intro k hk
    constructor
    · intro hsome
      by_contra hnot
      have hnot_t : C.es[k]'hk ∉ edgeIdxSet t := by
        rintro ⟨j, hj, hje, heq⟩
        have hkj := congrArg Fin.val (List.nodup_iff_injective_getElem.mp C.es_nodup
          (a₁ := ⟨k, hk⟩) (a₂ := ⟨2 * j + 2, hje⟩) heq)
        dsimp at hkj; omega
      rw [show finSt.fe3 (C.es[k]'hk) = st.fe3 (C.es[k]'hk) from hmid_fe3_out _ hnot_t] at hsome
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
      have hk' : k < C.vs.length := by omega
      exact hfresh_e (C.vs[k]'hk') (List.getElem_mem hk') (C.es[k]'hk) c
        ((C.ends_ok k hk') ▸ Sym2.mem_mk_left _ _) hc
    · rintro ⟨hge2, heven⟩
      exact hmid_fe3_in _ ⟨(k - 2) / 2, by omega, by omega, by congr 1; omega⟩

/-- Stage 4 on a single bad path `P ∈ D.badPaths` (`P.side = true`): colors `P.v₁..P.v₄` and
`P.e₃₄` in `Fin 3` while recoloring only `e₁(P.v₄), e₁(P.v₃), e₁(P.v₂)`! -/
private lemma stage4_process_badPath {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃)
    (st : HalfColorState D)
    {P : BadPath G V₁ π F₁ F₂ F₃} (hP : P ∈ D.badPaths) (hside : P.side = true)
    (_hfresh_v : ∀ v ∈ [P.v₁, P.v₂, P.v₃, P.v₄], st.fv v = none)
    (hfresh_e : ∀ v ∈ [P.v₁, P.v₂, P.v₃, P.v₄], ∀ e c, v ∈ G.ends e → st.fe3 e = some c → False) :
    ∃ st' : HalfColorState D,
      (∀ v, v ∉ [P.v₁, P.v₂, P.v₃, P.v₄] → st'.fv v = st.fv v) ∧
      (∀ v ∈ [P.v₁, P.v₂, P.v₃, P.v₄], (st'.fv v).isSome) ∧
      (∀ e, e ≠ P.e₃₄ → st'.fe3 e = st.fe3 e) ∧
      (st'.fe3 P.e₃₄).isSome := by
  classical
  have hndV := P.nodup; have hndE := P.edges_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndV hndE
  have hV1 : ∀ v ∈ [P.v₁, P.v₂, P.v₃, P.v₄], v ∈ V₁ := fun v hv => (P.v_side v hv).mpr hside
  have hV3 : ∀ v ∈ [P.v₁, P.v₂, P.v₃, P.v₄], v ∈ setV3 (G := G) F₃ := fun v hv =>
    (mem_setV3_iff D v).mpr (Or.inr (Or.inl ⟨P, hP, hv⟩))
  -- Step 1: pick `c₁ : Fin 3` for `P.v₁` avoiding all `≤ 2` colors of `F₁`-edges at `P.v₁`!
  let incV1 : Finset {e : E // e ∈ F₁} := Finset.univ.filter fun e => P.v₁ ∈ (graphR1 D).ends e
  have hincV1_le2 : incV1.card ≤ 2 := by
    have h := (graphR1_props D).2.1 P.v₁
    rw [(graphR1 D).degree_eq_card_filter] at h; exact h
  have hforb1_lt : (incV1.image st.fe1).card < (Finset.univ : Finset (Fin 3)).card := by
    have := Finset.card_image_le (f := st.fe1) (s := incV1); simp; omega
  obtain ⟨c1, _, hc1_nm⟩ := Finset.exists_mem_notMem_of_card_lt_card hforb1_lt
  have hc1_compat : ∀ e : {e : E // e ∈ F₁}, P.v₁ ∈ (graphR1 D).ends e → st.fe1 e ≠ c1 := fun e he h =>
    hc1_nm (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, h⟩)
  -- Step 2: `recolor_deg1_pair` on `(P.v₄, P.v₃)` avoiding `some c1` at `P.v₄`!
  have hd4 : G.subDegree F₁ P.v₄ = 1 := by have h := P.deg_v4; rw [hside] at h; exact h.1
  obtain ⟨ev4, hev4_R1, hev4_G, hev4_uR1, hev4_uG, hev4_cR1, hev4_cG, hev4_adj⟩ :=
    R1_deg1_edge_props D (hV1 P.v₄ (by simp)) (hV3 P.v₄ (by simp)) hd4
  obtain ⟨ev3, hev3_R1, hev3_G, hev3_uR1, hev3_uG, hev3_cR1, hev3_cG, hev3_adj⟩ :=
    R1_deg1_edge_props D (hV1 P.v₃ (by simp)) (hV3 P.v₃ (by simp)) P.deg_v3.1
  obtain ⟨ev2, hev2_R1, hev2_G, hev2_uR1, hev2_uG, hev2_cR1, hev2_cG, hev2_adj⟩ :=
    R1_deg1_edge_props D (hV1 P.v₂ (by simp)) (hV3 P.v₂ (by simp)) P.deg_v2.1
  have hev4_ne_ev3 : ev4 ≠ ev3 := fun h =>
    hndV.2.2.1 (hev4_cR1 P.v₃ (h ▸ hev3_R1) (hV1 P.v₃ (by simp)))
  obtain ⟨c4, c3, ce34, fe1_a, hc4_ne_c3, hce_ne_c4, hce_ne_c3, hc4_ne_c1_opt, hfe1a_eq, hfe1a_4, hfe1a_3, hfe1a_prop⟩ :=
    recolor_deg1_pair D st.fe1 st.fe1_proper_R1 hev4_ne_ev3 hev4_adj hev3_adj (some c1)
  have hc4_ne_c1 : c4 ≠ c1 := hc4_ne_c1_opt c1 rfl
  -- Step 3: pick `c2 ≠ c1, c3` for `P.v₂` and recolor `ev2` via `recolor_deg1_single`!
  obtain ⟨c2, hc2_ne_c1, hc2_ne_c3⟩ := exists_fin3_ne_two c1 c3
  obtain ⟨fe1', hfe1'_eq, hfe1'_ne2, hfe1'_prop⟩ :=
    recolor_deg1_single D fe1_a hfe1a_prop hev2_adj c2
  -- Notice `ev2 ≠ ev4` and `ev2 ≠ ev3` (each has a unique `V₁` endpoint!).
  have hev2_ne_ev4 : ev2 ≠ ev4 := fun h => hndV.2.1.2 (hev2_cR1 P.v₄ (h ▸ hev4_R1) (hV1 P.v₄ (by simp))).symm
  have hev2_ne_ev3 : ev2 ≠ ev3 := fun h => hndV.2.1.1 (hev2_cR1 P.v₃ (h ▸ hev3_R1) (hV1 P.v₃ (by simp))).symm
  -- No edge in `ev4, ev3, ev2` contains `P.v₁` (since `P.v₁ ∈ V₁` differs from `P.v₂, P.v₃, P.v₄`).
  have hv1_not_ev : ∀ e : {e : E // e ∈ F₁}, P.v₁ ∈ (graphR1 D).ends e → e ≠ ev2 ∧ e ≠ ev3 ∧ e ≠ ev4 := by
    intro e he
    refine ⟨fun h => hndV.1.1 (hev2_cR1 P.v₁ (h ▸ he) (hV1 P.v₁ (by simp))),
            fun h => hndV.1.2.1 (hev3_cR1 P.v₁ (h ▸ he) (hV1 P.v₁ (by simp))),
            fun h => hndV.1.2.2 (hev4_cR1 P.v₁ (h ▸ he) (hV1 P.v₁ (by simp)))⟩
  -- Build final state!
  let fv' := Function.update (Function.update (Function.update (Function.update st.fv P.v₁ (some c1)) P.v₂ (some c2)) P.v₃ (some c3)) P.v₄ (some c4)
  let fe3' := Function.update st.fe3 P.e₃₄ (some ce34)
  have hfv'_v1 : fv' P.v₁ = some c1 := by simp [fv', hndV.1.1, hndV.1.2.1, hndV.1.2.2]
  have hfv'_v2 : fv' P.v₂ = some c2 := by simp [fv', hndV.2.1.1, hndV.2.1.2]
  have hfv'_v3 : fv' P.v₃ = some c3 := by simp [fv', hndV.2.2.1]
  have hfv'_v4 : fv' P.v₄ = some c4 := by simp [fv']
  have hfv'_out : ∀ v, v ∉ [P.v₁, P.v₂, P.v₃, P.v₄] → fv' v = st.fv v := fun v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
    simp [fv', hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
  let finSt : HalfColorState D :=
    { fv := fv', fe1 := fe1', fe3 := fe3'
      fv_sub_V1 := fun v c h => by
        by_cases hv : v ∈ [P.v₁, P.v₂, P.v₃, P.v₄]
        · exact hV1 v hv
        · rw [hfv'_out v hv] at h; exact st.fv_sub_V1 v c h
      fe1_proper_R1 := hfe1'_prop
      fe1_compat_fv := fun v e c hve hvc => by
        by_cases hv : v ∈ [P.v₁, P.v₂, P.v₃, P.v₄]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · rw [hfv'_v1] at hvc; rw [← Option.some.inj hvc]
            have hne := hv1_not_ev e hve
            rw [hfe1'_eq e hne.1, hfe1a_eq e hne.2.2 hne.2.1]; exact hc1_compat e hve
          · rw [hfv'_v2] at hvc; rw [← Option.some.inj hvc, hev2_uR1 e hve]; exact hfe1'_ne2
          · rw [hfv'_v3] at hvc; rw [← Option.some.inj hvc, hev3_uR1 e hve, hfe1'_eq ev3 hev2_ne_ev3.symm, hfe1a_3]
            exact hc4_ne_c3
          · rw [hfv'_v4] at hvc; rw [← Option.some.inj hvc, hev4_uR1 e hve, hfe1'_eq ev4 hev2_ne_ev4.symm, hfe1a_4]
            exact hc4_ne_c3.symm
        · rw [hfv'_out v hv] at hvc
          have hv1 : v ∈ V₁ := st.fv_sub_V1 v c hvc
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
          have h2 : e ≠ ev2 := fun h => hv.2.1 (hev2_cR1 v (h ▸ hve) hv1)
          have h3 : e ≠ ev3 := fun h => hv.2.2.1 (hev3_cR1 v (h ▸ hve) hv1)
          have h4 : e ≠ ev4 := fun h => hv.2.2.2 (hev4_cR1 v (h ▸ hve) hv1)
          rw [hfe1'_eq e h2, hfe1a_eq e h4 h3]; exact st.fe1_compat_fv v e c hve hvc
      fv_proper_G := fun e u v he c₁ c₂ h1 h2 => by
        have hP_edge : ∀ (x y : V) (cx cy : Fin 3), G.ends e = s(x, y) →
            x ∈ [P.v₁, P.v₂, P.v₃, P.v₄] → fv' x = some cx → fv' y = some cy → cx ≠ cy := by
          intro x y cx cy hxy hxP hcx hcy
          have hy1 : y ∈ V₁ := by
            by_cases hyP : y ∈ [P.v₁, P.v₂, P.v₃, P.v₄]
            · exact hV1 y hyP
            · rw [hfv'_out y hyP] at hcy; exact st.fv_sub_V1 y cy hcy
          have heP := badPath_int_edges_only D hside hxy hxP hy1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at heP
          rcases heP with rfl | rfl | rfl | rfl
          · rcases Sym2.eq_iff.mp (hxy.symm.trans P.e₁₂_ends) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [hfv'_v1] at hcx; rw [hfv'_v2] at hcy; rw [← Option.some.inj hcx, ← Option.some.inj hcy]; exact hc2_ne_c1.symm
            · rw [hfv'_v2] at hcx; rw [hfv'_v1] at hcy; rw [← Option.some.inj hcx, ← Option.some.inj hcy]; exact hc2_ne_c1
          · rcases Sym2.eq_iff.mp (hxy.symm.trans P.e₂₃_ends) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [hfv'_v2] at hcx; rw [hfv'_v3] at hcy; rw [← Option.some.inj hcx, ← Option.some.inj hcy]; exact hc2_ne_c3
            · rw [hfv'_v3] at hcx; rw [hfv'_v2] at hcy; rw [← Option.some.inj hcx, ← Option.some.inj hcy]; exact hc2_ne_c3.symm
          · rcases Sym2.eq_iff.mp (hxy.symm.trans P.e₃₄_ends) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [hfv'_v3] at hcx; rw [hfv'_v4] at hcy; rw [← Option.some.inj hcx, ← Option.some.inj hcy]; exact hc4_ne_c3.symm
            · rw [hfv'_v4] at hcx; rw [hfv'_v3] at hcy; rw [← Option.some.inj hcx, ← Option.some.inj hcy]; exact hc4_ne_c3
          · rcases Sym2.eq_iff.mp (hxy.symm.trans P.e₄₁_ends) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [hfv'_v4] at hcx; rw [hfv'_v1] at hcy; rw [← Option.some.inj hcx, ← Option.some.inj hcy]; exact hc4_ne_c1
            · rw [hfv'_v1] at hcx; rw [hfv'_v4] at hcy; rw [← Option.some.inj hcx, ← Option.some.inj hcy]; exact hc4_ne_c1.symm
        by_cases hu : u ∈ [P.v₁, P.v₂, P.v₃, P.v₄]
        · exact hP_edge u v c₁ c₂ he hu h1 h2
        · by_cases hv : v ∈ [P.v₁, P.v₂, P.v₃, P.v₄]
          · exact (hP_edge v u c₂ c₁ (he.trans Sym2.eq_swap) hv h2 h1).symm
          · rw [hfv'_out u hu] at h1; rw [hfv'_out v hv] at h2
            exact st.fv_proper_G e u v he c₁ c₂ h1 h2
      fe3_sub_F3 := fun e c h => by
        dsimp only [fe3'] at h
        by_cases he : e = P.e₃₄
        · subst he; exact P.e₃₄_F3
        · rw [Function.update_of_ne he] at h; exact st.fe3_sub_F3 e c h
      fe3_in_V1 := fun e c h w hw => by
        dsimp only [fe3'] at h
        by_cases he : e = P.e₃₄
        · subst he; rw [P.e₃₄_ends, Sym2.mem_iff] at hw
          rcases hw with rfl | rfl <;> exact hV1 _ (by simp)
        · rw [Function.update_of_ne he] at h; exact st.fe3_in_V1 e c h w hw
      fe3_compat_fv := fun v e c₁ c₂ hve hvc hec => by
        by_cases he : e = P.e₃₄
        · subst he; simp only [fe3', Function.update_self] at hec; rw [← Option.some.inj hec]
          rw [P.e₃₄_ends, Sym2.mem_iff] at hve
          rcases hve with rfl | rfl
          · rw [hfv'_v3] at hvc; rw [← Option.some.inj hvc]; exact hce_ne_c3.symm
          · rw [hfv'_v4] at hvc; rw [← Option.some.inj hvc]; exact hce_ne_c4.symm
        · simp only [fe3', Function.update_of_ne he] at hec
          by_cases hv : v ∈ [P.v₁, P.v₂, P.v₃, P.v₄]
          · exact False.elim (hfresh_e v hv e c₂ hve hec)
          · rw [hfv'_out v hv] at hvc; exact st.fe3_compat_fv v e c₁ c₂ hve hvc hec
      fe3_proper := fun e₁ e₂ c₁ c₂ hne ⟨v, hv1, hv2⟩ h1 h2 => by
        by_cases h1e : e₁ = P.e₃₄
        · subst h1e; simp only [fe3', Function.update_of_ne hne.symm] at h2
          rw [P.e₃₄_ends, Sym2.mem_iff] at hv1
          rcases hv1 with rfl | rfl <;> exact False.elim (hfresh_e _ (by simp) e₂ c₂ hv2 h2)
        · by_cases h2e : e₂ = P.e₃₄
          · subst h2e; simp only [fe3', Function.update_of_ne h1e] at h1
            rw [P.e₃₄_ends, Sym2.mem_iff] at hv2
            rcases hv2 with rfl | rfl <;> exact False.elim (hfresh_e _ (by simp) e₁ c₁ hv1 h1)
          · simp only [fe3', Function.update_of_ne h1e, Function.update_of_ne h2e] at h1 h2
            exact st.fe3_proper e₁ e₂ c₁ c₂ hne ⟨v, hv1, hv2⟩ h1 h2
      fe3_compat_fe1 := fun e₁ e₃ c₃ ⟨v, hv1, hv3⟩ hc3 => by
        by_cases he : e₃ = P.e₃₄
        · subst he; simp only [fe3', Function.update_self] at hc3; rw [← Option.some.inj hc3]
          rw [P.e₃₄_ends, Sym2.mem_iff] at hv3
          rcases hv3 with rfl | rfl
          · rw [hev3_uG e₁ hv1, hfe1'_eq ev3 hev2_ne_ev3.symm, hfe1a_3]; exact hce_ne_c4.symm
          · rw [hev4_uG e₁ hv1, hfe1'_eq ev4 hev2_ne_ev4.symm, hfe1a_4]; exact hce_ne_c3.symm
        · simp only [fe3', Function.update_of_ne he] at hc3
          have hv_V1 : v ∈ V₁ := st.fe3_in_V1 e₃ c₃ hc3 v hv3
          have h2 : e₁ ≠ ev2 := fun h => hfresh_e P.v₂ (by simp) e₃ c₃ (hev2_cG v (h ▸ hv1) hv_V1 ▸ hv3) hc3
          have h3 : e₁ ≠ ev3 := fun h => hfresh_e P.v₃ (by simp) e₃ c₃ (hev3_cG v (h ▸ hv1) hv_V1 ▸ hv3) hc3
          have h4 : e₁ ≠ ev4 := fun h => hfresh_e P.v₄ (by simp) e₃ c₃ (hev4_cG v (h ▸ hv1) hv_V1 ▸ hv3) hc3
          rw [hfe1'_eq e₁ h2, hfe1a_eq e₁ h4 h3]; exact st.fe3_compat_fe1 e₁ e₃ c₃ ⟨v, hv1, hv3⟩ hc3 }
  refine ⟨finSt, hfv'_out, fun v hv => ?_, fun e he => by simp [finSt, fe3', he], by simp [finSt, fe3']⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · simp [finSt, hfv'_v1]
  · simp [finSt, hfv'_v2]
  · simp [finSt, hfv'_v3]
  · simp [finSt, hfv'_v4]

/-- Combined Stages 2, 3, and 4 on side 1 `(V₁, F₁)` in `Fin 3`! -/
private lemma half_stages_2_to_4 {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃) :
    ∃ st : HalfColorState D,
      (∀ v : V, (st.fv v).isSome ↔
        (v ∈ V₁ ∧ ¬ ∃ Q ∈ D.fourCycles, Q.side = true ∧ v ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄])) ∧
      (∀ C ∈ D.oddCycles, C.side = true → ∀ (k : ℕ) (hk : k < C.es.length),
        (st.fe3 (C.es[k]'hk)).isSome ↔ (2 ≤ k ∧ k % 2 = 0)) ∧
      (∀ P ∈ D.badPaths, P.side = true →
        st.fe3 P.e₁₂ = none ∧ st.fe3 P.e₂₃ = none ∧ (st.fe3 P.e₃₄).isSome) ∧
      (∀ Q ∈ D.fourCycles, ∀ e ∈ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁], st.fe3 e = none) ∧
      (∀ C ∈ D.oddCycles, C.side = false → ∀ e ∈ C.es, st.fe3 e = none) ∧
      (∀ P ∈ D.badPaths, P.side = false → ∀ e ∈ [P.e₁₂, P.e₂₃, P.e₃₄], st.fe3 e = none) := by
  classical
  obtain ⟨fv0, fe1_0, hsupp0, hpropG0, hcompat0⟩ := stage2_half_coloring D
  let st0 : HalfColorState D :=
    { fv := fv0, fe1 := fe1_0, fe3 := fun _ => none
      fv_sub_V1 := fun v c h => ((hsupp0 v).mp (by rw [h]; rfl)).1
      fe1_proper_R1 := hcompat0.1
      fe1_compat_fv := fun v e c hve hvc => hcompat0.2 v e hve c hvc
      fv_proper_G := hpropG0
      fe3_sub_F3 := fun _ _ h => by cases h
      fe3_in_V1 := fun _ _ h => by cases h
      fe3_compat_fv := fun _ _ _ _ _ _ h => by cases h
      fe3_proper := fun _ _ _ _ _ _ h => by cases h
      fe3_compat_fe1 := fun _ _ _ _ h => by cases h }
  -- Fold Stage 3 over `D.oddCycles` (keeping pairwise vertex-disjointness by induction on `l`!)
  have fold_odd : ∀ (l : List (BadOddCycle G V₁ π F₃)),
      (∀ C ∈ l, C ∈ D.oddCycles) →
      l.Pairwise (fun C₁ C₂ => ∀ v, v ∈ C₁.vs → v ∉ C₂.vs) →
      ∃ st : HalfColorState D,
        (∀ v, (∀ C ∈ l, C.side = true → v ∉ C.vs) → st.fv v = st0.fv v) ∧
        (∀ C ∈ l, C.side = true → ∀ v ∈ C.vs, (st.fv v).isSome) ∧
        (∀ e, (∀ C ∈ l, C.side = true → e ∉ C.es) → st.fe3 e = none) ∧
        (∀ C ∈ l, C.side = true → ∀ (k : ℕ) (hk : k < C.es.length),
          (st.fe3 (C.es[k]'hk)).isSome ↔ (2 ≤ k ∧ k % 2 = 0)) := by
    intro l; induction l with
    | nil => intro _ _; exact ⟨st0, fun _ _ => rfl, (fun _ h => by cases h), fun _ _ => rfl, (fun _ h => by cases h)⟩
    | cons C rest ih =>
      intro hsub hpw
      rw [List.pairwise_cons] at hpw
      obtain ⟨st1, hfv1_out, hfv1_in, hfe31_out, hfe31_in⟩ :=
        ih (fun C' hC' => hsub C' (List.mem_cons_of_mem _ hC')) hpw.2
      by_cases hs : C.side = true
      · have hfresh_v : ∀ v ∈ C.vs, st1.fv v = none := fun v hv => by
          rw [hfv1_out v (fun C' hC' _ hv' => hpw.1 C' hC' v hv hv')]
          by_contra hne
          have hsome : (st0.fv v).isSome := Option.isSome_iff_ne_none.mpr hne
          exact ((hsupp0 v).mp hsome).2 ((mem_setV3_iff D v).mpr (Or.inl ⟨C, hsub C (List.mem_cons_self ..), hv⟩))
        have hfresh_e : ∀ v ∈ C.vs, ∀ e c, v ∈ G.ends e → st1.fe3 e = some c → False := fun v hv e c hve hce => by
          have he_none : st1.fe3 e = none := hfe31_out e fun C' hC' _ heC' => by
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp heC'
            have hi' : i < C'.vs.length := by have := C'.len_eq; omega
            rw [C'.ends_ok i hi', Sym2.mem_iff] at hve
            rcases hve with rfl | rfl <;> exact hpw.1 C' hC' _ hv (List.getElem_mem _)
          rw [he_none] at hce; cases hce
        obtain ⟨st2, hfv2_out, hfv2_in, hfe32_out, hfe32_in⟩ :=
          stage3_process_oddCycle D st1 (hsub C (List.mem_cons_self ..)) hs hfresh_v hfresh_e
        refine ⟨st2, ?_, ?_, ?_, ?_⟩
        · intro v hv
          rw [hfv2_out v (hv C (List.mem_cons_self ..) hs)]
          exact hfv1_out v fun C' hC' hs' => hv C' (List.mem_cons_of_mem _ hC') hs'
        · intro C' hC' hs' v hv
          rcases List.mem_cons.mp hC' with rfl | hC'
          · exact hfv2_in v hv
          · rw [hfv2_out v (fun hvC => hpw.1 C' hC' v hvC hv)]; exact hfv1_in C' hC' hs' v hv
        · intro e he
          rw [hfe32_out e (he C (List.mem_cons_self ..) hs)]
          exact hfe31_out e fun C' hC' hs' => he C' (List.mem_cons_of_mem _ hC') hs'
        · intro C' hC' hs' k hk
          rcases List.mem_cons.mp hC' with rfl | hC'
          · exact hfe32_in k hk
          · have hnotC : C'.es[k]'hk ∉ C.es := fun heC => by
              obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp heC
              have hi' : i < C.vs.length := by have := C.len_eq; omega
              have hk' : k < C'.vs.length := by have := C'.len_eq; omega
              have hmem : C.vs[i]'hi' ∈ G.ends (C'.es[k]'hk) := heq ▸ (C.ends_ok i hi') ▸ Sym2.mem_mk_left _ _
              rw [C'.ends_ok k hk', Sym2.mem_iff] at hmem
              rcases hmem with h | h <;> exact hpw.1 C' hC' _ (List.getElem_mem hi') (h ▸ List.getElem_mem _)
            rw [hfe32_out _ hnotC]; exact hfe31_in C' hC' hs' k hk
      · refine ⟨st1, fun v hv => hfv1_out v fun C' hC' hs' => hv C' (List.mem_cons_of_mem _ hC') hs',
          fun C' hC' hs' => by rcases List.mem_cons.mp hC' with rfl | hC'; exact absurd hs' hs; exact hfv1_in C' hC' hs',
          fun e he => hfe31_out e fun C' hC' hs' => he C' (List.mem_cons_of_mem _ hC') hs',
          fun C' hC' hs' => by rcases List.mem_cons.mp hC' with rfl | hC'; exact absurd hs' hs; exact hfe31_in C' hC' hs'⟩
  obtain ⟨st_oc, hoc_fv_out, hoc_fv_in, hoc_fe3_out, hoc_fe3_in⟩ :=
    fold_odd D.oddCycles (fun _ h => h) D.oddCycles_nodup
  -- Fold Stage 4 over `D.badPaths`!
  have fold_bp : ∀ (l : List (BadPath G V₁ π F₁ F₂ F₃)),
      (∀ P ∈ l, P ∈ D.badPaths) →
      l.Pairwise (fun P₁ P₂ => ∀ v, v ∈ [P₁.v₁, P₁.v₂, P₁.v₃, P₁.v₄] → v ∉ [P₂.v₁, P₂.v₂, P₂.v₃, P₂.v₄]) →
      ∃ st : HalfColorState D,
        (∀ v, (∀ P ∈ l, P.side = true → v ∉ [P.v₁, P.v₂, P.v₃, P.v₄]) → st.fv v = st_oc.fv v) ∧
        (∀ P ∈ l, P.side = true → ∀ v ∈ [P.v₁, P.v₂, P.v₃, P.v₄], (st.fv v).isSome) ∧
        (∀ e, (∀ P ∈ l, P.side = true → e ≠ P.e₃₄) → st.fe3 e = st_oc.fe3 e) ∧
        (∀ P ∈ l, P.side = true → (st.fe3 P.e₃₄).isSome) := by
    intro l; induction l with
    | nil => intro _ _; exact ⟨st_oc, fun _ _ => rfl, (fun _ h => by cases h), fun _ _ => rfl, (fun _ h => by cases h)⟩
    | cons P rest ih =>
      intro hsub hpw
      rw [List.pairwise_cons] at hpw
      obtain ⟨st1, hfv1_out, hfv1_in, hfe31_out, hfe31_in⟩ :=
        ih (fun P' hP' => hsub P' (List.mem_cons_of_mem _ hP')) hpw.2
      by_cases hs : P.side = true
      · have hfresh_v : ∀ v ∈ [P.v₁, P.v₂, P.v₃, P.v₄], st1.fv v = none := fun v hv => by
          rw [hfv1_out v (fun P' hP' _ hv' => hpw.1 P' hP' v hv hv'),
              hoc_fv_out v (fun C hC _ hvC => D.disj_odd_path C hC P (hsub P (List.mem_cons_self ..)) v hvC hv)]
          by_contra hne
          exact ((hsupp0 v).mp (Option.isSome_iff_ne_none.mpr hne)).2
            ((mem_setV3_iff D v).mpr (Or.inr (Or.inl ⟨P, hsub P (List.mem_cons_self ..), hv⟩)))
        have hfresh_e : ∀ v ∈ [P.v₁, P.v₂, P.v₃, P.v₄], ∀ e c, v ∈ G.ends e → st1.fe3 e = some c → False := fun v hv e c hve hce => by
          have hne_bp : ∀ P' ∈ rest, P'.side = true → e ≠ P'.e₃₄ := fun P' hP' _ heq => by
            rw [heq, P'.e₃₄_ends, Sym2.mem_iff] at hve
            rcases hve with rfl | rfl <;> exact hpw.1 P' hP' _ hv (by simp)
          have hne_oc : ∀ C ∈ D.oddCycles, C.side = true → e ∉ C.es := fun C hC _ heC => by
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp heC
            have hi' : i < C.vs.length := by have := C.len_eq; omega
            rw [C.ends_ok i hi', Sym2.mem_iff] at hve
            rcases hve with rfl | rfl <;> exact D.disj_odd_path C hC P (hsub P (List.mem_cons_self ..)) _ (List.getElem_mem _) hv
          rw [hfe31_out e hne_bp, hoc_fe3_out e hne_oc] at hce; cases hce
        obtain ⟨st2, hfv2_out, hfv2_in, hfe32_out, hfe32_in⟩ :=
          stage4_process_badPath D st1 (hsub P (List.mem_cons_self ..)) hs hfresh_v hfresh_e
        refine ⟨st2, ?_, ?_, ?_, ?_⟩
        · intro v hv
          rw [hfv2_out v (hv P (List.mem_cons_self ..) hs)]
          exact hfv1_out v fun P' hP' hs' => hv P' (List.mem_cons_of_mem _ hP') hs'
        · intro P' hP' hs' v hv
          rcases List.mem_cons.mp hP' with rfl | hP'
          · exact hfv2_in v hv
          · rw [hfv2_out v (fun hvP => hpw.1 P' hP' v hvP hv)]; exact hfv1_in P' hP' hs' v hv
        · intro e he
          rw [hfe32_out e (he P (List.mem_cons_self ..) hs)]
          exact hfe31_out e fun P' hP' hs' => he P' (List.mem_cons_of_mem _ hP') hs'
        · intro P' hP' hs'
          rcases List.mem_cons.mp hP' with rfl | hP'
          · exact hfe32_in
          · have hne : P'.e₃₄ ≠ P.e₃₄ := fun h => by
              have hm : P'.v₃ ∈ G.ends P.e₃₄ := h ▸ P'.e₃₄_ends ▸ Sym2.mem_mk_left _ _
              rw [P.e₃₄_ends, Sym2.mem_iff] at hm
              rcases hm with hm | hm <;> exact hpw.1 P' hP' P'.v₃ (by rw [hm]; simp) (by simp)
            rw [hfe32_out _ hne]; exact hfe31_in P' hP' hs'
      · refine ⟨st1, fun v hv => hfv1_out v fun P' hP' hs' => hv P' (List.mem_cons_of_mem _ hP') hs',
          fun P' hP' hs' => by rcases List.mem_cons.mp hP' with rfl | hP'; exact absurd hs' hs; exact hfv1_in P' hP' hs',
          fun e he => hfe31_out e fun P' hP' hs' => he P' (List.mem_cons_of_mem _ hP') hs',
          fun P' hP' hs' => by rcases List.mem_cons.mp hP' with rfl | hP'; exact absurd hs' hs; exact hfe31_in P' hP' hs'⟩
  obtain ⟨st_fin, hbp_fv_out, hbp_fv_in, hbp_fe3_out, hbp_fe3_in⟩ :=
    fold_bp D.badPaths (fun _ h => h) D.badPaths_nodup
  -- Helper: any edge `e` whose endpoints are disjoint from all side-1 odd cycles and all side-1 bad paths has `st_fin.fe3 e = none`!
  have hfe3_eq_none_of_disj : ∀ e : E,
      (∀ C ∈ D.oddCycles, C.side = true → e ∉ C.es) →
      (∀ P ∈ D.badPaths, P.side = true → e ≠ P.e₃₄) → st_fin.fe3 e = none := fun e h1 h2 => by
    rw [hbp_fe3_out e h2, hoc_fe3_out e h1]
  refine ⟨st_fin, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; constructor
    · intro hsome
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
      refine ⟨st_fin.fv_sub_V1 v c hc, ?_⟩
      rintro ⟨Q, hQ, _, hvQ⟩
      rw [hbp_fv_out v (fun P hP _ hvP => D.disj_path_four P hP Q hQ v hvP hvQ),
          hoc_fv_out v (fun C hC _ hvC => D.disj_odd_four C hC Q hQ v hvC hvQ)] at hc
      exact ((hsupp0 v).mp (by change (st0.fv v).isSome; rw [hc]; rfl)).2 ((mem_setV3_iff D v).mpr (Or.inr (Or.inr ⟨Q, hQ, hvQ⟩)))
    · rintro ⟨hv1, hnoQ⟩
      by_cases hv3 : v ∈ setV3 (G := G) F₃
      · rcases (mem_setV3_iff D v).mp hv3 with ⟨C, hC, hvC⟩ | ⟨P, hP, hvP⟩ | ⟨Q, hQ, hvQ⟩
        · have hs : C.side = true := (C.vs_side v hvC).mp hv1
          rw [hbp_fv_out v (fun P hP _ hvP => D.disj_odd_path C hC P hP v hvC hvP)]
          exact hoc_fv_in C hC hs v hvC
        · have hs : P.side = true := (P.v_side v hvP).mp hv1
          exact hbp_fv_in P hP hs v hvP
        · exact absurd ⟨Q, hQ, (Q.v_side v hvQ).mp hv1, hvQ⟩ hnoQ
      · rw [hbp_fv_out v (fun P hP _ hvP => hv3 ((mem_setV3_iff D v).mpr (Or.inr (Or.inl ⟨P, hP, hvP⟩)))),
            hoc_fv_out v (fun C hC _ hvC => hv3 ((mem_setV3_iff D v).mpr (Or.inl ⟨C, hC, hvC⟩)))]
        exact (hsupp0 v).mpr ⟨hv1, hv3⟩
  · intro C hC hs k hk
    have hne_bp : ∀ P ∈ D.badPaths, P.side = true → C.es[k]'hk ≠ P.e₃₄ := fun P hP _ heq => by
      have hk' : k < C.vs.length := by have := C.len_eq; omega
      have hmem : C.vs[k]'hk' ∈ G.ends P.e₃₄ := heq ▸ (C.ends_ok k hk') ▸ Sym2.mem_mk_left _ _
      rw [P.e₃₄_ends, Sym2.mem_iff] at hmem
      rcases hmem with h | h <;> exact D.disj_odd_path C hC P hP _ (List.getElem_mem hk') (by rw [h]; simp)
    rw [hbp_fe3_out _ hne_bp]
    exact hoc_fe3_in C hC hs k hk
  · intro P hP hs
    have hndE := P.edges_nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndE
    have hbp_disj_sym : ∀ P' ∈ D.badPaths, P' ≠ P → ∀ v, v ∈ [P.v₁, P.v₂, P.v₃, P.v₄] → v ∉ [P'.v₁, P'.v₂, P'.v₃, P'.v₄] := by
      have hsym : ∀ {l : List (BadPath G V₁ π F₁ F₂ F₃)},
          l.Pairwise (fun P₁ P₂ => ∀ v, v ∈ [P₁.v₁, P₁.v₂, P₁.v₃, P₁.v₄] → v ∉ [P₂.v₁, P₂.v₂, P₂.v₃, P₂.v₄]) →
          ∀ P₁ ∈ l, ∀ P₂ ∈ l, P₁ ≠ P₂ → ∀ v, v ∈ [P₁.v₁, P₁.v₂, P₁.v₃, P₁.v₄] → v ∉ [P₂.v₁, P₂.v₂, P₂.v₃, P₂.v₄] := by
        intro l hpw; induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.pairwise_cons] at hpw; intro x hx y hy hxy v hv1 hv2
          rcases List.mem_cons.mp hx with rfl | hx'
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact hxy rfl
            · exact hpw.1 y hy' v hv1 hv2
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact hpw.1 x hx' v hv2 hv1
            · exact ih hpw.2 x hx' y hy' hxy v hv1 hv2
      intro P' hP' hne; exact hsym D.badPaths_nodup P hP P' hP' hne.symm
    have hnone_12_23 : ∀ e : E, (e = P.e₁₂ ∨ e = P.e₂₃) → st_fin.fe3 e = none := fun e he => by
      refine hfe3_eq_none_of_disj e ?_ ?_
      · intro C hC _ heC
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp heC
        have hi' : i < C.vs.length := by have := C.len_eq; omega
        have hm : C.vs[i]'hi' ∈ G.ends (C.es[i]'hi) := (C.ends_ok i hi') ▸ Sym2.mem_mk_left _ _
        rcases he with h | h <;> rw [h] at hm
        · rw [P.e₁₂_ends, Sym2.mem_iff] at hm; rcases hm with hm | hm <;> exact D.disj_odd_path C hC P hP _ (List.getElem_mem hi') (by rw [hm]; simp)
        · rw [P.e₂₃_ends, Sym2.mem_iff] at hm; rcases hm with hm | hm <;> exact D.disj_odd_path C hC P hP _ (List.getElem_mem hi') (by rw [hm]; simp)
      · intro P' hP' _ heq
        by_cases hPP' : P' = P
        · subst hPP'; rcases he with h | h <;> [exact hndE.1.2.1 (h.symm.trans heq); exact hndE.2.1.1 (h.symm.trans heq)]
        · have hm : P'.v₃ ∈ G.ends e := heq ▸ P'.e₃₄_ends ▸ Sym2.mem_mk_left _ _
          rcases he with h | h <;> rw [h] at hm
          · rw [P.e₁₂_ends, Sym2.mem_iff] at hm; rcases hm with hm | hm <;> exact hbp_disj_sym P' hP' hPP' P'.v₃ (by rw [hm]; simp) (by simp)
          · rw [P.e₂₃_ends, Sym2.mem_iff] at hm; rcases hm with hm | hm <;> exact hbp_disj_sym P' hP' hPP' P'.v₃ (by rw [hm]; simp) (by simp)
    exact ⟨hnone_12_23 P.e₁₂ (Or.inl rfl), hnone_12_23 P.e₂₃ (Or.inr rfl), hbp_fe3_in P hP hs⟩
  · intro Q hQ e heQ
    have hve : ∃ v ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄], v ∈ G.ends e := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heQ
      rcases heQ with rfl | rfl | rfl | rfl
      · exact ⟨Q.v₁, by simp, Q.e₁₂_ends ▸ Sym2.mem_mk_left _ _⟩
      · exact ⟨Q.v₂, by simp, Q.e₂₃_ends ▸ Sym2.mem_mk_left _ _⟩
      · exact ⟨Q.v₃, by simp, Q.e₃₄_ends ▸ Sym2.mem_mk_left _ _⟩
      · exact ⟨Q.v₄, by simp, Q.e₄₁_ends ▸ Sym2.mem_mk_left _ _⟩
    obtain ⟨v, hvQ, hve⟩ := hve
    refine hfe3_eq_none_of_disj e ?_ ?_
    · intro C hC _ heC
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp heC
      have hi' : i < C.vs.length := by have := C.len_eq; omega
      rw [C.ends_ok i hi', Sym2.mem_iff] at hve
      rcases hve with rfl | rfl <;> exact D.disj_odd_four C hC Q hQ _ (List.getElem_mem _) hvQ
    · intro P hP _ heq
      rw [heq, P.e₃₄_ends, Sym2.mem_iff] at hve
      rcases hve with rfl | rfl <;> exact D.disj_path_four P hP Q hQ _ (by simp) hvQ
  · intro C hC hsf e heC
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp heC
    have hi' : i < C.vs.length := by have := C.len_eq; omega
    have hv_nV1 : C.vs[i]'hi' ∉ V₁ := fun h => by have := (C.vs_side _ (List.getElem_mem hi')).mp h; rw [hsf] at this; cases this
    by_contra hne
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr hne)
    exact hv_nV1 (st_fin.fe3_in_V1 _ c hc _ ((C.ends_ok i hi') ▸ Sym2.mem_mk_left _ _))
  · intro P hP hsf e heP
    have hv_nV1 : ∀ v ∈ [P.v₁, P.v₂, P.v₃, P.v₄], v ∉ V₁ := fun v hv h1 => by
      have := (P.v_side v hv).mp h1; rw [hsf] at this; cases this
    by_contra hne
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr hne)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at heP
    rcases heP with rfl | rfl | rfl
    · exact hv_nV1 P.v₁ (by simp) (st_fin.fe3_in_V1 _ c hc _ (P.e₁₂_ends ▸ Sym2.mem_mk_left _ _))
    · exact hv_nV1 P.v₂ (by simp) (st_fin.fe3_in_V1 _ c hc _ (P.e₂₃_ends ▸ Sym2.mem_mk_left _ _))
    · exact hv_nV1 P.v₃ (by simp) (st_fin.fe3_in_V1 _ c hc _ (P.e₃₄_ends ▸ Sym2.mem_mk_left _ _))

/-! ### 5. Stages 5, 6, Stage 1, and Proof of Kostochka's Theorem 2 -/

/-- Stage 5 pair-coloring helper: given `a₀ ≠ a₂` and `a₁` in `Fin 3`, there exist distinct
`b₀, b₁ ∈ Fin 3 \ {a₁}` with `b₀ ≠ a₀` and `b₁ ≠ a₂`. -/
private lemma stage5_pair_exists (a₀ a₁ a₂ : Fin 3) (h02 : a₀ ≠ a₂) :
    ∃ b₀ b₁ : Fin 3, b₀ ≠ b₁ ∧ b₀ ≠ a₁ ∧ b₁ ≠ a₁ ∧ b₀ ≠ a₀ ∧ b₁ ≠ a₂ := by
  revert h02; revert a₀ a₁ a₂; decide

/-- Stage 6 finite 81-case coloring helper: for ANY `(a₁, a₂, a₃, a₄) ∈ (Fin 3)⁴` with
`a₁ ≠ a₃` and `a₂ ≠ a₄`, there exist valid colors `(v₁..v₄, ex₁, ex₃, ey₂, ey₄) ∈ (Fin 3)⁸`
and `(e₁₂, e₂₃, e₃₄, e₄₁) ∈ (Fin 6)⁴` (avoiding `a_j + 3` at each vertex `v_j`!). -/
private lemma fourCycle_stage6_exists (a₁ a₂ a₃ a₄ : Fin 3) (h13 : a₁ ≠ a₃) (h24 : a₂ ≠ a₄) :
    ∃ (v₁ v₂ v₃ v₄ ex₁ ex₃ ey₂ ey₄ : Fin 3) (e₁₂ e₂₃ e₃₄ e₄₁ : Fin 6),
      v₁ ≠ v₂ ∧ v₂ ≠ v₃ ∧ v₃ ≠ v₄ ∧ v₄ ≠ v₁ ∧
      ex₁ ≠ ex₃ ∧ ey₂ ≠ ey₄ ∧
      ex₁ ≠ v₁ ∧ ex₃ ≠ v₃ ∧ ey₂ ≠ v₂ ∧ ey₄ ≠ v₄ ∧
      e₁₂.val ≠ v₁.val ∧ e₁₂.val ≠ v₂.val ∧ e₁₂.val ≠ ex₁.val ∧ e₁₂.val ≠ ey₂.val ∧
      e₁₂.val ≠ a₁.val + 3 ∧ e₁₂.val ≠ a₂.val + 3 ∧
      e₂₃.val ≠ v₂.val ∧ e₂₃.val ≠ v₃.val ∧ e₂₃.val ≠ ey₂.val ∧ e₂₃.val ≠ ex₃.val ∧
      e₂₃.val ≠ a₂.val + 3 ∧ e₂₃.val ≠ a₃.val + 3 ∧
      e₃₄.val ≠ v₃.val ∧ e₃₄.val ≠ v₄.val ∧ e₃₄.val ≠ ex₃.val ∧ e₃₄.val ≠ ey₄.val ∧
      e₃₄.val ≠ a₃.val + 3 ∧ e₃₄.val ≠ a₄.val + 3 ∧
      e₄₁.val ≠ v₄.val ∧ e₄₁.val ≠ v₁.val ∧ e₄₁.val ≠ ey₄.val ∧ e₄₁.val ≠ ex₁.val ∧
      e₄₁.val ≠ a₄.val + 3 ∧ e₄₁.val ≠ a₁.val + 3 ∧
      e₁₂ ≠ e₂₃ ∧ e₂₃ ≠ e₃₄ ∧ e₃₄ ≠ e₄₁ ∧ e₄₁ ≠ e₁₂ := by
  -- Use explicit witnesses: Option 1 puts `e₄₁ = 0` (`v₁=v₃=1, v₂=v₄=2, ex₁=2, ex₃=0, ey₂=0, ey₄=1`),
  -- Option 2 puts `e₁₂ = 0` (`v₂=v₄=1, v₃=v₁=2, ey₂=2, ey₄=0, ex₃=0, ex₁=1`)!
  have hopt : ∀ (x₁ x₂ x₃ x₄ : Fin 3), x₁ ≠ x₃ → x₂ ≠ x₄ →
      (∃ b₁₂ b₂₃ b₃₄ : Fin 3, b₁₂ ≠ x₁ ∧ b₁₂ ≠ x₂ ∧ b₂₃ ≠ x₂ ∧ b₂₃ ≠ x₃ ∧ b₃₄ ≠ x₃ ∧ b₃₄ ≠ x₄ ∧ b₁₂ ≠ b₂₃ ∧ b₂₃ ≠ b₃₄) ∨
      (∃ b₂₃ b₃₄ b₄₁ : Fin 3, b₂₃ ≠ x₂ ∧ b₂₃ ≠ x₃ ∧ b₃₄ ≠ x₃ ∧ b₃₄ ≠ x₄ ∧ b₄₁ ≠ x₄ ∧ b₄₁ ≠ x₁ ∧ b₂₃ ≠ b₃₄ ∧ b₃₄ ≠ b₄₁) := by
    intro x₁ x₂ x₃ x₄
    fin_cases x₁ <;> fin_cases x₂ <;> fin_cases x₃ <;> fin_cases x₄ <;> decide
  rcases hopt a₁ a₂ a₃ a₄ h13 h24 with ⟨b₁₂, b₂₃, b₃₄, h⟩ | ⟨b₂₃, b₃₄, b₄₁, h⟩
  · refine ⟨1, 2, 1, 2, 2, 0, 0, 1, ⟨b₁₂.val + 3, by omega⟩, ⟨b₂₃.val + 3, by omega⟩, ⟨b₃₄.val + 3, by omega⟩, 0, ?_⟩
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide,
      by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega,
      by dsimp; exact fun heq => h.1 (Fin.ext (by omega)), by dsimp; exact fun heq => h.2.1 (Fin.ext (by omega)),
      by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega,
      by dsimp; exact fun heq => h.2.2.1 (Fin.ext (by omega)), by dsimp; exact fun heq => h.2.2.2.1 (Fin.ext (by omega)),
      by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega,
      by dsimp; exact fun heq => h.2.2.2.2.1 (Fin.ext (by omega)), by dsimp; exact fun heq => h.2.2.2.2.2.1 (Fin.ext (by omega)),
      by decide, by decide, by decide, by decide, by dsimp; omega, by dsimp; omega,
      fun heq => h.2.2.2.2.2.2.1 (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)),
      fun heq => h.2.2.2.2.2.2.2 (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)),
      fun heq => by have := congrArg Fin.val heq; dsimp at this; omega,
      fun heq => by have := congrArg Fin.val heq; dsimp at this; omega⟩
  · refine ⟨2, 1, 2, 1, 1, 0, 2, 0, 0, ⟨b₂₃.val + 3, by omega⟩, ⟨b₃₄.val + 3, by omega⟩, ⟨b₄₁.val + 3, by omega⟩, ?_⟩
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by dsimp; omega, by dsimp; omega,
      by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega,
      by dsimp; exact fun heq => h.1 (Fin.ext (by omega)), by dsimp; exact fun heq => h.2.1 (Fin.ext (by omega)),
      by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega,
      by dsimp; exact fun heq => h.2.2.1 (Fin.ext (by omega)), by dsimp; exact fun heq => h.2.2.2.1 (Fin.ext (by omega)),
      by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega,
      by dsimp; exact fun heq => h.2.2.2.2.1 (Fin.ext (by omega)), by dsimp; exact fun heq => h.2.2.2.2.2.1 (Fin.ext (by omega)),
      fun heq => by have := congrArg Fin.val heq; dsimp at this; omega,
      fun heq => h.2.2.2.2.2.2.1 (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)),
      fun heq => h.2.2.2.2.2.2.2 (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)),
      fun heq => by have := congrArg Fin.val heq; dsimp at this; omega⟩

private def col1_6 (c : Fin 3) : Fin 6 := ⟨c.val, by omega⟩
private def col2_6 (c : Fin 3) : Fin 6 := ⟨c.val + 3, by omega⟩
private def colSide (side : Bool) (c : Fin 3) : Fin 6 := if side then col1_6 c else col2_6 c
private def flip6 (side : Bool) (c : Fin 6) : Fin 6 :=
  if side then c else ⟨(c.val + 3) % 6, Nat.mod_lt _ (by omega)⟩

private lemma col1_ne_col2 (a b : Fin 3) : col1_6 a ≠ col2_6 b := fun h => by
  have := congrArg Fin.val h; dsimp [col1_6, col2_6] at this; omega

private lemma colSide_inj (side : Bool) : Function.Injective (colSide side) := by
  intro a b h; apply Fin.ext
  have hv := congrArg Fin.val h
  cases side <;> simp [colSide, col1_6, col2_6] at hv <;> omega

private lemma colSide_ne_opp (side : Bool) (a b : Fin 3) : colSide side a ≠ colSide (!side) b := by
  cases side <;> simp only [colSide, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · exact (col1_ne_col2 b a).symm
  · exact col1_ne_col2 a b

private lemma flip6_inj (side : Bool) : Function.Injective (flip6 side) := by
  intro a b h; apply Fin.ext
  have hv := congrArg Fin.val h
  cases side <;> simp [flip6] at hv <;> omega

private lemma flip6_val_ne_of_ne {side : Bool} {a b : Fin 6} (h : a.val ≠ b.val) :
    flip6 side a ≠ flip6 side b := fun heq => h (congrArg Fin.val (flip6_inj side heq))

/-- Global partial `6`-coloring state for Stages 5 and 6 (colors `0..5` on `V` and `E \ π`). -/
private structure GlobalColorState {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃) where
  fv : V → Option (Fin 6)
  fe : E → Option (Fin 6)
  fv_proper : ∀ e u v, G.ends e = s(u, v) → ∀ c₁ c₂, fv u = some c₁ → fv v = some c₂ → c₁ ≠ c₂
  fe_proper : ∀ e₁ e₂, e₁ ≠ e₂ → (∃ v, v ∈ G.ends e₁ ∧ v ∈ G.ends e₂) →
    ∀ c₁ c₂, fe e₁ = some c₁ → fe e₂ = some c₂ → c₁ ≠ c₂
  fv_fe_compat : ∀ v e c₁ c₂, v ∈ G.ends e → fv v = some c₁ → fe e = some c₂ → c₁ ≠ c₂
  fe_pi_none : ∀ e ∈ π, fe e = none
  fv_palette : ∀ v c, fv v = some c → (v ∈ V₁ ↔ c.val < 3)
  fe_F1_pal : ∀ e ∈ F₁, ∃ c : Fin 3, fe e = some (col1_6 c)
  fe_F2_pal : ∀ e ∈ F₂, ∃ c : Fin 3, fe e = some (col2_6 c)
  fe_badPath_e34_pal : ∀ P ∈ D.badPaths, ∃ c : Fin 3, fe P.e₃₄ = some (colSide P.side c)

/-- Every edge of `G` with both endpoints on `Q.side` incident to a vertex of `Q ∈ D.fourCycles`
belongs to `[Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁]`. -/
private lemma fourCycle_int_edges_only {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃)
    {Q : SpecialFourCycle G V₁ π F₁ F₂ F₃}
    {e : E} {u v : V} (he : G.ends e = s(u, v))
    (huQ : u ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄]) (hvs : (v ∈ V₁) ↔ Q.side = true) :
    e ∈ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁] := by
  have hndE := Q.edges_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndE
  have h2of : ∀ (a : V) (e₁ e₂ : E), (a ∈ V₁ ↔ Q.side = true) → e₁ ≠ e₂ →
      a ∈ G.ends e₁ → a ∈ G.ends e₂ →
      (∀ w ∈ G.ends e₁, w ∈ V₁ ↔ Q.side = true) → (∀ w ∈ G.ends e₂, w ∈ V₁ ↔ Q.side = true) →
      G.ends e = s(a, v) → e = e₁ ∨ e = e₂ := by
    intro a e₁ e₂ ha hne12 ha1 ha2 hall1 hall2 hea
    by_contra hnot; push Not at hnot
    have h3 : ({e, e₁, e₂} : Finset E).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hnot.1, hnot.2]), Finset.card_pair hne12]
    cases hs : Q.side
    · have ha' : a ∉ V₁ := fun h => by rw [ha, hs] at h; cases h
      have hsub : ({e, e₁, e₂} : Finset E) ⊆ Finset.univ.filter fun f => a ∈ G.ends f ∧ ∀ w ∈ G.ends f, w ∉ V₁ := by
        intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hea ▸ Sym2.mem_mk_left _ _, fun w hw hw1 => ?_⟩
          rw [hea, Sym2.mem_iff] at hw; rcases hw with rfl | rfl
          · exact ha' hw1
          · rw [hvs, hs] at hw1; cases hw1
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1, fun w hw hw1 => by rw [hall1 w hw, hs] at hw1; cases hw1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2, fun w hw hw1 => by rw [hall2 w hw, hs] at hw1; cases hw1⟩
      have := (Finset.card_le_card hsub).trans (D.opt.deg2 a ha'); omega
    · have ha' : a ∈ V₁ := ha.mpr hs
      have hsub : ({e, e₁, e₂} : Finset E) ⊆ Finset.univ.filter fun f => a ∈ G.ends f ∧ ∀ w ∈ G.ends f, w ∈ V₁ := by
        intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hea ▸ Sym2.mem_mk_left _ _, fun w hw => ?_⟩
          rw [hea, Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact ha'; exact hvs.mpr hs
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1, fun w hw => (hall1 w hw).mpr hs⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2, fun w hw => (hall2 w hw).mpr hs⟩
      have := (Finset.card_le_card hsub).trans (D.opt.deg1 a ha'); omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at huQ ⊢
  rcases huQ with rfl | rfl | rfl | rfl
  · rcases h2of Q.v₁ Q.e₁₂ Q.e₄₁ (Q.v_side _ (by simp)) hndE.1.2.2 (Q.e₁₂_ends ▸ Sym2.mem_mk_left _ _) (Q.e₄₁_ends ▸ Sym2.mem_mk_right _ _)
      (fun w hw => by rw [Q.e₁₂_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact Q.v_side _ (by simp))
      (fun w hw => by rw [Q.e₄₁_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact Q.v_side _ (by simp)) he with rfl | rfl <;> simp
  · rcases h2of Q.v₂ Q.e₁₂ Q.e₂₃ (Q.v_side _ (by simp)) hndE.1.1 (Q.e₁₂_ends ▸ Sym2.mem_mk_right _ _) (Q.e₂₃_ends ▸ Sym2.mem_mk_left _ _)
      (fun w hw => by rw [Q.e₁₂_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact Q.v_side _ (by simp))
      (fun w hw => by rw [Q.e₂₃_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact Q.v_side _ (by simp)) he with rfl | rfl <;> simp
  · rcases h2of Q.v₃ Q.e₂₃ Q.e₃₄ (Q.v_side _ (by simp)) hndE.2.1.1 (Q.e₂₃_ends ▸ Sym2.mem_mk_right _ _) (Q.e₃₄_ends ▸ Sym2.mem_mk_left _ _)
      (fun w hw => by rw [Q.e₂₃_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact Q.v_side _ (by simp))
      (fun w hw => by rw [Q.e₃₄_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact Q.v_side _ (by simp)) he with rfl | rfl <;> simp
  · rcases h2of Q.v₄ Q.e₃₄ Q.e₄₁ (Q.v_side _ (by simp)) hndE.2.2.1 (Q.e₃₄_ends ▸ Sym2.mem_mk_right _ _) (Q.e₄₁_ends ▸ Sym2.mem_mk_left _ _)
      (fun w hw => by rw [Q.e₃₄_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact Q.v_side _ (by simp))
      (fun w hw => by rw [Q.e₄₁_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> exact Q.v_side _ (by simp)) he with rfl | rfl <;> simp


private lemma GlobalColorState.uniq_opp {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    {D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃} (g : GlobalColorState D)
    (side : Bool) (v : V)
    (hdeg : if side then G.subDegree F₂ v = 1 else G.subDegree F₁ v = 1) :
    ∃ (e : E) (c : Fin 3),
      (if side then e ∈ F₂ else e ∈ F₁) ∧ v ∈ G.ends e ∧
      g.fe e = some (colSide (!side) c) ∧
      (∀ e' : E, (if side then e' ∈ F₂ else e' ∈ F₁) → v ∈ G.ends e' → e' = e) := by
  cases side <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdeg ⊢
  · rw [G.subDegree_eq_card_filter] at hdeg
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (F₁.filter fun e => v ∈ G.ends e).card)
    obtain ⟨heF, hve⟩ := Finset.mem_filter.mp he
    obtain ⟨c, hc⟩ := g.fe_F1_pal e heF
    exact ⟨e, c, heF, hve, hc,
      fun e' h1 h2 => Finset.card_le_one.mp hdeg.le e' (Finset.mem_filter.mpr ⟨h1, h2⟩) e he⟩
  · rw [G.subDegree_eq_card_filter] at hdeg
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (F₂.filter fun e => v ∈ G.ends e).card)
    obtain ⟨heF, hve⟩ := Finset.mem_filter.mp he
    obtain ⟨c, hc⟩ := g.fe_F2_pal e heF
    exact ⟨e, c, heF, hve, hc,
      fun e' h1 h2 => Finset.card_le_one.mp hdeg.le e' (Finset.mem_filter.mpr ⟨h1, h2⟩) e he⟩

private lemma F3_only_oc {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃)
    (C : BadOddCycle G V₁ π F₃) (hC : C ∈ D.oddCycles)
    (v : V) (hv : v ∈ C.vs) (e : E) (he3 : e ∈ F₃) (hve : v ∈ G.ends e) :
    e ∈ C.es := by
  rcases (D.F3_edges_cover e).mp he3 with ⟨C', hC', heC'⟩ | ⟨P', hP', heP'⟩ | ⟨Q', hQ', heQ'⟩
  · by_cases hCC' : C' = C
    · exact hCC' ▸ heC'
    · exfalso
      have hsym : ∀ {l : List (BadOddCycle G V₁ π F₃)},
          l.Pairwise (fun A B => ∀ w, w ∈ A.vs → w ∉ B.vs) →
          ∀ A ∈ l, ∀ B ∈ l, A ≠ B → ∀ w, w ∈ A.vs → w ∉ B.vs := by
        intro l hpw; induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.pairwise_cons] at hpw; intro A hA B hB hne w hwA hwB
          rcases List.mem_cons.mp hA with rfl | hA'
          · rcases List.mem_cons.mp hB with rfl | hB'
            · exact hne rfl
            · exact hpw.1 B hB' w hwA hwB
          · rcases List.mem_cons.mp hB with rfl | hB'
            · exact hpw.1 A hA' w hwB hwA
            · exact ih hpw.2 A hA' B hB' hne w hwA hwB
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp heC'
      have hi' : i < C'.vs.length := by have := C'.len_eq; omega
      rw [C'.ends_ok i hi', Sym2.mem_iff] at hve
      rcases hve with rfl | rfl <;> exact hsym D.oddCycles_nodup C hC C' hC' (Ne.symm hCC') _ hv (List.getElem_mem _)
  · exfalso; simp only [List.mem_cons, List.not_mem_nil, or_false] at heP'
    rcases heP' with rfl | rfl | rfl
    · rw [P'.e₁₂_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact D.disj_odd_path C hC P' hP' _ hv (by simp)
    · rw [P'.e₂₃_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact D.disj_odd_path C hC P' hP' _ hv (by simp)
    · rw [P'.e₃₄_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact D.disj_odd_path C hC P' hP' _ hv (by simp)
  · exfalso; simp only [List.mem_cons, List.not_mem_nil, or_false] at heQ'
    rcases heQ' with rfl | rfl | rfl | rfl
    · rw [Q'.e₁₂_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact D.disj_odd_four C hC Q' hQ' _ hv (by simp)
    · rw [Q'.e₂₃_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact D.disj_odd_four C hC Q' hQ' _ hv (by simp)
    · rw [Q'.e₃₄_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact D.disj_odd_four C hC Q' hQ' _ hv (by simp)
    · rw [Q'.e₄₁_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact D.disj_odd_four C hC Q' hQ' _ hv (by simp)

private lemma F3_only_bp {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃)
    (P : BadPath G V₁ π F₁ F₂ F₃) (hP : P ∈ D.badPaths)
    (v : V) (hv : v ∈ [P.v₁, P.v₂, P.v₃, P.v₄]) (e : E) (he3 : e ∈ F₃) (hve : v ∈ G.ends e) :
    e ∈ [P.e₁₂, P.e₂₃, P.e₃₄] := by
  rcases (D.F3_edges_cover e).mp he3 with ⟨C', hC', heC'⟩ | ⟨P', hP', heP'⟩ | ⟨Q', hQ', heQ'⟩
  · exfalso
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp heC'
    have hi' : i < C'.vs.length := by have := C'.len_eq; omega
    rw [C'.ends_ok i hi', Sym2.mem_iff] at hve
    rcases hve with rfl | rfl <;> exact D.disj_odd_path C' hC' P hP _ (List.getElem_mem _) hv
  · by_cases hPP' : P' = P
    · exact hPP' ▸ heP'
    · exfalso
      have hsym : ∀ {l : List (BadPath G V₁ π F₁ F₂ F₃)},
          l.Pairwise (fun A B => ∀ w, w ∈ [A.v₁, A.v₂, A.v₃, A.v₄] → w ∉ [B.v₁, B.v₂, B.v₃, B.v₄]) →
          ∀ A ∈ l, ∀ B ∈ l, A ≠ B → ∀ w, w ∈ [A.v₁, A.v₂, A.v₃, A.v₄] → w ∉ [B.v₁, B.v₂, B.v₃, B.v₄] := by
        intro l hpw; induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.pairwise_cons] at hpw; intro A hA B hB hne w hwA hwB
          rcases List.mem_cons.mp hA with rfl | hA'
          · rcases List.mem_cons.mp hB with rfl | hB'
            · exact hne rfl
            · exact hpw.1 B hB' w hwA hwB
          · rcases List.mem_cons.mp hB with rfl | hB'
            · exact hpw.1 A hA' w hwB hwA
            · exact ih hpw.2 A hA' B hB' hne w hwA hwB
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heP'
      rcases heP' with rfl | rfl | rfl
      · rw [P'.e₁₂_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact hsym D.badPaths_nodup P hP P' hP' (Ne.symm hPP') _ hv (by simp)
      · rw [P'.e₂₃_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact hsym D.badPaths_nodup P hP P' hP' (Ne.symm hPP') _ hv (by simp)
      · rw [P'.e₃₄_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact hsym D.badPaths_nodup P hP P' hP' (Ne.symm hPP') _ hv (by simp)
  · exfalso; simp only [List.mem_cons, List.not_mem_nil, or_false] at heQ'
    rcases heQ' with rfl | rfl | rfl | rfl
    · rw [Q'.e₁₂_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact D.disj_path_four P hP Q' hQ' _ hv (by simp)
    · rw [Q'.e₂₃_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact D.disj_path_four P hP Q' hQ' _ hv (by simp)
    · rw [Q'.e₃₄_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact D.disj_path_four P hP Q' hQ' _ hv (by simp)
    · rw [Q'.e₄₁_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact D.disj_path_four P hP Q' hQ' _ hv (by simp)

private lemma F3_only_fc {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃)
    (Q : SpecialFourCycle G V₁ π F₁ F₂ F₃) (hQ : Q ∈ D.fourCycles)
    (v : V) (hv : v ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄]) (e : E) (he3 : e ∈ F₃) (hve : v ∈ G.ends e) :
    e ∈ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁] := by
  rcases (D.F3_edges_cover e).mp he3 with ⟨C', hC', heC'⟩ | ⟨P', hP', heP'⟩ | ⟨Q', hQ', heQ'⟩
  · exfalso
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp heC'
    have hi' : i < C'.vs.length := by have := C'.len_eq; omega
    rw [C'.ends_ok i hi', Sym2.mem_iff] at hve
    rcases hve with rfl | rfl <;> exact D.disj_odd_four C' hC' Q hQ _ (List.getElem_mem _) hv
  · exfalso; simp only [List.mem_cons, List.not_mem_nil, or_false] at heP'
    rcases heP' with rfl | rfl | rfl
    · rw [P'.e₁₂_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact D.disj_path_four P' hP' Q hQ _ (by simp) hv
    · rw [P'.e₂₃_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact D.disj_path_four P' hP' Q hQ _ (by simp) hv
    · rw [P'.e₃₄_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact D.disj_path_four P' hP' Q hQ _ (by simp) hv
  · by_cases hQQ' : Q' = Q
    · exact hQQ' ▸ heQ'
    · exfalso
      have hsym : ∀ {l : List (SpecialFourCycle G V₁ π F₁ F₂ F₃)},
          l.Pairwise (fun A B => ∀ w, w ∈ [A.v₁, A.v₂, A.v₃, A.v₄] → w ∉ [B.v₁, B.v₂, B.v₃, B.v₄]) →
          ∀ A ∈ l, ∀ B ∈ l, A ≠ B → ∀ w, w ∈ [A.v₁, A.v₂, A.v₃, A.v₄] → w ∉ [B.v₁, B.v₂, B.v₃, B.v₄] := by
        intro l hpw; induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.pairwise_cons] at hpw; intro A hA B hB hne w hwA hwB
          rcases List.mem_cons.mp hA with rfl | hA'
          · rcases List.mem_cons.mp hB with rfl | hB'
            · exact hne rfl
            · exact hpw.1 B hB' w hwA hwB
          · rcases List.mem_cons.mp hB with rfl | hB'
            · exact hpw.1 A hA' w hwB hwA
            · exact ih hpw.2 A hA' B hB' hne w hwA hwB
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heQ'
      rcases heQ' with rfl | rfl | rfl | rfl
      · rw [Q'.e₁₂_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact hsym D.fourCycles_nodup Q hQ Q' hQ' (Ne.symm hQQ') _ hv (by simp)
      · rw [Q'.e₂₃_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact hsym D.fourCycles_nodup Q hQ Q' hQ' (Ne.symm hQQ') _ hv (by simp)
      · rw [Q'.e₃₄_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact hsym D.fourCycles_nodup Q hQ Q' hQ' (Ne.symm hQQ') _ hv (by simp)
      · rw [Q'.e₄₁_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact hsym D.fourCycles_nodup Q hQ Q' hQ' (Ne.symm hQQ') _ hv (by simp)

private lemma edge_part_decomp {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃) (e : E) :
    e ∈ π ∨ e ∈ F₁ ∨ e ∈ F₂ ∨ e ∈ F₃ := by
  have h : e ∈ π ∪ F₁ ∪ F₂ ∪ F₃ := D.cover ▸ Finset.mem_univ e
  simp only [Finset.mem_union] at h
  rcases h with ((h1 | h2) | h3) | h4
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr h4))

private lemma stage5_oc_one {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃)
    (g : GlobalColorState D) (C : BadOddCycle G V₁ π F₃) (hC : C ∈ D.oddCycles)
    (hC_shrink : ∀ e₀ e₂ : E, (if C.side then e₀ ∈ F₂ ∧ e₂ ∈ F₂ else e₀ ∈ F₁ ∧ e₂ ∈ F₁) →
      C.vs[0]'(by have := C.len_ge; omega) ∈ G.ends e₀ →
      C.vs[2]'(by have := C.len_ge; omega) ∈ G.ends e₂ → g.fe e₀ ≠ g.fe e₂)
    (hC_init : ∀ (k : ℕ) (hk : k < C.es.length),
      if 2 ≤ k ∧ k % 2 = 0 then ∃ c : Fin 3, g.fe (C.es[k]'hk) = some (colSide C.side c)
      else g.fe (C.es[k]'hk) = none) :
    ∃ g' : GlobalColorState D,
      g'.fv = g.fv ∧
      (∀ e, e ∉ C.es → g'.fe e = g.fe e) ∧
      (∀ e ∈ C.es, (g'.fe e).isSome) := by
  classical
  have hlen := C.len_ge; have hodd := C.len_odd; have heq := C.len_eq
  -- Extract the unique opposite-side `F_opp` edge color `a(v)` at every `v ∈ C.vs`!
  have ha_ex : ∀ v ∈ C.vs, ∃ (e : E) (c : Fin 3),
      (if C.side then e ∈ F₂ else e ∈ F₁) ∧ v ∈ G.ends e ∧
      g.fe e = some (colSide (!C.side) c) ∧
      (∀ e' : E, (if C.side then e' ∈ F₂ else e' ∈ F₁) → v ∈ G.ends e' → e' = e) := fun v hv => by
    have hdeg := D.oddCycle_deg1 C hC v hv
    exact g.uniq_opp C.side v (by cases C.side <;> simp [hdeg.1, hdeg.2])
  choose eOpp aOpp heOpp_F heOpp_v heOpp_col heOpp_uniq using ha_ex
  -- Shrinking inequality: `aOpp (C.vs[0]) ≠ aOpp (C.vs[2])`!
  have ha0_ne_a2 : aOpp (C.vs[0]'(by omega)) (List.getElem_mem _) ≠
      aOpp (C.vs[2]'(by omega)) (List.getElem_mem _) := by
    intro heq
    have h0 := heOpp_col _ (List.getElem_mem (by omega : 0 < C.vs.length))
    have h2 := heOpp_col _ (List.getElem_mem (by omega : 2 < C.vs.length))
    have hF0 := heOpp_F _ (List.getElem_mem (by omega : 0 < C.vs.length))
    have hF2 := heOpp_F _ (List.getElem_mem (by omega : 2 < C.vs.length))
    have hv0 := heOpp_v _ (List.getElem_mem (by omega : 0 < C.vs.length))
    have hv2 := heOpp_v _ (List.getElem_mem (by omega : 2 < C.vs.length))
    exact hC_shrink _ _
      (by cases hs : C.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hF0 hF2 ⊢ <;> exact ⟨hF0, hF2⟩)
      hv0 hv2 (h0.trans (by rw [heq]; exact h2.symm))
  -- Pick colors for `C.es[0], C.es[1]` and for each odd `k ≥ 3` (`k = 3, 5, ..., 2t - 1`)!
  obtain ⟨b0, b1, hb01, hb0_a1, hb1_a1, hb0_a0, hb1_a2⟩ :=
    stage5_pair_exists (aOpp _ (List.getElem_mem (by omega : 0 < C.vs.length)))
      (aOpp _ (List.getElem_mem (by omega : 1 < C.vs.length)))
      (aOpp _ (List.getElem_mem (by omega : 2 < C.vs.length))) ha0_ne_a2
  have hbk_ex : ∀ (k : ℕ) (hk : k < C.es.length),
      ∃ bk : Fin 3, bk ≠ aOpp (C.vs[k]'(by omega)) (List.getElem_mem _) ∧
        bk ≠ aOpp (C.vs[(k + 1) % C.vs.length]'(Nat.mod_lt _ (by omega))) (List.getElem_mem _) :=
    fun k hk => exists_fin3_ne_two _ _
  choose bk hbk_l hbk_r using hbk_ex
  -- Define `fe'` updating ONLY the uncolored indices (`k = 0`, `k = 1`, or `k % 2 = 1`) of `C.es`!
  let newCol (k : ℕ) (hk : k < C.es.length) : Fin 3 :=
    if k = 0 then b0 else if k = 1 then b1 else bk k hk
  let fe' : E → Option (Fin 6) := fun e =>
    if h : ∃ (k : ℕ) (hk : k < C.es.length), e = C.es[k]'hk ∧ ¬ (2 ≤ k ∧ k % 2 = 0) then
      some (colSide (!C.side) (newCol h.choose h.choose_spec.choose))
    else g.fe e
  have hfe'_idx : ∀ (k : ℕ) (hk : k < C.es.length), ¬ (2 ≤ k ∧ k % 2 = 0) →
      fe' (C.es[k]'hk) = some (colSide (!C.side) (newCol k hk)) := by
    intro k hk hnot
    have hex : ∃ (k' : ℕ) (hk' : k' < C.es.length), C.es[k]'hk = C.es[k']'hk' ∧ ¬ (2 ≤ k' ∧ k' % 2 = 0) :=
      ⟨k, hk, rfl, hnot⟩
    dsimp only [fe']; simp only [hex, ↓reduceDIte]
    have hk_eq : hex.choose = k := (congrArg Fin.val (List.nodup_iff_injective_getElem.mp C.es_nodup
      (a₁ := ⟨k, hk⟩) (a₂ := ⟨hex.choose, hex.choose_spec.choose⟩) hex.choose_spec.choose_spec.1)).symm
    congr 2
    have hnc : ∀ (j : ℕ) (hj : j < C.es.length), j = k → newCol j hj = newCol k hk := by
      intro j hj hjk; subst hjk; rfl
    exact hnc hex.choose hex.choose_spec.choose hk_eq
  have hfe'_out : ∀ e, (∀ (k : ℕ) (hk : k < C.es.length), ¬ (2 ≤ k ∧ k % 2 = 0) → e ≠ C.es[k]'hk) →
      fe' e = g.fe e := fun e hall => by
    have hnex : ¬ ∃ (k : ℕ) (hk : k < C.es.length), e = C.es[k]'hk ∧ ¬ (2 ≤ k ∧ k % 2 = 0) := by
      rintro ⟨k, hk, rfl, hnot⟩; exact hall k hk hnot rfl
    dsimp only [fe']; simp only [hnex, ↓reduceDIte]
  have hfe'_notC : ∀ e, e ∉ C.es → fe' e = g.fe e := fun e he =>
    hfe'_out e fun k hk _ h => he (h ▸ List.getElem_mem hk)
  -- Verify EVERY newly colored edge `C.es[k]` (`¬ (2 ≤ k ∧ k % 2 = 0)`) has NO conflict with any adjacent edge/vertex!
  have hnew_compat_all : ∀ (k : ℕ) (hk : k < C.es.length) (hnot : ¬ (2 ≤ k ∧ k % 2 = 0)),
      (∀ v c, v ∈ G.ends (C.es[k]'hk) → g.fv v = some c → c ≠ colSide (!C.side) (newCol k hk)) ∧
      (∀ e₂ c₂, e₂ ≠ C.es[k]'hk → (∃ v, v ∈ G.ends (C.es[k]'hk) ∧ v ∈ G.ends e₂) →
        fe' e₂ = some c₂ → colSide (!C.side) (newCol k hk) ≠ c₂) := by
    intro k hk hnot
    have hk' : k < C.vs.length := by omega
    have hendk := C.ends_ok k hk'
    constructor
    · intro v c hve hvc
      have hv_side : v ∈ V₁ ↔ C.side = true := by
        rw [hendk, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact C.vs_side _ (List.getElem_mem _)
      have hcp := (g.fv_palette v c hvc).symm.trans hv_side
      intro heq; rw [heq] at hcp
      cases hs : C.side <;> simp [hs, colSide, col1_6, col2_6] at hcp
    · intro e₂ c₂ hne ⟨v, hv1, hv2⟩ hc2
      have hvC : v ∈ C.vs := by
        rw [hendk, Sym2.mem_iff] at hv1; rcases hv1 with rfl | rfl <;> exact List.getElem_mem _
      rcases edge_part_decomp D e₂ with hpi | hF1 | hF2 | hF3
      · have hnC : e₂ ∉ C.es := fun h => C.es_not_pi e₂ h hpi
        rw [hfe'_notC e₂ hnC, g.fe_pi_none e₂ hpi] at hc2; cases hc2
      · have hnC : e₂ ∉ C.es := fun h => Finset.disjoint_left.mp D.disj13 hF1 (C.es_in_F3 e₂ h)
        rw [hfe'_notC e₂ hnC] at hc2
        cases hs : C.side
        · have heq_e := heOpp_uniq v hvC e₂ (by simp [hs, hF1]) hv2
          rw [heq_e, heOpp_col v hvC] at hc2; rw [← Option.some.inj hc2]
          intro hcol; rw [hs] at hcol; have ha := colSide_inj (!false) hcol
          rw [hendk, Sym2.mem_iff] at hv1
          rcases hv1 with rfl | rfl
          · dsimp only [newCol] at ha
            split_ifs at ha with h0 h1
            · subst h0; exact hb0_a0 ha
            · subst h1; exact hb1_a1 ha
            · exact hbk_l k hk ha
          · dsimp only [newCol] at ha
            split_ifs at ha with h0 h1
            · subst h0
              have h1m : (0 + 1) % C.vs.length = 1 := Nat.mod_eq_of_lt (by omega)
              exact hb0_a1 (by simpa [h1m] using ha)
            · subst h1
              have h2m : (1 + 1) % C.vs.length = 2 := Nat.mod_eq_of_lt (by omega)
              exact hb1_a2 (by simpa [h2m] using ha)
            · exact hbk_r k hk ha
        · obtain ⟨c', hc'⟩ := g.fe_F1_pal e₂ hF1
          rw [hc'] at hc2; rw [← Option.some.inj hc2]
          exact (col1_ne_col2 c' (newCol k hk)).symm
      · have hnC : e₂ ∉ C.es := fun h => Finset.disjoint_left.mp D.disj23 hF2 (C.es_in_F3 e₂ h)
        rw [hfe'_notC e₂ hnC] at hc2
        cases hs : C.side
        · obtain ⟨c', hc'⟩ := g.fe_F2_pal e₂ hF2
          rw [hc'] at hc2; rw [← Option.some.inj hc2]
          exact col1_ne_col2 (newCol k hk) c'
        · have heq_e := heOpp_uniq v hvC e₂ (by simp [hs, hF2]) hv2
          rw [heq_e, heOpp_col v hvC] at hc2; rw [← Option.some.inj hc2]
          intro hcol; rw [hs] at hcol; have ha := colSide_inj (!true) hcol
          rw [hendk, Sym2.mem_iff] at hv1
          rcases hv1 with rfl | rfl
          · dsimp only [newCol] at ha
            split_ifs at ha with h0 h1
            · subst h0; exact hb0_a0 ha
            · subst h1; exact hb1_a1 ha
            · exact hbk_l k hk ha
          · dsimp only [newCol] at ha
            split_ifs at ha with h0 h1
            · subst h0
              have h1m : (0 + 1) % C.vs.length = 1 := Nat.mod_eq_of_lt (by omega)
              exact hb0_a1 (by simpa [h1m] using ha)
            · subst h1
              have h2m : (1 + 1) % C.vs.length = 2 := Nat.mod_eq_of_lt (by omega)
              exact hb1_a2 (by simpa [h2m] using ha)
            · exact hbk_r k hk ha
      · -- `e₂ ∈ F₃` → by `hF3_only_oc`, `e₂ = C.es[k₂]`!
        have he2_C := F3_only_oc D C hC v hvC e₂ hF3 hv2
        obtain ⟨k₂, hk₂, rfl⟩ := List.mem_iff_getElem.mp he2_C
        have hk₂' : k₂ < C.vs.length := by omega
        have hkne : k₂ ≠ k := fun h => hne (by subst h; rfl)
        by_cases heven2 : 2 ≤ k₂ ∧ k₂ % 2 = 0
        · -- `C.es[k₂]` was colored in Stage 3 with `colSide C.side` (OPPOSITE palette!)
          have hnot_upd : ∀ (j : ℕ) (hj : j < C.es.length), ¬ (2 ≤ j ∧ j % 2 = 0) → C.es[k₂]'hk₂ ≠ C.es[j]'hj := fun j hj hnj heq => by
            have hkj := congrArg Fin.val (List.nodup_iff_injective_getElem.mp C.es_nodup (a₁ := ⟨k₂, hk₂⟩) (a₂ := ⟨j, hj⟩) heq)
            dsimp at hkj; exact hnj (hkj ▸ heven2)
          rw [hfe'_out _ hnot_upd] at hc2
          have hi2 := hC_init k₂ hk₂; simp only [heven2] at hi2
          obtain ⟨c', hc'⟩ := hi2
          rw [hc'] at hc2; rw [← Option.some.inj hc2]
          exact (colSide_ne_opp C.side c' (newCol k hk)).symm
        · -- Both `k` and `k₂` are in `{0, 1, 3, 5, ..., 2t-1}` AND share a vertex `v` → MUST be `{k, k₂} = {0, 1}`!
          rw [hfe'_idx k₂ hk₂ heven2] at hc2; rw [← Option.some.inj hc2]
          have hpair : (k = 0 ∧ k₂ = 1) ∨ (k = 1 ∧ k₂ = 0) := by
            have hend2 := C.ends_ok k₂ hk₂'
            rw [hendk, Sym2.mem_iff] at hv1; rw [hend2, Sym2.mem_iff] at hv2
            have hinj := List.nodup_iff_injective_getElem.mp C.vs_nodup
            rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
            · have := congrArg Fin.val (hinj (a₁ := ⟨k, hk'⟩) (a₂ := ⟨k₂, hk₂'⟩) h); dsimp at this; omega
            · have hthis := congrArg Fin.val (hinj (a₁ := ⟨k, hk'⟩) (a₂ := ⟨(k₂ + 1) % C.vs.length, Nat.mod_lt _ (by omega)⟩) h)
              dsimp at hthis
              by_cases hlt : k₂ + 1 < C.vs.length
              · rw [Nat.mod_eq_of_lt hlt] at hthis; omega
              · have hlen_eq : k₂ + 1 = C.vs.length := by omega
                rw [hlen_eq, Nat.mod_self] at hthis; omega
            · have hthis := congrArg Fin.val (hinj (a₁ := ⟨(k + 1) % C.vs.length, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨k₂, hk₂'⟩) h)
              dsimp at hthis
              by_cases hlt : k + 1 < C.vs.length
              · rw [Nat.mod_eq_of_lt hlt] at hthis; omega
              · have hlen_eq : k + 1 = C.vs.length := by omega
                rw [hlen_eq, Nat.mod_self] at hthis; omega
            · have hthis := congrArg Fin.val (hinj (a₁ := ⟨(k + 1) % C.vs.length, Nat.mod_lt _ (by omega)⟩)
                (a₂ := ⟨(k₂ + 1) % C.vs.length, Nat.mod_lt _ (by omega)⟩) h)
              dsimp at hthis
              by_cases h1 : k + 1 < C.vs.length <;> by_cases h2 : k₂ + 1 < C.vs.length
              · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hthis; omega
              · have hlen_eq : k₂ + 1 = C.vs.length := by omega
                rw [Nat.mod_eq_of_lt h1, hlen_eq, Nat.mod_self] at hthis; omega
              · have hlen_eq : k + 1 = C.vs.length := by omega
                rw [hlen_eq, Nat.mod_self, Nat.mod_eq_of_lt h2] at hthis; omega
              · omega
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · intro h; exact hb01 (colSide_inj (!C.side) (by simpa [newCol] using h))
          · intro h; exact hb01.symm (colSide_inj (!C.side) (by simpa [newCol] using h))
  refine ⟨{ fv := g.fv, fe := fe', fv_proper := g.fv_proper
            fe_proper := fun e₁ e₂ hne hinc c₁ c₂ h1 h2 => by
              by_cases hu1 : ∃ (k : ℕ) (hk : k < C.es.length), e₁ = C.es[k]'hk ∧ ¬ (2 ≤ k ∧ k % 2 = 0)
              · obtain ⟨k, hk, rfl, hnot⟩ := hu1
                rw [hfe'_idx k hk hnot] at h1; rw [← Option.some.inj h1]
                exact (hnew_compat_all k hk hnot).2 e₂ c₂ hne.symm hinc h2
              · by_cases hu2 : ∃ (k : ℕ) (hk : k < C.es.length), e₂ = C.es[k]'hk ∧ ¬ (2 ≤ k ∧ k % 2 = 0)
                · obtain ⟨k, hk, rfl, hnot⟩ := hu2
                  rw [hfe'_idx k hk hnot] at h2; rw [← Option.some.inj h2]
                  exact ((hnew_compat_all k hk hnot).2 e₁ c₁ hne (by rcases hinc with ⟨v, a, b⟩; exact ⟨v, b, a⟩) h1).symm
                · push Not at hu1 hu2
                  rw [hfe'_out e₁ (fun k hk hnot heq => hnot (hu1 k hk heq))] at h1
                  rw [hfe'_out e₂ (fun k hk hnot heq => hnot (hu2 k hk heq))] at h2
                  exact g.fe_proper e₁ e₂ hne hinc c₁ c₂ h1 h2
            fv_fe_compat := fun v e c₁ c₂ hv h1 h2 => by
              by_cases hu : ∃ (k : ℕ) (hk : k < C.es.length), e = C.es[k]'hk ∧ ¬ (2 ≤ k ∧ k % 2 = 0)
              · obtain ⟨k, hk, rfl, hnot⟩ := hu
                rw [hfe'_idx k hk hnot] at h2; rw [← Option.some.inj h2]
                exact (hnew_compat_all k hk hnot).1 v c₁ hv h1
              · push Not at hu; rw [hfe'_out e (fun k hk hnot heq => hnot (hu k hk heq))] at h2
                exact g.fv_fe_compat v e c₁ c₂ hv h1 h2
            fe_pi_none := fun e hpi => by
              rw [hfe'_notC e (fun h => C.es_not_pi e h hpi)]; exact g.fe_pi_none e hpi
            fv_palette := g.fv_palette
            fe_F1_pal := fun e h1 => by
              rw [hfe'_notC e (fun h => Finset.disjoint_left.mp D.disj13 h1 (C.es_in_F3 e h))]
              exact g.fe_F1_pal e h1
            fe_F2_pal := fun e h2 => by
              rw [hfe'_notC e (fun h => Finset.disjoint_left.mp D.disj23 h2 (C.es_in_F3 e h))]
              exact g.fe_F2_pal e h2
            fe_badPath_e34_pal := fun P hP => by
              have hnC : P.e₃₄ ∉ C.es := fun h => by
                obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp h
                have hi' : i < C.vs.length := by have := C.len_eq; omega
                have hm : C.vs[i]'hi' ∈ G.ends P.e₃₄ := heq ▸ (C.ends_ok i hi') ▸ Sym2.mem_mk_left _ _
                rw [P.e₃₄_ends, Sym2.mem_iff] at hm
                rcases hm with hm | hm <;> exact D.disj_odd_path C hC P hP _ (List.getElem_mem hi') (by rw [hm]; simp)
              rw [hfe'_notC P.e₃₄ hnC]; exact g.fe_badPath_e34_pal P hP },
    rfl, hfe'_notC, fun e he => by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
      by_cases heven : 2 ≤ k ∧ k % 2 = 0
      · have hnot_upd : ∀ (j : ℕ) (hj : j < C.es.length), ¬ (2 ≤ j ∧ j % 2 = 0) → C.es[k]'hk ≠ C.es[j]'hj := fun j hj hnj heq => by
          have hkj := congrArg Fin.val (List.nodup_iff_injective_getElem.mp C.es_nodup (a₁ := ⟨k, hk⟩) (a₂ := ⟨j, hj⟩) heq)
          dsimp at hkj; exact hnj (hkj ▸ heven)
        dsimp only; rw [hfe'_out _ hnot_upd]
        have hi := hC_init k hk; simp only [heven] at hi
        obtain ⟨c, hc⟩ := hi; rw [hc]; rfl
      · dsimp only; rw [hfe'_idx k hk heven]; rfl⟩
-- Fold Stage 5 over all `D.oddCycles`!

private lemma stage5_bp_one {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃)
    (g : GlobalColorState D) (P : BadPath G V₁ π F₁ F₂ F₃) (hP : P ∈ D.badPaths)
    (hP_shrink : ∀ e₁ e₃ : E, (if P.side then e₁ ∈ F₂ ∧ e₃ ∈ F₂ else e₁ ∈ F₁ ∧ e₃ ∈ F₁) →
      P.v₁ ∈ G.ends e₁ → P.v₃ ∈ G.ends e₃ → g.fe e₁ ≠ g.fe e₃) :
    ∃ g' : GlobalColorState D,
      g'.fv = g.fv ∧
      (∀ e, e ≠ P.e₁₂ → e ≠ P.e₂₃ → g'.fe e = g.fe e) ∧
      (g'.fe P.e₁₂).isSome ∧ (g'.fe P.e₂₃).isSome := by
  classical
  have hndV := P.nodup; have hndE := P.edges_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndV hndE
  have hd1 : if P.side then G.subDegree F₂ P.v₁ = 1 else G.subDegree F₁ P.v₁ = 1 := by
    have h := P.deg_v1; cases hs : P.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> [exact h.1; exact h.2]
  have hd2 : if P.side then G.subDegree F₂ P.v₂ = 1 else G.subDegree F₁ P.v₂ = 1 := by
    cases P.side; exact P.deg_v2.1; exact P.deg_v2.2
  have hd3 : if P.side then G.subDegree F₂ P.v₃ = 1 else G.subDegree F₁ P.v₃ = 1 := by
    cases P.side; exact P.deg_v3.1; exact P.deg_v3.2
  obtain ⟨eo1, a1, ho1_F, ho1_v, ho1_col, ho1_u⟩ := g.uniq_opp P.side P.v₁ hd1
  obtain ⟨eo2, a2, ho2_F, ho2_v, ho2_col, ho2_u⟩ := g.uniq_opp P.side P.v₂ hd2
  obtain ⟨eo3, a3, ho3_F, ho3_v, ho3_col, ho3_u⟩ := g.uniq_opp P.side P.v₃ hd3
  -- Shrinking inequality: `a1 ≠ a3`!
  have ha13 : a1 ≠ a3 := fun heq => hP_shrink eo1 eo3
    (by cases hs : P.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at ho1_F ho3_F ⊢ <;> exact ⟨ho1_F, ho3_F⟩)
    ho1_v ho3_v (ho1_col.trans (by rw [heq]; exact ho3_col.symm))
  obtain ⟨b12, b23, hb_ne, hb12_a2, hb23_a2, hb12_a1, hb23_a3⟩ := stage5_pair_exists a1 a2 a3 ha13
  let fe' := Function.update (Function.update g.fe P.e₁₂ (some (colSide (!P.side) b12))) P.e₂₃ (some (colSide (!P.side) b23))
  have hfe'_12 : fe' P.e₁₂ = some (colSide (!P.side) b12) := by simp [fe', hndE.1.1]
  have hfe'_23 : fe' P.e₂₃ = some (colSide (!P.side) b23) := by simp [fe']
  have hfe'_out : ∀ e, e ≠ P.e₁₂ → e ≠ P.e₂₃ → fe' e = g.fe e := fun e h1 h2 => by simp [fe', h1, h2]
  have hcompat_pair : ∀ (e₁ : E) (b : Fin 3), ((e₁ = P.e₁₂ ∧ b = b12) ∨ (e₁ = P.e₂₃ ∧ b = b23)) →
      (∀ v c, v ∈ G.ends e₁ → g.fv v = some c → c ≠ colSide (!P.side) b) ∧
      (∀ e₂ c₂, e₂ ≠ e₁ → (∃ v, v ∈ G.ends e₁ ∧ v ∈ G.ends e₂) → fe' e₂ = some c₂ → colSide (!P.side) b ≠ c₂) := by
    intro e₁ b he1b
    have he1_ends : (e₁ = P.e₁₂ ∧ b = b12 ∧ G.ends e₁ = s(P.v₁, P.v₂)) ∨
        (e₁ = P.e₂₃ ∧ b = b23 ∧ G.ends e₁ = s(P.v₂, P.v₃)) := by
      rcases he1b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, P.e₁₂_ends⟩
      · exact Or.inr ⟨rfl, rfl, P.e₂₃_ends⟩
    constructor
    · intro v c hve hvc
      have hvs : v ∈ V₁ ↔ P.side = true := by
        rcases he1_ends with ⟨_, _, hend⟩ | ⟨_, _, hend⟩ <;> rw [hend, Sym2.mem_iff] at hve <;>
          rcases hve with rfl | rfl <;> exact P.v_side _ (by simp)
      have hcp := (g.fv_palette v c hvc).symm.trans hvs
      intro heq; rw [heq] at hcp
      cases hs : P.side <;> simp [hs, colSide, col1_6, col2_6] at hcp
    · intro e₂ c₂ hne ⟨v, hv1, hv2⟩ hc2
      have hvP : v ∈ [P.v₁, P.v₂, P.v₃, P.v₄] := by
        rcases he1_ends with ⟨_, _, hend⟩ | ⟨_, _, hend⟩ <;> rw [hend, Sym2.mem_iff] at hv1 <;>
          rcases hv1 with rfl | rfl <;> simp
      have hne_12_23_of : ∀ (h : e₂ ∉ F₃), e₂ ≠ P.e₁₂ ∧ e₂ ≠ P.e₂₃ := fun h =>
        ⟨fun heq => h (heq ▸ P.e₁₂_F3), fun heq => h (heq ▸ P.e₂₃_F3)⟩
      rcases edge_part_decomp D e₂ with hpi | hF1 | hF2 | hF3
      · have hn3 : e₂ ∉ F₃ := fun h3 => Finset.disjoint_left.mp D.disj_pi hpi (Finset.mem_union_right _ h3)
        rw [hfe'_out e₂ (hne_12_23_of hn3).1 (hne_12_23_of hn3).2, g.fe_pi_none e₂ hpi] at hc2; cases hc2
      · have hn3 : e₂ ∉ F₃ := fun h3 => Finset.disjoint_left.mp D.disj13 hF1 h3
        rw [hfe'_out e₂ (hne_12_23_of hn3).1 (hne_12_23_of hn3).2] at hc2
        cases hs : P.side
        · rcases he1_ends with ⟨rfl, rfl, hend⟩ | ⟨rfl, rfl, hend⟩ <;> rw [hend, Sym2.mem_iff] at hv1 <;> rcases hv1 with rfl | rfl
          · rw [ho1_u e₂ (by simp [hs, hF1]) hv2, ho1_col] at hc2; rw [← Option.some.inj hc2]; intro h; rw [hs] at h; exact hb12_a1 (colSide_inj (!false) h)
          · rw [ho2_u e₂ (by simp [hs, hF1]) hv2, ho2_col] at hc2; rw [← Option.some.inj hc2]; intro h; rw [hs] at h; exact hb12_a2 (colSide_inj (!false) h)
          · rw [ho2_u e₂ (by simp [hs, hF1]) hv2, ho2_col] at hc2; rw [← Option.some.inj hc2]; intro h; rw [hs] at h; exact hb23_a2 (colSide_inj (!false) h)
          · rw [ho3_u e₂ (by simp [hs, hF1]) hv2, ho3_col] at hc2; rw [← Option.some.inj hc2]; intro h; rw [hs] at h; exact hb23_a3 (colSide_inj (!false) h)
        · obtain ⟨c', hc'⟩ := g.fe_F1_pal e₂ hF1; rw [hc'] at hc2; rw [← Option.some.inj hc2]
          exact (col1_ne_col2 c' b).symm
      · have hn3 : e₂ ∉ F₃ := fun h3 => Finset.disjoint_left.mp D.disj23 hF2 h3
        rw [hfe'_out e₂ (hne_12_23_of hn3).1 (hne_12_23_of hn3).2] at hc2
        cases hs : P.side
        · obtain ⟨c', hc'⟩ := g.fe_F2_pal e₂ hF2; rw [hc'] at hc2; rw [← Option.some.inj hc2]
          exact col1_ne_col2 b c'
        · rcases he1_ends with ⟨rfl, rfl, hend⟩ | ⟨rfl, rfl, hend⟩ <;> rw [hend, Sym2.mem_iff] at hv1 <;> rcases hv1 with rfl | rfl
          · rw [ho1_u e₂ (by simp [hs, hF2]) hv2, ho1_col] at hc2; rw [← Option.some.inj hc2]; intro h; rw [hs] at h; exact hb12_a1 (colSide_inj (!true) h)
          · rw [ho2_u e₂ (by simp [hs, hF2]) hv2, ho2_col] at hc2; rw [← Option.some.inj hc2]; intro h; rw [hs] at h; exact hb12_a2 (colSide_inj (!true) h)
          · rw [ho2_u e₂ (by simp [hs, hF2]) hv2, ho2_col] at hc2; rw [← Option.some.inj hc2]; intro h; rw [hs] at h; exact hb23_a2 (colSide_inj (!true) h)
          · rw [ho3_u e₂ (by simp [hs, hF2]) hv2, ho3_col] at hc2; rw [← Option.some.inj hc2]; intro h; rw [hs] at h; exact hb23_a3 (colSide_inj (!true) h)
      · have he2P := F3_only_bp D P hP v hvP e₂ hF3 hv2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he2P
        rcases he2P with rfl | rfl | rfl
        · rcases he1b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd rfl hne
          · rw [hfe'_12] at hc2; rw [← Option.some.inj hc2]; exact fun h => hb_ne.symm (colSide_inj _ h)
        · rcases he1b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hfe'_23] at hc2; rw [← Option.some.inj hc2]; exact fun h => hb_ne (colSide_inj _ h)
          · exact absurd rfl hne
        · rw [hfe'_out P.e₃₄ (Ne.symm hndE.1.2.1) (Ne.symm hndE.2.1.1)] at hc2
          obtain ⟨c', hc'⟩ := g.fe_badPath_e34_pal P hP
          rw [hc'] at hc2; rw [← Option.some.inj hc2]
          exact (colSide_ne_opp P.side c' b).symm
  refine ⟨{ fv := g.fv, fe := fe', fv_proper := g.fv_proper
            fe_proper := fun e₁ e₂ hne hinc c₁ c₂ h1 h2 => by
              by_cases h1a : e₁ = P.e₁₂
              · subst h1a; rw [hfe'_12] at h1; rw [← Option.some.inj h1]
                exact (hcompat_pair _ b12 (Or.inl ⟨rfl, rfl⟩)).2 e₂ c₂ hne.symm hinc h2
              · by_cases h1b : e₁ = P.e₂₃
                · subst h1b; rw [hfe'_23] at h1; rw [← Option.some.inj h1]
                  exact (hcompat_pair _ b23 (Or.inr ⟨rfl, rfl⟩)).2 e₂ c₂ hne.symm hinc h2
                · by_cases h2a : e₂ = P.e₁₂
                  · subst h2a; rw [hfe'_12] at h2; rw [← Option.some.inj h2]
                    exact ((hcompat_pair _ b12 (Or.inl ⟨rfl, rfl⟩)).2 e₁ c₁ hne (by rcases hinc with ⟨v, a, b⟩; exact ⟨v, b, a⟩) h1).symm
                  · by_cases h2b : e₂ = P.e₂₃
                    · subst h2b; rw [hfe'_23] at h2; rw [← Option.some.inj h2]
                      exact ((hcompat_pair _ b23 (Or.inr ⟨rfl, rfl⟩)).2 e₁ c₁ hne (by rcases hinc with ⟨v, a, b⟩; exact ⟨v, b, a⟩) h1).symm
                    · rw [hfe'_out e₁ h1a h1b] at h1; rw [hfe'_out e₂ h2a h2b] at h2
                      exact g.fe_proper e₁ e₂ hne hinc c₁ c₂ h1 h2
            fv_fe_compat := fun v e c₁ c₂ hv h1 h2 => by
              by_cases ha : e = P.e₁₂
              · subst ha; rw [hfe'_12] at h2; rw [← Option.some.inj h2]
                exact (hcompat_pair _ b12 (Or.inl ⟨rfl, rfl⟩)).1 v c₁ hv h1
              · by_cases hb : e = P.e₂₃
                · subst hb; rw [hfe'_23] at h2; rw [← Option.some.inj h2]
                  exact (hcompat_pair _ b23 (Or.inr ⟨rfl, rfl⟩)).1 v c₁ hv h1
                · rw [hfe'_out e ha hb] at h2; exact g.fv_fe_compat v e c₁ c₂ hv h1 h2
            fe_pi_none := fun e hpi => by
              rw [hfe'_out e (fun h => Finset.disjoint_left.mp D.disj_pi hpi (Finset.mem_union_right _ (h ▸ P.e₁₂_F3)))
                (fun h => Finset.disjoint_left.mp D.disj_pi hpi (Finset.mem_union_right _ (h ▸ P.e₂₃_F3)))]
              exact g.fe_pi_none e hpi
            fv_palette := g.fv_palette
            fe_F1_pal := fun e h1 => by
              rw [hfe'_out e (fun h => Finset.disjoint_left.mp D.disj13 h1 (h ▸ P.e₁₂_F3))
                (fun h => Finset.disjoint_left.mp D.disj13 h1 (h ▸ P.e₂₃_F3))]
              exact g.fe_F1_pal e h1
            fe_F2_pal := fun e h2 => by
              rw [hfe'_out e (fun h => Finset.disjoint_left.mp D.disj23 h2 (h ▸ P.e₁₂_F3))
                (fun h => Finset.disjoint_left.mp D.disj23 h2 (h ▸ P.e₂₃_F3))]
              exact g.fe_F2_pal e h2
            fe_badPath_e34_pal := fun P' hP' => by
              have hsym : ∀ {l : List (BadPath G V₁ π F₁ F₂ F₃)},
                  l.Pairwise (fun A B => ∀ w, w ∈ [A.v₁, A.v₂, A.v₃, A.v₄] → w ∉ [B.v₁, B.v₂, B.v₃, B.v₄]) →
                  ∀ A ∈ l, ∀ B ∈ l, A ≠ B → ∀ w, w ∈ [A.v₁, A.v₂, A.v₃, A.v₄] → w ∉ [B.v₁, B.v₂, B.v₃, B.v₄] := by
                intro l hpw; induction l with
                | nil => simp
                | cons a t ih =>
                  rw [List.pairwise_cons] at hpw; intro A hA B hB hne w hwA hwB
                  rcases List.mem_cons.mp hA with rfl | hA'
                  · rcases List.mem_cons.mp hB with rfl | hB'
                    · exact hne rfl
                    · exact hpw.1 B hB' w hwA hwB
                  · rcases List.mem_cons.mp hB with rfl | hB'
                    · exact hpw.1 A hA' w hwB hwA
                    · exact ih hpw.2 A hA' B hB' hne w hwA hwB
              have hne1 : P'.e₃₄ ≠ P.e₁₂ := fun h => by
                by_cases hPP : P' = P
                · subst hPP; exact hndE.1.2.1 h.symm
                · have hv1 : P.v₁ ∈ G.ends P'.e₃₄ := h ▸ P.e₁₂_ends ▸ Sym2.mem_mk_left _ _
                  rw [P'.e₃₄_ends, Sym2.mem_iff] at hv1
                  exact hsym D.badPaths_nodup P hP P' hP' (Ne.symm hPP) P.v₁ (by simp)
                    (by rcases hv1 with hm | hm <;> rw [hm] <;> simp)
              have hne2 : P'.e₃₄ ≠ P.e₂₃ := fun h => by
                by_cases hPP : P' = P
                · subst hPP; exact hndE.2.1.1 h.symm
                · have hv2 : P.v₂ ∈ G.ends P'.e₃₄ := h ▸ P.e₂₃_ends ▸ Sym2.mem_mk_left _ _
                  rw [P'.e₃₄_ends, Sym2.mem_iff] at hv2
                  exact hsym D.badPaths_nodup P hP P' hP' (Ne.symm hPP) P.v₂ (by simp)
                    (by rcases hv2 with hm | hm <;> rw [hm] <;> simp)
              rw [hfe'_out P'.e₃₄ hne1 hne2]; exact g.fe_badPath_e34_pal P' hP' },
    rfl, hfe'_out, by simp [hfe'_12], by simp [hfe'_23]⟩
-- Fold Stage 5 over all `D.badPaths`!

private lemma stage6_one {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ : Finset V} {F₁ F₂ F₃ : Finset E}
    (D : Lemma5Decomp G hloop π V₁ F₁ F₂ F₃)
    (g : GlobalColorState D) (Q : SpecialFourCycle G V₁ π F₁ F₂ F₃) (hQ : Q ∈ D.fourCycles)
    (hQ_shrink : ∀ (u w : V), ((u = Q.v₁ ∧ w = Q.v₃) ∨ (u = Q.v₂ ∧ w = Q.v₄)) →
      ∀ eu ew : E, (if Q.side then eu ∈ F₂ else eu ∈ F₁) →
      (if Q.side then ew ∈ F₂ else ew ∈ F₁) →
      u ∈ G.ends eu → w ∈ G.ends ew → g.fe eu ≠ g.fe ew) :
    ∃ g' : GlobalColorState D,
      (∀ v, v ∉ [Q.v₁, Q.v₂, Q.v₃, Q.v₄] → g'.fv v = g.fv v) ∧
      (∀ v ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄], (g'.fv v).isSome) ∧
      (∀ e, e ∉ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁, Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄] → g'.fe e = g.fe e) ∧
      (∀ e ∈ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁], (g'.fe e).isSome) ∧
      (∀ e ∈ [Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄], ∀ w ∈ G.ends e,
        w ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄] ∨ (if Q.side then G.subDegree F₁ w = 2 else G.subDegree F₂ w = 2)) := by
  classical
  have hndV := Q.nodup; have hndE := Q.edges_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndV hndE
  have hdeg_Q := fun v hv => D.fourCycle_deg1 Q hQ v hv
  have hext := Q.ext_in_Fi
  -- `Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄` are distinct, all in `F_same` (not `F₃`, not `π`, not `F_opp`),
  -- and `Q.x, Q.y` are on `!Q.side` with `deg_{F_same}(Q.x) = deg_{F_same}(Q.y) = 2`, `Q.x ≠ Q.y`!
  have hx_opp : (Q.x ∈ V₁) ↔ (!Q.side = true) := by
    have hcr := V3_F12_cross D ((mem_setV3_iff D Q.v₁).mpr (Or.inr (Or.inr ⟨Q, hQ, by simp⟩)))
      (by cases hs : Q.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hext
          · exact Finset.mem_union_right _ hext.1
          · exact Finset.mem_union_left _ hext.1)
      (Q.ex₁_ends ▸ Sym2.mem_mk_right _ _) (Q.ex₁_ends.trans Sym2.eq_swap)
    rw [hcr, Q.v_side Q.v₁ (by simp)]; cases Q.side <;> simp
  have hy_opp : (Q.y ∈ V₁) ↔ (!Q.side = true) := by
    have hcr := V3_F12_cross D ((mem_setV3_iff D Q.v₂).mpr (Or.inr (Or.inr ⟨Q, hQ, by simp⟩)))
      (by cases hs : Q.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hext
          · exact Finset.mem_union_right _ hext.2.2.1
          · exact Finset.mem_union_left _ hext.2.2.1)
      (Q.ey₂_ends ▸ Sym2.mem_mk_right _ _) (Q.ey₂_ends.trans Sym2.eq_swap)
    rw [hcr, Q.v_side Q.v₂ (by simp)]; cases Q.side <;> simp
  have hex13_ne : Q.ex₁ ≠ Q.ex₃ := fun h => by
    rcases Sym2.eq_iff.mp (Q.ex₁_ends.symm.trans (h ▸ Q.ex₃_ends)) with ⟨_, h'⟩ | ⟨h', _⟩
    · exact hndV.1.2.1 h'
    · exact Q.x_not_mem (by rw [h']; simp)
  have hey24_ne : Q.ey₂ ≠ Q.ey₄ := fun h => by
    rcases Sym2.eq_iff.mp (Q.ey₂_ends.symm.trans (h ▸ Q.ey₄_ends)) with ⟨_, h'⟩ | ⟨h', _⟩
    · exact hndV.2.1.2 h'
    · exact Q.y_not_mem (by rw [h']; simp)
  have hex_ne_ey : Q.ex₁ ≠ Q.ey₂ ∧ Q.ex₁ ≠ Q.ey₄ ∧ Q.ex₃ ≠ Q.ey₂ ∧ Q.ex₃ ≠ Q.ey₄ := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rcases Sym2.eq_iff.mp (Q.ex₁_ends.symm.trans (h ▸ Q.ey₂_ends)) with ⟨_, h'⟩ | ⟨h', _⟩
      · exact hndV.1.1 h'
      · exact Q.x_not_mem (by rw [h']; simp)
    · rcases Sym2.eq_iff.mp (Q.ex₁_ends.symm.trans (h ▸ Q.ey₄_ends)) with ⟨_, h'⟩ | ⟨h', _⟩
      · exact hndV.1.2.2 h'
      · exact Q.x_not_mem (by rw [h']; simp)
    · rcases Sym2.eq_iff.mp (Q.ex₃_ends.symm.trans (h ▸ Q.ey₂_ends)) with ⟨_, h'⟩ | ⟨h', _⟩
      · exact hndV.2.1.1 h'.symm
      · exact Q.x_not_mem (by rw [h']; simp)
    · rcases Sym2.eq_iff.mp (Q.ex₃_ends.symm.trans (h ▸ Q.ey₄_ends)) with ⟨_, h'⟩ | ⟨h', _⟩
      · exact hndV.2.2.1 h'
      · exact Q.x_not_mem (by rw [h']; simp)
  have hdeg_same_2 : (if Q.side then G.subDegree F₁ Q.x = 2 ∧ G.subDegree F₁ Q.y = 2
      else G.subDegree F₂ Q.x = 2 ∧ G.subDegree F₂ Q.y = 2) ∧
      (∀ e, (if Q.side then e ∈ F₁ else e ∈ F₂) → Q.x ∈ G.ends e → e = Q.ex₁ ∨ e = Q.ex₃) ∧
      (∀ e, (if Q.side then e ∈ F₁ else e ∈ F₂) → Q.y ∈ G.ends e → e = Q.ey₂ ∨ e = Q.ey₄) := by
    have h2_of : ∀ (F : Finset E) (z : V) (e₁ e₂ : E), G.subDegree F z ≤ 2 → e₁ ≠ e₂ →
        e₁ ∈ F → e₂ ∈ F → z ∈ G.ends e₁ → z ∈ G.ends e₂ →
        G.subDegree F z = 2 ∧ ∀ e ∈ F, z ∈ G.ends e → e = e₁ ∨ e = e₂ := by
      intro F z e₁ e₂ hle hne h1 h2 hz1 hz2
      rw [G.subDegree_eq_card_filter] at hle ⊢
      have hsub : ({e₁, e₂} : Finset E) ⊆ F.filter (fun e => z ∈ G.ends e) := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
      have heq : ({e₁, e₂} : Finset E) = F.filter (fun e => z ∈ G.ends e) :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; exact hle)
      refine ⟨by rw [← heq, Finset.card_pair hne], fun e heF hze => ?_⟩
      have hm : e ∈ ({e₁, e₂} : Finset E) := heq ▸ Finset.mem_filter.mpr ⟨heF, hze⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
    cases hs : Q.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hext ⊢
    · have hx := h2_of F₂ Q.x Q.ex₁ Q.ex₃ (D.deg_le2 Q.x).2.1 hex13_ne hext.1 hext.2.1 (Q.ex₁_ends ▸ Sym2.mem_mk_left _ _) (Q.ex₃_ends ▸ Sym2.mem_mk_left _ _)
      have hy := h2_of F₂ Q.y Q.ey₂ Q.ey₄ (D.deg_le2 Q.y).2.1 hey24_ne hext.2.2.1 hext.2.2.2 (Q.ey₂_ends ▸ Sym2.mem_mk_left _ _) (Q.ey₄_ends ▸ Sym2.mem_mk_left _ _)
      exact ⟨⟨hx.1, hy.1⟩, hx.2, hy.2⟩
    · have hx := h2_of F₁ Q.x Q.ex₁ Q.ex₃ (D.deg_le2 Q.x).1 hex13_ne hext.1 hext.2.1 (Q.ex₁_ends ▸ Sym2.mem_mk_left _ _) (Q.ex₃_ends ▸ Sym2.mem_mk_left _ _)
      have hy := h2_of F₁ Q.y Q.ey₂ Q.ey₄ (D.deg_le2 Q.y).1 hey24_ne hext.2.2.1 hext.2.2.2 (Q.ey₂_ends ▸ Sym2.mem_mk_left _ _) (Q.ey₄_ends ▸ Sym2.mem_mk_left _ _)
      exact ⟨⟨hx.1, hy.1⟩, hx.2, hy.2⟩
  have hxy_ne : Q.x ≠ Q.y := fun h => by
    have hm := hdeg_same_2.2.2 Q.ex₁ (by cases hs : Q.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hext ⊢ <;> exact hext.1)
      (h ▸ Q.ex₁_ends ▸ Sym2.mem_mk_left _ _)
    rcases hm with h' | h'
    · exact hex_ne_ey.1 h'
    · exact hex_ne_ey.2.1 h'
  -- CRITICAL STAGE-6 FACT: at `z ∈ {Q.x, Q.y}`, NO edge `e` outside `{Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄}`
  -- has color in `colSide Q.side`!
  have hxy_no_same_pal : ∀ (z : V), (z = Q.x ∨ z = Q.y) →
      ∀ (e : E) (c : Fin 3), e ∉ [Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄] → z ∈ G.ends e →
        g.fe e = some (colSide Q.side c) → False := by
    intro z hz e c he_not hze hcol
    have hz_opp : (z ∈ V₁) ↔ (!Q.side = true) := by rcases hz with rfl | rfl; exact hx_opp; exact hy_opp
    have hz_deg2 : if Q.side then G.subDegree F₁ z = 2 else G.subDegree F₂ z = 2 := by
      cases hs : Q.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hdeg_same_2 ⊢ <;>
        rcases hz with rfl | rfl <;> [exact hdeg_same_2.1.1; exact hdeg_same_2.1.2; exact hdeg_same_2.1.1; exact hdeg_same_2.1.2]
    rcases edge_part_decomp D e with hpi | hF1 | hF2 | hF3
    · rw [g.fe_pi_none e hpi] at hcol; cases hcol
    · cases hs : Q.side
      · obtain ⟨c', hc'⟩ := g.fe_F1_pal e hF1; rw [hc'] at hcol
        exact colSide_ne_opp true c' c (by simpa [hs, colSide] using Option.some.inj hcol)
      · rcases hz with rfl | rfl
        · rcases hdeg_same_2.2.1 e (by simp [hs, hF1]) hze with rfl | rfl <;> exact he_not (by simp)
        · rcases hdeg_same_2.2.2 e (by simp [hs, hF1]) hze with rfl | rfl <;> exact he_not (by simp)
    · cases hs : Q.side
      · rcases hz with rfl | rfl
        · rcases hdeg_same_2.2.1 e (by simp [hs, hF2]) hze with rfl | rfl <;> exact he_not (by simp)
        · rcases hdeg_same_2.2.2 e (by simp [hs, hF2]) hze with rfl | rfl <;> exact he_not (by simp)
      · obtain ⟨c', hc'⟩ := g.fe_F2_pal e hF2; rw [hc'] at hcol
        exact colSide_ne_opp false c' c (by simpa [hs, colSide] using Option.some.inj hcol)
    · -- `e ∈ F₃`, so `z ∈ setV3 F₃` with `deg_{F_same}(z) = 2` on side `!Q.side` → `z` MUST be `P.v₄` of a `BadPath P` with `P.side = !Q.side`!
      have hz3 : z ∈ setV3 (G := G) F₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, hF3, hze⟩
      rcases (mem_setV3_iff D z).mp hz3 with ⟨C, hC, hzC⟩ | ⟨P, hP, hzP⟩ | ⟨Q', hQ', hzQ'⟩
      · have hd := D.oddCycle_deg1 C hC z hzC
        cases hs : Q.side <;> simp [hs, hd.1, hd.2] at hz_deg2
      · have hPs : P.side = !Q.side := by
          have h1 := P.v_side z hzP
          rw [hz_opp] at h1
          cases hsP : P.side <;> cases hsQ : Q.side <;> simp [hsP, hsQ] at h1 ⊢
        -- Since `deg_{F_same}(z) = 2` while `P.v₁, P.v₂, P.v₃` have `deg_{F_same} = 1`, we MUST have `z = P.v₄`!
        have hz_v4 : z = P.v₄ := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hzP
          rcases hzP with rfl | rfl | rfl | rfl
          · have hd := P.deg_v1; rw [hPs] at hd
            cases hs : Q.side <;> simp [hs] at hd hz_deg2 <;> omega
          · have hd := P.deg_v2
            cases hs : Q.side <;> simp [hs] at hz_deg2 <;> omega
          · have hd := P.deg_v3
            cases hs : Q.side <;> simp [hs] at hz_deg2 <;> omega
          · rfl
        -- Therefore the ONLY `F₃`-edge incident to `z = P.v₄` is `P.e₃₄`!
        have he_P := F3_only_bp D P hP z hzP e hF3 hze
        have hndP := P.nodup
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndP
        have he_e34 : e = P.e₃₄ := by
          subst hz_v4; simp only [List.mem_cons, List.not_mem_nil, or_false] at he_P
          rcases he_P with rfl | rfl | rfl
          · rw [P.e₁₂_ends, Sym2.mem_iff] at hze; rcases hze with h | h <;> [exact absurd h.symm hndP.1.2.2; exact absurd h.symm hndP.2.1.2]
          · rw [P.e₂₃_ends, Sym2.mem_iff] at hze; rcases hze with h | h <;> [exact absurd h.symm hndP.2.1.2; exact absurd h.symm hndP.2.2.1]
          · rfl
        subst he_e34
        obtain ⟨c', hc'⟩ := g.fe_badPath_e34_pal P hP
        rw [hc', hPs] at hcol
        exact colSide_ne_opp Q.side c c' (Option.some.inj hcol).symm
      · have hd := D.fourCycle_deg1 Q' hQ' z hzQ'
        cases hs : Q.side <;> simp [hs, hd.1, hd.2] at hz_deg2
  -- Extract the 4 unique `F_opp`-edges and colors `(a₁, a₂, a₃, a₄)` at `Q.v₁..Q.v₄`!
  have ha_ex : ∀ v ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄], ∃ (e : E) (c : Fin 3),
      (if Q.side then e ∈ F₂ else e ∈ F₁) ∧ v ∈ G.ends e ∧
      g.fe e = some (colSide (!Q.side) c) ∧
      (∀ e' : E, (if Q.side then e' ∈ F₂ else e' ∈ F₁) → v ∈ G.ends e' → e' = e) := fun v hv => by
    have hdeg := hdeg_Q v hv
    exact g.uniq_opp Q.side v (by cases Q.side <;> simp [hdeg.1, hdeg.2])
  obtain ⟨eo1, a1, ho1_F, ho1_v, ho1_col, ho1_u⟩ := ha_ex Q.v₁ (by simp)
  obtain ⟨eo2, a2, ho2_F, ho2_v, ho2_col, ho2_u⟩ := ha_ex Q.v₂ (by simp)
  obtain ⟨eo3, a3, ho3_F, ho3_v, ho3_col, ho3_u⟩ := ha_ex Q.v₃ (by simp)
  obtain ⟨eo4, a4, ho4_F, ho4_v, ho4_col, ho4_u⟩ := ha_ex Q.v₄ (by simp)
  -- Shrinking inequalities: `a1 ≠ a3` and `a2 ≠ a4`!
  have ha13 : a1 ≠ a3 := fun heq => hQ_shrink Q.v₁ Q.v₃ (Or.inl ⟨rfl, rfl⟩) eo1 eo3 ho1_F ho3_F ho1_v ho3_v
    (ho1_col.trans (by rw [heq]; exact ho3_col.symm))
  have ha24 : a2 ≠ a4 := fun heq => hQ_shrink Q.v₂ Q.v₄ (Or.inr ⟨rfl, rfl⟩) eo2 eo4 ho2_F ho4_F ho2_v ho4_v
    (ho2_col.trans (by rw [heq]; exact ho4_col.symm))
  -- Apply our 81-case `decide` lemma `fourCycle_stage6_exists`!
  obtain ⟨cv1, cv2, cv3, cv4, cx1, cx3, cy2, cy4, ce12, ce23, ce34, ce41,
    hv12, hv23, hv34, hv41, hx13, hy24, hxv1, hxv3, hyv2, hyv4,
    h12_v1, h12_v2, h12_x1, h12_y2, h12_a1, h12_a2,
    h23_v2, h23_v3, h23_y2, h23_x3, h23_a2, h23_a3,
    h34_v3, h34_v4, h34_x3, h34_y4, h34_a3, h34_a4,
    h41_v4, h41_v1, h41_y4, h41_x1, h41_a4, h41_a1,
    he12_23, he23_34, he34_41, he41_12⟩ := fourCycle_stage6_exists a1 a2 a3 a4 ha13 ha24
  -- Note `colSide Q.side c = flip6 Q.side (col1_6 c)` and `colSide (!Q.side) c = flip6 Q.side (col2_6 c)`!
  have hflip_col1 : ∀ c : Fin 3, flip6 Q.side (col1_6 c) = colSide Q.side c := fun c => by
    cases Q.side
    · apply Fin.ext; simp [flip6, col1_6, col2_6, colSide]; omega
    · rfl
  have hflip_col2 : ∀ c : Fin 3, flip6 Q.side (col2_6 c) = colSide (!Q.side) c := fun c => by
    cases Q.side
    · apply Fin.ext; simp [flip6, col1_6, col2_6, colSide]; omega
    · rfl
  -- Also note `Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄` are distinct from `Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁` (since `F_same ∩ F₃ = ∅`)!
  have hext_nF3 : ∀ e ∈ [Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄], e ∉ F₃ := fun e he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    cases hs : Q.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hext
    · rcases he with rfl | rfl | rfl | rfl <;> exact fun h3 => Finset.disjoint_left.mp D.disj23 (by first | exact hext.1 | exact hext.2.1 | exact hext.2.2.1 | exact hext.2.2.2) h3
    · rcases he with rfl | rfl | rfl | rfl <;> exact fun h3 => Finset.disjoint_left.mp D.disj13 (by first | exact hext.1 | exact hext.2.1 | exact hext.2.2.1 | exact hext.2.2.2) h3
  have h8_nodup : [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁, Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄].Nodup := by
    have hdisj_44 : ∀ a ∈ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁], ∀ b ∈ [Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄], a ≠ b := fun a ha b hb h => by
      subst h; apply hext_nF3 a hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl; exact Q.es_F3.1; exact Q.es_F3.2.1; exact Q.es_F3.2.2.1; exact Q.es_F3.2.2.2
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨⟨hndE.1.1, hndE.1.2.1, hndE.1.2.2, hdisj_44 _ (by simp) _ (by simp), hdisj_44 _ (by simp) _ (by simp),
            hdisj_44 _ (by simp) _ (by simp), hdisj_44 _ (by simp) _ (by simp)⟩,
      ⟨hndE.2.1.1, hndE.2.1.2, hdisj_44 _ (by simp) _ (by simp), hdisj_44 _ (by simp) _ (by simp),
       hdisj_44 _ (by simp) _ (by simp), hdisj_44 _ (by simp) _ (by simp)⟩,
      ⟨hndE.2.2.1, hdisj_44 _ (by simp) _ (by simp), hdisj_44 _ (by simp) _ (by simp),
       hdisj_44 _ (by simp) _ (by simp), hdisj_44 _ (by simp) _ (by simp)⟩,
      ⟨hdisj_44 _ (by simp) _ (by simp), hdisj_44 _ (by simp) _ (by simp),
       hdisj_44 _ (by simp) _ (by simp), hdisj_44 _ (by simp) _ (by simp)⟩,
      ⟨hex13_ne, hex_ne_ey.1, hex_ne_ey.2.1⟩, ⟨hex_ne_ey.2.2.1, hex_ne_ey.2.2.2⟩, hey24_ne, not_false, List.nodup_nil⟩
  -- Build updated `fv'` and `fe'`!
  let fv' := Function.update (Function.update (Function.update (Function.update g.fv
    Q.v₁ (some (colSide Q.side cv1))) Q.v₂ (some (colSide Q.side cv2))) Q.v₃ (some (colSide Q.side cv3))) Q.v₄ (some (colSide Q.side cv4))
  let fe' := Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update g.fe
      Q.e₁₂ (some (flip6 Q.side ce12))) Q.e₂₃ (some (flip6 Q.side ce23)))
      Q.e₃₄ (some (flip6 Q.side ce34))) Q.e₄₁ (some (flip6 Q.side ce41)))
      Q.ex₁ (some (colSide Q.side cx1))) Q.ex₃ (some (colSide Q.side cx3)))
      Q.ey₂ (some (colSide Q.side cy2))) Q.ey₄ (some (colSide Q.side cy4))
  have hfv'_vals : fv' Q.v₁ = some (colSide Q.side cv1) ∧ fv' Q.v₂ = some (colSide Q.side cv2) ∧
      fv' Q.v₃ = some (colSide Q.side cv3) ∧ fv' Q.v₄ = some (colSide Q.side cv4) :=
    ⟨by dsimp only [fv']; rw [Function.update_of_ne hndV.1.2.2, Function.update_of_ne hndV.1.2.1, Function.update_of_ne hndV.1.1, Function.update_self],
     by dsimp only [fv']; rw [Function.update_of_ne hndV.2.1.2, Function.update_of_ne hndV.2.1.1, Function.update_self],
     by dsimp only [fv']; rw [Function.update_of_ne hndV.2.2.1, Function.update_self],
     by dsimp only [fv']; rw [Function.update_self]⟩
  have hfv'_out : ∀ v, v ∉ [Q.v₁, Q.v₂, Q.v₃, Q.v₄] → fv' v = g.fv v := fun v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
    dsimp only [fv']
    rw [Function.update_of_ne hv.2.2.2, Function.update_of_ne hv.2.2.1, Function.update_of_ne hv.2.1, Function.update_of_ne hv.1]
  have hnd8 := h8_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd8
  have hfe'_vals : fe' Q.e₁₂ = some (flip6 Q.side ce12) ∧ fe' Q.e₂₃ = some (flip6 Q.side ce23) ∧
      fe' Q.e₃₄ = some (flip6 Q.side ce34) ∧ fe' Q.e₄₁ = some (flip6 Q.side ce41) ∧
      fe' Q.ex₁ = some (colSide Q.side cx1) ∧ fe' Q.ex₃ = some (colSide Q.side cx3) ∧
      fe' Q.ey₂ = some (colSide Q.side cy2) ∧ fe' Q.ey₄ = some (colSide Q.side cy4) :=
    ⟨by dsimp only [fe']; rw [Function.update_of_ne hnd8.1.2.2.2.2.2.2, Function.update_of_ne hnd8.1.2.2.2.2.2.1, Function.update_of_ne hnd8.1.2.2.2.2.1, Function.update_of_ne hnd8.1.2.2.2.1, Function.update_of_ne hnd8.1.2.2.1, Function.update_of_ne hnd8.1.2.1, Function.update_of_ne hnd8.1.1, Function.update_self],
     by dsimp only [fe']; rw [Function.update_of_ne hnd8.2.1.2.2.2.2.2, Function.update_of_ne hnd8.2.1.2.2.2.2.1, Function.update_of_ne hnd8.2.1.2.2.2.1, Function.update_of_ne hnd8.2.1.2.2.1, Function.update_of_ne hnd8.2.1.2.1, Function.update_of_ne hnd8.2.1.1, Function.update_self],
     by dsimp only [fe']; rw [Function.update_of_ne hnd8.2.2.1.2.2.2.2, Function.update_of_ne hnd8.2.2.1.2.2.2.1, Function.update_of_ne hnd8.2.2.1.2.2.1, Function.update_of_ne hnd8.2.2.1.2.1, Function.update_of_ne hnd8.2.2.1.1, Function.update_self],
     by dsimp only [fe']; rw [Function.update_of_ne hnd8.2.2.2.1.2.2.2, Function.update_of_ne hnd8.2.2.2.1.2.2.1, Function.update_of_ne hnd8.2.2.2.1.2.1, Function.update_of_ne hnd8.2.2.2.1.1, Function.update_self],
     by dsimp only [fe']; rw [Function.update_of_ne hnd8.2.2.2.2.1.2.2, Function.update_of_ne hnd8.2.2.2.2.1.2.1, Function.update_of_ne hnd8.2.2.2.2.1.1, Function.update_self],
     by dsimp only [fe']; rw [Function.update_of_ne hnd8.2.2.2.2.2.1.2, Function.update_of_ne hnd8.2.2.2.2.2.1.1, Function.update_self],
     by dsimp only [fe']; rw [Function.update_of_ne hnd8.2.2.2.2.2.2.1, Function.update_self],
     by dsimp only [fe']; rw [Function.update_self]⟩
  have hfe'_out : ∀ e, e ∉ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁, Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄] → fe' e = g.fe e := fun e he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at he
    dsimp only [fe']
    rw [Function.update_of_ne he.2.2.2.2.2.2.2, Function.update_of_ne he.2.2.2.2.2.2.1, Function.update_of_ne he.2.2.2.2.2.1, Function.update_of_ne he.2.2.2.2.1, Function.update_of_ne he.2.2.2.1, Function.update_of_ne he.2.2.1, Function.update_of_ne he.2.1, Function.update_of_ne he.1]
  -- Unique `F_same` edge at each `Q.v_j` is `Q.ex₁, Q.ey₂, Q.ex₃, Q.ey₄`!
  have hF_same_uniq : ∀ (v : V) (ev : E),
      ((v = Q.v₁ ∧ ev = Q.ex₁) ∨ (v = Q.v₂ ∧ ev = Q.ey₂) ∨ (v = Q.v₃ ∧ ev = Q.ex₃) ∨ (v = Q.v₄ ∧ ev = Q.ey₄)) →
      ∀ e, (if Q.side then e ∈ F₁ else e ∈ F₂) → v ∈ G.ends e → e = ev := by
    intro v ev hpair e heF hve
    have hvQ : v ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄] := by rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    have hdeg := hdeg_Q v hvQ
    have hev_F : if Q.side then ev ∈ F₁ else ev ∈ F₂ := by
      cases hs : Q.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hext ⊢ <;>
        rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        first | exact hext.1 | exact hext.2.1 | exact hext.2.2.1 | exact hext.2.2.2
    have hvev : v ∈ G.ends ev := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Q.ex₁_ends ▸ Sym2.mem_mk_right _ _
      · exact Q.ey₂_ends ▸ Sym2.mem_mk_right _ _
      · exact Q.ex₃_ends ▸ Sym2.mem_mk_right _ _
      · exact Q.ey₄_ends ▸ Sym2.mem_mk_right _ _
    cases hs : Q.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at heF hev_F
    · have h1 := hdeg.2; rw [G.subDegree_eq_card_filter] at h1
      exact Finset.card_le_one.mp h1.le e (Finset.mem_filter.mpr ⟨heF, hve⟩) ev (Finset.mem_filter.mpr ⟨hev_F, hvev⟩)
    · have h1 := hdeg.1; rw [G.subDegree_eq_card_filter] at h1
      exact Finset.card_le_one.mp h1.le e (Finset.mem_filter.mpr ⟨heF, hve⟩) ev (Finset.mem_filter.mpr ⟨hev_F, hvev⟩)
  -- At each `Q.v_j`, classify EVERY edge `e` incident to `Q.v_j` with `fe' e = some c`!
  have hQv_edges : ∀ (v : V) (e : E) (c : Fin 6), v ∈ G.ends e → fe' e = some c →
      (v = Q.v₁ → e = Q.e₁₂ ∨ e = Q.e₄₁ ∨ e = Q.ex₁ ∨ e = eo1) ∧
      (v = Q.v₂ → e = Q.e₁₂ ∨ e = Q.e₂₃ ∨ e = Q.ey₂ ∨ e = eo2) ∧
      (v = Q.v₃ → e = Q.e₂₃ ∨ e = Q.e₃₄ ∨ e = Q.ex₃ ∨ e = eo3) ∧
      (v = Q.v₄ → e = Q.e₃₄ ∨ e = Q.e₄₁ ∨ e = Q.ey₄ ∨ e = eo4) := by
    intro v e c hve hcol
    have hclass : ∀ (v0 : V) (ea eb es eo : E),
        v0 ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄] →
        ((v0 = Q.v₁ ∧ es = Q.ex₁ ∧ eo = eo1 ∧ ea = Q.e₁₂ ∧ eb = Q.e₄₁) ∨
         (v0 = Q.v₂ ∧ es = Q.ey₂ ∧ eo = eo2 ∧ ea = Q.e₁₂ ∧ eb = Q.e₂₃) ∨
         (v0 = Q.v₃ ∧ es = Q.ex₃ ∧ eo = eo3 ∧ ea = Q.e₂₃ ∧ eb = Q.e₃₄) ∨
         (v0 = Q.v₄ ∧ es = Q.ey₄ ∧ eo = eo4 ∧ ea = Q.e₃₄ ∧ eb = Q.e₄₁)) →
        v = v0 → e = ea ∨ e = eb ∨ e = es ∨ e = eo := by
      intro v0 ea eb es eo hv0 hspec rfl
      rcases edge_part_decomp D e with hpi | hF1 | hF2 | hF3
      · have hn8 : e ∉ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁, Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          have hnex : ∀ x ∈ [Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄], x ∉ π := fun x hx hpx => by
            cases hs : Q.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hext <;>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
              rcases hx with rfl | rfl | rfl | rfl <;>
              exact Finset.disjoint_left.mp D.disj_pi hpx (by first
                | exact Finset.mem_union_left _ (Finset.mem_union_right _ hext.1)
                | exact Finset.mem_union_left _ (Finset.mem_union_right _ hext.2.1)
                | exact Finset.mem_union_left _ (Finset.mem_union_right _ hext.2.2.1)
                | exact Finset.mem_union_left _ (Finset.mem_union_right _ hext.2.2.2)
                | exact Finset.mem_union_left _ (Finset.mem_union_left _ hext.1)
                | exact Finset.mem_union_left _ (Finset.mem_union_left _ hext.2.1)
                | exact Finset.mem_union_left _ (Finset.mem_union_left _ hext.2.2.1)
                | exact Finset.mem_union_left _ (Finset.mem_union_left _ hext.2.2.2))
          exact ⟨fun h => Q.es_not_pi.1 (h ▸ hpi), fun h => Q.es_not_pi.2.1 (h ▸ hpi),
            fun h => Q.es_not_pi.2.2.1 (h ▸ hpi), fun h => Q.es_not_pi.2.2.2 (h ▸ hpi),
            fun h => hnex _ (by simp) (h ▸ hpi), fun h => hnex _ (by simp) (h ▸ hpi),
            fun h => hnex _ (by simp) (h ▸ hpi), fun h => hnex _ (by simp) (h ▸ hpi)⟩
        rw [hfe'_out e hn8, g.fe_pi_none e hpi] at hcol; cases hcol
      · cases hs : Q.side
        · right; right; right
          rcases hspec with ⟨rfl, _, rfl, _, _⟩ | ⟨rfl, _, rfl, _, _⟩ | ⟨rfl, _, rfl, _, _⟩ | ⟨rfl, _, rfl, _, _⟩
          · exact ho1_u e (by simp [hs, hF1]) hve
          · exact ho2_u e (by simp [hs, hF1]) hve
          · exact ho3_u e (by simp [hs, hF1]) hve
          · exact ho4_u e (by simp [hs, hF1]) hve
        · right; right; left
          rcases hspec with ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _, _⟩
          · exact hF_same_uniq Q.v₁ Q.ex₁ (Or.inl ⟨rfl, rfl⟩) e (by simp [hs, hF1]) hve
          · exact hF_same_uniq Q.v₂ Q.ey₂ (Or.inr (Or.inl ⟨rfl, rfl⟩)) e (by simp [hs, hF1]) hve
          · exact hF_same_uniq Q.v₃ Q.ex₃ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) e (by simp [hs, hF1]) hve
          · exact hF_same_uniq Q.v₄ Q.ey₄ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) e (by simp [hs, hF1]) hve
      · cases hs : Q.side
        · right; right; left
          rcases hspec with ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _, _⟩
          · exact hF_same_uniq Q.v₁ Q.ex₁ (Or.inl ⟨rfl, rfl⟩) e (by simp [hs, hF2]) hve
          · exact hF_same_uniq Q.v₂ Q.ey₂ (Or.inr (Or.inl ⟨rfl, rfl⟩)) e (by simp [hs, hF2]) hve
          · exact hF_same_uniq Q.v₃ Q.ex₃ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) e (by simp [hs, hF2]) hve
          · exact hF_same_uniq Q.v₄ Q.ey₄ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) e (by simp [hs, hF2]) hve
        · right; right; right
          rcases hspec with ⟨rfl, _, rfl, _, _⟩ | ⟨rfl, _, rfl, _, _⟩ | ⟨rfl, _, rfl, _, _⟩ | ⟨rfl, _, rfl, _, _⟩
          · exact ho1_u e (by simp [hs, hF2]) hve
          · exact ho2_u e (by simp [hs, hF2]) hve
          · exact ho3_u e (by simp [hs, hF2]) hve
          · exact ho4_u e (by simp [hs, hF2]) hve
      · have heQ := F3_only_fc D Q hQ v hv0 e hF3 hve
        simp only [List.mem_cons, List.not_mem_nil, or_false] at heQ
        rcases hspec with ⟨rfl, _, _, rfl, rfl⟩ | ⟨rfl, _, _, rfl, rfl⟩ | ⟨rfl, _, _, rfl, rfl⟩ | ⟨rfl, _, _, rfl, rfl⟩
        · rcases heQ with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · rw [Q.e₂₃_ends, Sym2.mem_iff] at hve; rcases hve with h | h <;> [exact absurd h hndV.1.1; exact absurd h hndV.1.2.1]
          · rw [Q.e₃₄_ends, Sym2.mem_iff] at hve; rcases hve with h | h <;> [exact absurd h hndV.1.2.1; exact absurd h hndV.1.2.2]
          · exact Or.inr (Or.inl rfl)
        · rcases heQ with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · rw [Q.e₃₄_ends, Sym2.mem_iff] at hve; rcases hve with h | h <;> [exact absurd h hndV.2.1.1; exact absurd h hndV.2.1.2]
          · rw [Q.e₄₁_ends, Sym2.mem_iff] at hve; rcases hve with h | h <;> [exact absurd h hndV.2.1.2; exact absurd h (Ne.symm hndV.1.1)]
        · rcases heQ with rfl | rfl | rfl | rfl
          · rw [Q.e₁₂_ends, Sym2.mem_iff] at hve; rcases hve with h | h <;> [exact absurd h (Ne.symm hndV.1.2.1); exact absurd h (Ne.symm hndV.2.1.1)]
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · rw [Q.e₄₁_ends, Sym2.mem_iff] at hve; rcases hve with h | h <;> [exact absurd h hndV.2.2.1; exact absurd h (Ne.symm hndV.1.2.1)]
        · rcases heQ with rfl | rfl | rfl | rfl
          · rw [Q.e₁₂_ends, Sym2.mem_iff] at hve; rcases hve with h | h <;> [exact absurd h (Ne.symm hndV.1.2.2); exact absurd h (Ne.symm hndV.2.1.2)]
          · rw [Q.e₂₃_ends, Sym2.mem_iff] at hve; rcases hve with h | h <;> [exact absurd h (Ne.symm hndV.2.1.2); exact absurd h (Ne.symm hndV.2.2.1)]
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
    exact ⟨hclass Q.v₁ Q.e₁₂ Q.e₄₁ Q.ex₁ eo1 (by simp) (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩),
      hclass Q.v₂ Q.e₁₂ Q.e₂₃ Q.ey₂ eo2 (by simp) (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)),
      hclass Q.v₃ Q.e₂₃ Q.e₃₄ Q.ex₃ eo3 (by simp) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))),
      hclass Q.v₄ Q.e₃₄ Q.e₄₁ Q.ey₄ eo4 (by simp) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)))⟩
  -- Notice `eo1..eo4` are NOT in the 8 updated edges (`F_opp` is disjoint from `F₃` and `F_same`)!
  have heo_not8 : ∀ e, (if Q.side then e ∈ F₂ else e ∈ F₁) →
      e ∉ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁, Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄] := by
    intro e he hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    cases hs : Q.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at he hext
    · rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.disjoint_left.mp D.disj13 he Q.es_F3.1
      · exact Finset.disjoint_left.mp D.disj13 he Q.es_F3.2.1
      · exact Finset.disjoint_left.mp D.disj13 he Q.es_F3.2.2.1
      · exact Finset.disjoint_left.mp D.disj13 he Q.es_F3.2.2.2
      · exact Finset.disjoint_left.mp D.disj12 he hext.1
      · exact Finset.disjoint_left.mp D.disj12 he hext.2.1
      · exact Finset.disjoint_left.mp D.disj12 he hext.2.2.1
      · exact Finset.disjoint_left.mp D.disj12 he hext.2.2.2
    · rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.disjoint_left.mp D.disj23 he Q.es_F3.1
      · exact Finset.disjoint_left.mp D.disj23 he Q.es_F3.2.1
      · exact Finset.disjoint_left.mp D.disj23 he Q.es_F3.2.2.1
      · exact Finset.disjoint_left.mp D.disj23 he Q.es_F3.2.2.2
      · exact Finset.disjoint_left.mp D.disj12 hext.1 he
      · exact Finset.disjoint_left.mp D.disj12 hext.2.1 he
      · exact Finset.disjoint_left.mp D.disj12 hext.2.2.1 he
      · exact Finset.disjoint_left.mp D.disj12 hext.2.2.2 he
  have hfe'_eo1 : fe' eo1 = some (colSide (!Q.side) a1) := (hfe'_out eo1 (heo_not8 eo1 ho1_F)).trans ho1_col
  have hfe'_eo2 : fe' eo2 = some (colSide (!Q.side) a2) := (hfe'_out eo2 (heo_not8 eo2 ho2_F)).trans ho2_col
  have hfe'_eo3 : fe' eo3 = some (colSide (!Q.side) a3) := (hfe'_out eo3 (heo_not8 eo3 ho3_F)).trans ho3_col
  have hfe'_eo4 : fe' eo4 = some (colSide (!Q.side) a4) := (hfe'_out eo4 (heo_not8 eo4 ho4_F)).trans ho4_col
  -- Check pairwise edge-properness at each of `Q.v₁..Q.v₄`, `Q.x`, `Q.y`, and every other vertex!
  have hfe'_proper : ∀ e₁ e₂, e₁ ≠ e₂ → (∃ v, v ∈ G.ends e₁ ∧ v ∈ G.ends e₂) →
      ∀ c₁ c₂, fe' e₁ = some c₁ → fe' e₂ = some c₂ → c₁ ≠ c₂ := by
    intro e₁ e₂ hne ⟨v, hv1, hv2⟩ c₁ c₂ h1 h2
    by_cases hvQ : v ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄]
    · have hcl1 := hQv_edges v e₁ c₁ hv1 h1
      have hcl2 := hQv_edges v e₂ c₂ hv2 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvQ
      rcases hvQ with rfl | rfl | rfl | rfl
      · rcases hcl1.1 rfl with rfl | rfl | rfl | rfl <;> rcases hcl2.1 rfl with rfl | rfl | rfl | rfl <;>
          try exact absurd rfl hne
        · rw [hfe'_vals.1] at h1; rw [hfe'_vals.2.2.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2]; exact fun h => he41_12.symm (flip6_inj Q.side h)
        · rw [hfe'_vals.1] at h1; rw [hfe'_vals.2.2.2.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col1]; exact flip6_val_ne_of_ne h12_x1
        · rw [hfe'_vals.1] at h1; rw [hfe'_eo1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col2]; exact flip6_val_ne_of_ne h12_a1
        · rw [hfe'_vals.2.2.2.1] at h1; rw [hfe'_vals.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2]; exact fun h => he41_12 (flip6_inj Q.side h)
        · rw [hfe'_vals.2.2.2.1] at h1; rw [hfe'_vals.2.2.2.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col1]; exact flip6_val_ne_of_ne h41_x1
        · rw [hfe'_vals.2.2.2.1] at h1; rw [hfe'_eo1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col2]; exact flip6_val_ne_of_ne h41_a1
        · rw [hfe'_vals.2.2.2.2.1] at h1; rw [hfe'_vals.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col1]; exact (flip6_val_ne_of_ne h12_x1).symm
        · rw [hfe'_vals.2.2.2.2.1] at h1; rw [hfe'_vals.2.2.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col1]; exact (flip6_val_ne_of_ne h41_x1).symm
        · rw [hfe'_vals.2.2.2.2.1] at h1; rw [hfe'_eo1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2]; exact colSide_ne_opp Q.side cx1 a1
        · rw [hfe'_eo1] at h1; rw [hfe'_vals.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col2]; exact (flip6_val_ne_of_ne h12_a1).symm
        · rw [hfe'_eo1] at h1; rw [hfe'_vals.2.2.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col2]; exact (flip6_val_ne_of_ne h41_a1).symm
        · rw [hfe'_eo1] at h1; rw [hfe'_vals.2.2.2.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2]; exact (colSide_ne_opp Q.side cx1 a1).symm
      · rcases hcl1.2.1 rfl with rfl | rfl | rfl | rfl <;> rcases hcl2.2.1 rfl with rfl | rfl | rfl | rfl <;>
          try exact absurd rfl hne
        · rw [hfe'_vals.1] at h1; rw [hfe'_vals.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2]; exact fun h => he12_23 (flip6_inj Q.side h)
        · rw [hfe'_vals.1] at h1; rw [hfe'_vals.2.2.2.2.2.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col1]; exact flip6_val_ne_of_ne h12_y2
        · rw [hfe'_vals.1] at h1; rw [hfe'_eo2] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col2]; exact flip6_val_ne_of_ne h12_a2
        · rw [hfe'_vals.2.1] at h1; rw [hfe'_vals.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2]; exact fun h => he12_23.symm (flip6_inj Q.side h)
        · rw [hfe'_vals.2.1] at h1; rw [hfe'_vals.2.2.2.2.2.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col1]; exact flip6_val_ne_of_ne h23_y2
        · rw [hfe'_vals.2.1] at h1; rw [hfe'_eo2] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col2]; exact flip6_val_ne_of_ne h23_a2
        · rw [hfe'_vals.2.2.2.2.2.2.1] at h1; rw [hfe'_vals.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col1]; exact (flip6_val_ne_of_ne h12_y2).symm
        · rw [hfe'_vals.2.2.2.2.2.2.1] at h1; rw [hfe'_vals.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col1]; exact (flip6_val_ne_of_ne h23_y2).symm
        · rw [hfe'_vals.2.2.2.2.2.2.1] at h1; rw [hfe'_eo2] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2]; exact colSide_ne_opp Q.side cy2 a2
        · rw [hfe'_eo2] at h1; rw [hfe'_vals.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col2]; exact (flip6_val_ne_of_ne h12_a2).symm
        · rw [hfe'_eo2] at h1; rw [hfe'_vals.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col2]; exact (flip6_val_ne_of_ne h23_a2).symm
        · rw [hfe'_eo2] at h1; rw [hfe'_vals.2.2.2.2.2.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2]; exact (colSide_ne_opp Q.side cy2 a2).symm
      · rcases hcl1.2.2.1 rfl with rfl | rfl | rfl | rfl <;> rcases hcl2.2.2.1 rfl with rfl | rfl | rfl | rfl <;>
          try exact absurd rfl hne
        · rw [hfe'_vals.2.1] at h1; rw [hfe'_vals.2.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2]; exact fun h => he23_34 (flip6_inj Q.side h)
        · rw [hfe'_vals.2.1] at h1; rw [hfe'_vals.2.2.2.2.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col1]; exact flip6_val_ne_of_ne h23_x3
        · rw [hfe'_vals.2.1] at h1; rw [hfe'_eo3] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col2]; exact flip6_val_ne_of_ne h23_a3
        · rw [hfe'_vals.2.2.1] at h1; rw [hfe'_vals.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2]; exact fun h => he23_34.symm (flip6_inj Q.side h)
        · rw [hfe'_vals.2.2.1] at h1; rw [hfe'_vals.2.2.2.2.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col1]; exact flip6_val_ne_of_ne h34_x3
        · rw [hfe'_vals.2.2.1] at h1; rw [hfe'_eo3] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col2]; exact flip6_val_ne_of_ne h34_a3
        · rw [hfe'_vals.2.2.2.2.2.1] at h1; rw [hfe'_vals.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col1]; exact (flip6_val_ne_of_ne h23_x3).symm
        · rw [hfe'_vals.2.2.2.2.2.1] at h1; rw [hfe'_vals.2.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col1]; exact (flip6_val_ne_of_ne h34_x3).symm
        · rw [hfe'_vals.2.2.2.2.2.1] at h1; rw [hfe'_eo3] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2]; exact colSide_ne_opp Q.side cx3 a3
        · rw [hfe'_eo3] at h1; rw [hfe'_vals.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col2]; exact (flip6_val_ne_of_ne h23_a3).symm
        · rw [hfe'_eo3] at h1; rw [hfe'_vals.2.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col2]; exact (flip6_val_ne_of_ne h34_a3).symm
        · rw [hfe'_eo3] at h1; rw [hfe'_vals.2.2.2.2.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2]; exact (colSide_ne_opp Q.side cx3 a3).symm
      · rcases hcl1.2.2.2 rfl with rfl | rfl | rfl | rfl <;> rcases hcl2.2.2.2 rfl with rfl | rfl | rfl | rfl <;>
          try exact absurd rfl hne
        · rw [hfe'_vals.2.2.1] at h1; rw [hfe'_vals.2.2.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2]; exact fun h => he34_41 (flip6_inj Q.side h)
        · rw [hfe'_vals.2.2.1] at h1; rw [hfe'_vals.2.2.2.2.2.2.2] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col1]; exact flip6_val_ne_of_ne h34_y4
        · rw [hfe'_vals.2.2.1] at h1; rw [hfe'_eo4] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col2]; exact flip6_val_ne_of_ne h34_a4
        · rw [hfe'_vals.2.2.2.1] at h1; rw [hfe'_vals.2.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2]; exact fun h => he34_41.symm (flip6_inj Q.side h)
        · rw [hfe'_vals.2.2.2.1] at h1; rw [hfe'_vals.2.2.2.2.2.2.2] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col1]; exact flip6_val_ne_of_ne h41_y4
        · rw [hfe'_vals.2.2.2.1] at h1; rw [hfe'_eo4] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col2]; exact flip6_val_ne_of_ne h41_a4
        · rw [hfe'_vals.2.2.2.2.2.2.2] at h1; rw [hfe'_vals.2.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col1]; exact (flip6_val_ne_of_ne h34_y4).symm
        · rw [hfe'_vals.2.2.2.2.2.2.2] at h1; rw [hfe'_vals.2.2.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col1]; exact (flip6_val_ne_of_ne h41_y4).symm
        · rw [hfe'_vals.2.2.2.2.2.2.2] at h1; rw [hfe'_eo4] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2]; exact colSide_ne_opp Q.side cy4 a4
        · rw [hfe'_eo4] at h1; rw [hfe'_vals.2.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col2]; exact (flip6_val_ne_of_ne h34_a4).symm
        · rw [hfe'_eo4] at h1; rw [hfe'_vals.2.2.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2, ← hflip_col2]; exact (flip6_val_ne_of_ne h41_a4).symm
        · rw [hfe'_eo4] at h1; rw [hfe'_vals.2.2.2.2.2.2.2] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2]; exact (colSide_ne_opp Q.side cy4 a4).symm
    · -- `v ∉ [Q.v₁, Q.v₂, Q.v₃, Q.v₄]`, so NEITHER `e₁` nor `e₂` is in `[Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁]`!
      have hnot4 : ∀ e, v ∈ G.ends e → e ∉ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁] := fun e hve h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl
        · rw [Q.e₁₂_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact hvQ (by simp)
        · rw [Q.e₂₃_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact hvQ (by simp)
        · rw [Q.e₃₄_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact hvQ (by simp)
        · rw [Q.e₄₁_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact hvQ (by simp)
      have hnot8_of : ∀ e, v ∈ G.ends e → e ∉ [Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄] →
          e ∉ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁, Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄] := fun e hve hne4 h8 => by
        have hn4 := hnot4 e hve
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h8 hn4 hne4
        rcases h8 with h | h | h | h | h | h | h | h
        · exact hn4 (Or.inl h)
        · exact hn4 (Or.inr (Or.inl h))
        · exact hn4 (Or.inr (Or.inr (Or.inl h)))
        · exact hn4 (Or.inr (Or.inr (Or.inr h)))
        · exact hne4 (Or.inl h)
        · exact hne4 (Or.inr (Or.inl h))
        · exact hne4 (Or.inr (Or.inr (Or.inl h)))
        · exact hne4 (Or.inr (Or.inr (Or.inr h)))
      have hex_end : ∀ e, v ∈ G.ends e → e ∈ [Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄] →
          ((e = Q.ex₁ ∨ e = Q.ex₃) ∧ v = Q.x) ∨ ((e = Q.ey₂ ∨ e = Q.ey₄) ∧ v = Q.y) := fun e hve he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · rw [Q.ex₁_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl; exact Or.inl ⟨Or.inl rfl, rfl⟩; exact absurd (by simp) hvQ
        · rw [Q.ex₃_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl; exact Or.inl ⟨Or.inr rfl, rfl⟩; exact absurd (by simp) hvQ
        · rw [Q.ey₂_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl; exact Or.inr ⟨Or.inl rfl, rfl⟩; exact absurd (by simp) hvQ
        · rw [Q.ey₄_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl; exact Or.inr ⟨Or.inr rfl, rfl⟩; exact absurd (by simp) hvQ
      by_cases he1 : e₁ ∈ [Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄]
      · by_cases he2 : e₂ ∈ [Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄]
        · rcases hex_end e₁ hv1 he1 with ⟨h1x, rfl⟩ | ⟨h1y, rfl⟩ <;> rcases hex_end e₂ hv2 he2 with ⟨h2x, hx⟩ | ⟨h2y, hy⟩
          · rcases h1x with rfl | rfl <;> rcases h2x with rfl | rfl <;> try exact absurd rfl hne
            · rw [hfe'_vals.2.2.2.2.1] at h1; rw [hfe'_vals.2.2.2.2.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2]; exact fun h => hx13 (colSide_inj _ h)
            · rw [hfe'_vals.2.2.2.2.2.1] at h1; rw [hfe'_vals.2.2.2.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2]; exact fun h => hx13.symm (colSide_inj _ h)
          · exact absurd hy hxy_ne
          · exact absurd hx hxy_ne.symm
          · rcases h1y with rfl | rfl <;> rcases h2y with rfl | rfl <;> try exact absurd rfl hne
            · rw [hfe'_vals.2.2.2.2.2.2.1] at h1; rw [hfe'_vals.2.2.2.2.2.2.2] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2]; exact fun h => hy24 (colSide_inj _ h)
            · rw [hfe'_vals.2.2.2.2.2.2.2] at h1; rw [hfe'_vals.2.2.2.2.2.2.1] at h2; rw [← Option.some.inj h1, ← Option.some.inj h2]; exact fun h => hy24.symm (colSide_inj _ h)
        · rw [hfe'_out e₂ (hnot8_of e₂ hv2 he2)] at h2
          intro heq; subst heq
          rcases hex_end e₁ hv1 he1 with ⟨h1x, rfl⟩ | ⟨h1y, rfl⟩
          · rcases h1x with rfl | rfl
            · rw [hfe'_vals.2.2.2.2.1] at h1; rw [← Option.some.inj h1] at h2; exact hxy_no_same_pal Q.x (Or.inl rfl) e₂ cx1 he2 hv2 h2
            · rw [hfe'_vals.2.2.2.2.2.1] at h1; rw [← Option.some.inj h1] at h2; exact hxy_no_same_pal Q.x (Or.inl rfl) e₂ cx3 he2 hv2 h2
          · rcases h1y with rfl | rfl
            · rw [hfe'_vals.2.2.2.2.2.2.1] at h1; rw [← Option.some.inj h1] at h2; exact hxy_no_same_pal Q.y (Or.inr rfl) e₂ cy2 he2 hv2 h2
            · rw [hfe'_vals.2.2.2.2.2.2.2] at h1; rw [← Option.some.inj h1] at h2; exact hxy_no_same_pal Q.y (Or.inr rfl) e₂ cy4 he2 hv2 h2
      · by_cases he2 : e₂ ∈ [Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄]
        · rw [hfe'_out e₁ (hnot8_of e₁ hv1 he1)] at h1
          intro heq; subst heq
          rcases hex_end e₂ hv2 he2 with ⟨h2x, rfl⟩ | ⟨h2y, rfl⟩
          · rcases h2x with rfl | rfl
            · rw [hfe'_vals.2.2.2.2.1] at h2; rw [← Option.some.inj h2] at h1; exact hxy_no_same_pal Q.x (Or.inl rfl) e₁ cx1 he1 hv1 h1
            · rw [hfe'_vals.2.2.2.2.2.1] at h2; rw [← Option.some.inj h2] at h1; exact hxy_no_same_pal Q.x (Or.inl rfl) e₁ cx3 he1 hv1 h1
          · rcases h2y with rfl | rfl
            · rw [hfe'_vals.2.2.2.2.2.2.1] at h2; rw [← Option.some.inj h2] at h1; exact hxy_no_same_pal Q.y (Or.inr rfl) e₁ cy2 he1 hv1 h1
            · rw [hfe'_vals.2.2.2.2.2.2.2] at h2; rw [← Option.some.inj h2] at h1; exact hxy_no_same_pal Q.y (Or.inr rfl) e₁ cy4 he1 hv1 h1
        · rw [hfe'_out e₁ (hnot8_of e₁ hv1 he1)] at h1; rw [hfe'_out e₂ (hnot8_of e₂ hv2 he2)] at h2
          exact g.fe_proper e₁ e₂ hne ⟨v, hv1, hv2⟩ c₁ c₂ h1 h2
  -- Build the updated `GlobalColorState D`!
  let g' : GlobalColorState D :=
    { fv := fv', fe := fe'
      fv_proper := fun e u v he c₁ c₂ h1 h2 => by
        have hpal : ∀ w c, fv' w = some c → (w ∈ V₁ ↔ c.val < 3) := fun w c hw => by
          by_cases hwQ : w ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwQ
            rcases hwQ with rfl | rfl | rfl | rfl
            · rw [hfv'_vals.1] at hw; rw [← Option.some.inj hw, Q.v_side _ (by simp)]; cases Q.side <;> simp [colSide, col1_6, col2_6]
            · rw [hfv'_vals.2.1] at hw; rw [← Option.some.inj hw, Q.v_side _ (by simp)]; cases Q.side <;> simp [colSide, col1_6, col2_6]
            · rw [hfv'_vals.2.2.1] at hw; rw [← Option.some.inj hw, Q.v_side _ (by simp)]; cases Q.side <;> simp [colSide, col1_6, col2_6]
            · rw [hfv'_vals.2.2.2] at hw; rw [← Option.some.inj hw, Q.v_side _ (by simp)]; cases Q.side <;> simp [colSide, col1_6, col2_6]
          · rw [hfv'_out w hwQ] at hw; exact g.fv_palette w c hw
        have hQ_pair : ∀ (x y : V) (cx cy : Fin 6), G.ends e = s(x, y) →
            x ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄] → fv' x = some cx → fv' y = some cy → cx ≠ cy := by
          intro x y cx cy hxy hxQ hcx hcy
          by_cases hys : (y ∈ V₁) ↔ Q.side = true
          · have heQ := fourCycle_int_edges_only D hxy hxQ hys
            simp only [List.mem_cons, List.not_mem_nil, or_false] at heQ
            rcases heQ with rfl | rfl | rfl | rfl
            · rcases Sym2.eq_iff.mp (hxy.symm.trans Q.e₁₂_ends) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [hfv'_vals.1] at hcx; rw [hfv'_vals.2.1] at hcy; rw [← Option.some.inj hcx, ← Option.some.inj hcy]; exact fun h => hv12 (colSide_inj _ h)
              · rw [hfv'_vals.2.1] at hcx; rw [hfv'_vals.1] at hcy; rw [← Option.some.inj hcx, ← Option.some.inj hcy]; exact fun h => hv12.symm (colSide_inj _ h)
            · rcases Sym2.eq_iff.mp (hxy.symm.trans Q.e₂₃_ends) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [hfv'_vals.2.1] at hcx; rw [hfv'_vals.2.2.1] at hcy; rw [← Option.some.inj hcx, ← Option.some.inj hcy]; exact fun h => hv23 (colSide_inj _ h)
              · rw [hfv'_vals.2.2.1] at hcx; rw [hfv'_vals.2.1] at hcy; rw [← Option.some.inj hcx, ← Option.some.inj hcy]; exact fun h => hv23.symm (colSide_inj _ h)
            · rcases Sym2.eq_iff.mp (hxy.symm.trans Q.e₃₄_ends) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [hfv'_vals.2.2.1] at hcx; rw [hfv'_vals.2.2.2] at hcy; rw [← Option.some.inj hcx, ← Option.some.inj hcy]; exact fun h => hv34 (colSide_inj _ h)
              · rw [hfv'_vals.2.2.2] at hcx; rw [hfv'_vals.2.2.1] at hcy; rw [← Option.some.inj hcx, ← Option.some.inj hcy]; exact fun h => hv34.symm (colSide_inj _ h)
            · rcases Sym2.eq_iff.mp (hxy.symm.trans Q.e₄₁_ends) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [hfv'_vals.2.2.2] at hcx; rw [hfv'_vals.1] at hcy; rw [← Option.some.inj hcx, ← Option.some.inj hcy]; exact fun h => hv41 (colSide_inj _ h)
              · rw [hfv'_vals.1] at hcx; rw [hfv'_vals.2.2.2] at hcy; rw [← Option.some.inj hcx, ← Option.some.inj hcy]; exact fun h => hv41.symm (colSide_inj _ h)
          · intro heq; subst heq
            exact hys ((hpal y cx hcy).trans ((hpal x cx hcx).symm.trans (Q.v_side x hxQ)))
        by_cases hu : u ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄]
        · exact hQ_pair u v c₁ c₂ he hu h1 h2
        · by_cases hv : v ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄]
          · exact (hQ_pair v u c₂ c₁ (he.trans Sym2.eq_swap) hv h2 h1).symm
          · rw [hfv'_out u hu] at h1; rw [hfv'_out v hv] at h2; exact g.fv_proper e u v he c₁ c₂ h1 h2
      fe_proper := hfe'_proper
      fv_fe_compat := fun v e c₁ c₂ hv h1 h2 => by
        by_cases hvQ : v ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄]
        · have hcl := hQv_edges v e c₂ hv h2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hvQ
          rcases hvQ with rfl | rfl | rfl | rfl
          · rw [hfv'_vals.1] at h1; rw [← Option.some.inj h1]
            rcases hcl.1 rfl with rfl | rfl | rfl | rfl
            · rw [hfe'_vals.1] at h2; rw [← Option.some.inj h2, ← hflip_col1]; exact (flip6_val_ne_of_ne h12_v1).symm
            · rw [hfe'_vals.2.2.2.1] at h2; rw [← Option.some.inj h2, ← hflip_col1]; exact (flip6_val_ne_of_ne h41_v1).symm
            · rw [hfe'_vals.2.2.2.2.1] at h2; rw [← Option.some.inj h2]; exact fun h => hxv1.symm (colSide_inj _ h)
            · rw [hfe'_eo1] at h2; rw [← Option.some.inj h2]; exact colSide_ne_opp Q.side cv1 a1
          · rw [hfv'_vals.2.1] at h1; rw [← Option.some.inj h1]
            rcases hcl.2.1 rfl with rfl | rfl | rfl | rfl
            · rw [hfe'_vals.1] at h2; rw [← Option.some.inj h2, ← hflip_col1]; exact (flip6_val_ne_of_ne h12_v2).symm
            · rw [hfe'_vals.2.1] at h2; rw [← Option.some.inj h2, ← hflip_col1]; exact (flip6_val_ne_of_ne h23_v2).symm
            · rw [hfe'_vals.2.2.2.2.2.2.1] at h2; rw [← Option.some.inj h2]; exact fun h => hyv2.symm (colSide_inj _ h)
            · rw [hfe'_eo2] at h2; rw [← Option.some.inj h2]; exact colSide_ne_opp Q.side cv2 a2
          · rw [hfv'_vals.2.2.1] at h1; rw [← Option.some.inj h1]
            rcases hcl.2.2.1 rfl with rfl | rfl | rfl | rfl
            · rw [hfe'_vals.2.1] at h2; rw [← Option.some.inj h2, ← hflip_col1]; exact (flip6_val_ne_of_ne h23_v3).symm
            · rw [hfe'_vals.2.2.1] at h2; rw [← Option.some.inj h2, ← hflip_col1]; exact (flip6_val_ne_of_ne h34_v3).symm
            · rw [hfe'_vals.2.2.2.2.2.1] at h2; rw [← Option.some.inj h2]; exact fun h => hxv3.symm (colSide_inj _ h)
            · rw [hfe'_eo3] at h2; rw [← Option.some.inj h2]; exact colSide_ne_opp Q.side cv3 a3
          · rw [hfv'_vals.2.2.2] at h1; rw [← Option.some.inj h1]
            rcases hcl.2.2.2 rfl with rfl | rfl | rfl | rfl
            · rw [hfe'_vals.2.2.1] at h2; rw [← Option.some.inj h2, ← hflip_col1]; exact (flip6_val_ne_of_ne h34_v4).symm
            · rw [hfe'_vals.2.2.2.1] at h2; rw [← Option.some.inj h2, ← hflip_col1]; exact (flip6_val_ne_of_ne h41_v4).symm
            · rw [hfe'_vals.2.2.2.2.2.2.2] at h2; rw [← Option.some.inj h2]; exact fun h => hyv4.symm (colSide_inj _ h)
            · rw [hfe'_eo4] at h2; rw [← Option.some.inj h2]; exact colSide_ne_opp Q.side cv4 a4
        · rw [hfv'_out v hvQ] at h1
          by_cases he8 : e ∈ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁, Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at he8
            rcases he8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [Q.e₁₂_ends, Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> exact absurd (by simp) hvQ
            · rw [Q.e₂₃_ends, Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> exact absurd (by simp) hvQ
            · rw [Q.e₃₄_ends, Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> exact absurd (by simp) hvQ
            · rw [Q.e₄₁_ends, Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> exact absurd (by simp) hvQ
            · rw [Q.ex₁_ends, Sym2.mem_iff] at hv
              rcases hv with rfl | rfl
              · rw [hfe'_vals.2.2.2.2.1] at h2; rw [← Option.some.inj h2]
                have hcp := (g.fv_palette Q.x c₁ h1).symm.trans hx_opp
                intro heq; rw [heq] at hcp; cases hs : Q.side <;> simp [hs, colSide, col1_6, col2_6] at hcp
              · exact absurd (by simp) hvQ
            · rw [Q.ex₃_ends, Sym2.mem_iff] at hv
              rcases hv with rfl | rfl
              · rw [hfe'_vals.2.2.2.2.2.1] at h2; rw [← Option.some.inj h2]
                have hcp := (g.fv_palette Q.x c₁ h1).symm.trans hx_opp
                intro heq; rw [heq] at hcp; cases hs : Q.side <;> simp [hs, colSide, col1_6, col2_6] at hcp
              · exact absurd (by simp) hvQ
            · rw [Q.ey₂_ends, Sym2.mem_iff] at hv
              rcases hv with rfl | rfl
              · rw [hfe'_vals.2.2.2.2.2.2.1] at h2; rw [← Option.some.inj h2]
                have hcp := (g.fv_palette Q.y c₁ h1).symm.trans hy_opp
                intro heq; rw [heq] at hcp; cases hs : Q.side <;> simp [hs, colSide, col1_6, col2_6] at hcp
              · exact absurd (by simp) hvQ
            · rw [Q.ey₄_ends, Sym2.mem_iff] at hv
              rcases hv with rfl | rfl
              · rw [hfe'_vals.2.2.2.2.2.2.2] at h2; rw [← Option.some.inj h2]
                have hcp := (g.fv_palette Q.y c₁ h1).symm.trans hy_opp
                intro heq; rw [heq] at hcp; cases hs : Q.side <;> simp [hs, colSide, col1_6, col2_6] at hcp
              · exact absurd (by simp) hvQ
          · rw [hfe'_out e he8] at h2; exact g.fv_fe_compat v e c₁ c₂ hv h1 h2
      fe_pi_none := fun e hpi => by
        have hn8 : e ∉ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁, Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          have hnex : ∀ x ∈ [Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄], x ∉ π := fun x hx hpx => by
            cases hs : Q.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hext <;>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
              rcases hx with rfl | rfl | rfl | rfl <;>
              exact Finset.disjoint_left.mp D.disj_pi hpx (by first
                | exact Finset.mem_union_left _ (Finset.mem_union_right _ hext.1)
                | exact Finset.mem_union_left _ (Finset.mem_union_right _ hext.2.1)
                | exact Finset.mem_union_left _ (Finset.mem_union_right _ hext.2.2.1)
                | exact Finset.mem_union_left _ (Finset.mem_union_right _ hext.2.2.2)
                | exact Finset.mem_union_left _ (Finset.mem_union_left _ hext.1)
                | exact Finset.mem_union_left _ (Finset.mem_union_left _ hext.2.1)
                | exact Finset.mem_union_left _ (Finset.mem_union_left _ hext.2.2.1)
                | exact Finset.mem_union_left _ (Finset.mem_union_left _ hext.2.2.2))
          exact ⟨fun h => Q.es_not_pi.1 (h ▸ hpi), fun h => Q.es_not_pi.2.1 (h ▸ hpi),
            fun h => Q.es_not_pi.2.2.1 (h ▸ hpi), fun h => Q.es_not_pi.2.2.2 (h ▸ hpi),
            fun h => hnex _ (by simp) (h ▸ hpi), fun h => hnex _ (by simp) (h ▸ hpi),
            fun h => hnex _ (by simp) (h ▸ hpi), fun h => hnex _ (by simp) (h ▸ hpi)⟩
        rw [hfe'_out e hn8]; exact g.fe_pi_none e hpi
      fv_palette := fun v c h => by
        by_cases hvQ : v ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hvQ
          rcases hvQ with rfl | rfl | rfl | rfl
          · rw [hfv'_vals.1] at h; rw [← Option.some.inj h, Q.v_side _ (by simp)]; cases Q.side <;> simp [colSide, col1_6, col2_6]
          · rw [hfv'_vals.2.1] at h; rw [← Option.some.inj h, Q.v_side _ (by simp)]; cases Q.side <;> simp [colSide, col1_6, col2_6]
          · rw [hfv'_vals.2.2.1] at h; rw [← Option.some.inj h, Q.v_side _ (by simp)]; cases Q.side <;> simp [colSide, col1_6, col2_6]
          · rw [hfv'_vals.2.2.2] at h; rw [← Option.some.inj h, Q.v_side _ (by simp)]; cases Q.side <;> simp [colSide, col1_6, col2_6]
        · rw [hfv'_out v hvQ] at h; exact g.fv_palette v c h
      fe_F1_pal := fun e h1 => by
        cases hs : Q.side
        · rw [hfe'_out e (heo_not8 e (by simp [hs, h1]))]; exact g.fe_F1_pal e h1
        · by_cases he4 : e ∈ [Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at he4
            rcases he4 with rfl | rfl | rfl | rfl
            · exact ⟨cx1, by simpa [hs, colSide] using hfe'_vals.2.2.2.2.1⟩
            · exact ⟨cx3, by simpa [hs, colSide] using hfe'_vals.2.2.2.2.2.1⟩
            · exact ⟨cy2, by simpa [hs, colSide] using hfe'_vals.2.2.2.2.2.2.1⟩
            · exact ⟨cy4, by simpa [hs, colSide] using hfe'_vals.2.2.2.2.2.2.2⟩
          · have hn8 : e ∉ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁, Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄] := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he4 ⊢
              rintro (rfl | rfl | rfl | rfl | h)
              · exact Finset.disjoint_left.mp D.disj13 h1 Q.es_F3.1
              · exact Finset.disjoint_left.mp D.disj13 h1 Q.es_F3.2.1
              · exact Finset.disjoint_left.mp D.disj13 h1 Q.es_F3.2.2.1
              · exact Finset.disjoint_left.mp D.disj13 h1 Q.es_F3.2.2.2
              · exact he4 h
            rw [hfe'_out e hn8]; exact g.fe_F1_pal e h1
      fe_F2_pal := fun e h2 => by
        cases hs : Q.side
        · by_cases he4 : e ∈ [Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at he4
            rcases he4 with rfl | rfl | rfl | rfl
            · exact ⟨cx1, by simpa [hs, colSide] using hfe'_vals.2.2.2.2.1⟩
            · exact ⟨cx3, by simpa [hs, colSide] using hfe'_vals.2.2.2.2.2.1⟩
            · exact ⟨cy2, by simpa [hs, colSide] using hfe'_vals.2.2.2.2.2.2.1⟩
            · exact ⟨cy4, by simpa [hs, colSide] using hfe'_vals.2.2.2.2.2.2.2⟩
          · have hn8 : e ∉ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁, Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄] := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he4 ⊢
              rintro (rfl | rfl | rfl | rfl | h)
              · exact Finset.disjoint_left.mp D.disj23 h2 Q.es_F3.1
              · exact Finset.disjoint_left.mp D.disj23 h2 Q.es_F3.2.1
              · exact Finset.disjoint_left.mp D.disj23 h2 Q.es_F3.2.2.1
              · exact Finset.disjoint_left.mp D.disj23 h2 Q.es_F3.2.2.2
              · exact he4 h
            rw [hfe'_out e hn8]; exact g.fe_F2_pal e h2
        · rw [hfe'_out e (heo_not8 e (by simp [hs, h2]))]; exact g.fe_F2_pal e h2
      fe_badPath_e34_pal := fun P hP => by
        have hn8 : P.e₃₄ ∉ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁, Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (h | h | h | h | h | h | h | h)
          · have hm : P.v₃ ∈ G.ends Q.e₁₂ := h ▸ P.e₃₄_ends ▸ Sym2.mem_mk_left _ _
            rw [Q.e₁₂_ends, Sym2.mem_iff] at hm; rcases hm with hm | hm <;> exact D.disj_path_four P hP Q hQ P.v₃ (by simp) (by rw [hm]; simp)
          · have hm : P.v₃ ∈ G.ends Q.e₂₃ := h ▸ P.e₃₄_ends ▸ Sym2.mem_mk_left _ _
            rw [Q.e₂₃_ends, Sym2.mem_iff] at hm; rcases hm with hm | hm <;> exact D.disj_path_four P hP Q hQ P.v₃ (by simp) (by rw [hm]; simp)
          · have hm : P.v₃ ∈ G.ends Q.e₃₄ := h ▸ P.e₃₄_ends ▸ Sym2.mem_mk_left _ _
            rw [Q.e₃₄_ends, Sym2.mem_iff] at hm; rcases hm with hm | hm <;> exact D.disj_path_four P hP Q hQ P.v₃ (by simp) (by rw [hm]; simp)
          · have hm : P.v₃ ∈ G.ends Q.e₄₁ := h ▸ P.e₃₄_ends ▸ Sym2.mem_mk_left _ _
            rw [Q.e₄₁_ends, Sym2.mem_iff] at hm; rcases hm with hm | hm <;> exact D.disj_path_four P hP Q hQ P.v₃ (by simp) (by rw [hm]; simp)
          · exact hext_nF3 _ (by simp) (h ▸ P.e₃₄_F3)
          · exact hext_nF3 _ (by simp) (h ▸ P.e₃₄_F3)
          · exact hext_nF3 _ (by simp) (h ▸ P.e₃₄_F3)
          · exact hext_nF3 _ (by simp) (h ▸ P.e₃₄_F3)
        rw [hfe'_out P.e₃₄ hn8]; exact g.fe_badPath_e34_pal P hP }
  refine ⟨g', hfv'_out, fun v hv => ?_, hfe'_out, fun e he => ?_, fun e he w hw => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · simp [g', hfv'_vals.1]
    · simp [g', hfv'_vals.2.1]
    · simp [g', hfv'_vals.2.2.1]
    · simp [g', hfv'_vals.2.2.2]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · simp [g', hfe'_vals.1]
    · simp [g', hfe'_vals.2.1]
    · simp [g', hfe'_vals.2.2.1]
    · simp [g', hfe'_vals.2.2.2.1]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · rw [Q.ex₁_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl
      · right; cases hs : Q.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hdeg_same_2 ⊢ <;> exact hdeg_same_2.1.1
      · left; simp
    · rw [Q.ex₃_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl
      · right; cases hs : Q.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hdeg_same_2 ⊢ <;> exact hdeg_same_2.1.1
      · left; simp
    · rw [Q.ey₂_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl
      · right; cases hs : Q.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hdeg_same_2 ⊢ <;> exact hdeg_same_2.1.2
      · left; simp
    · rw [Q.ey₄_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl
      · right; cases hs : Q.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hdeg_same_2 ⊢ <;> exact hdeg_same_2.1.2
      · left; simp
-- Fold Stage 6 over all `D.fourCycles`!

/-- **Kostochka's Theorem 2 (1996, pp. 207–210):**
Every finite loopless `5`-regular multigraph `G` with a perfect matching is totally `7`-colorable. -/
theorem kostochka_five_regular_perfect_matching (G : Multigraph V E) (hloop : G.IsLoopless)
    (hreg : G.IsRegularOfDegree 5) (π₀ : Finset E) (hπ₀ : G.IsPerfectMatching π₀) :
    G.TotalColorable 7 := by
  classical
  obtain ⟨π, V₁, F₁, F₂, F₃, ⟨D⟩⟩ := lemma5_five_regular_decomp G hloop hreg π₀ hπ₀
  -- Run Stages 2–4 on side 1 (`D`, colors `0..2`) and on side 2 (`D.swap`, colors `3..5`)!
  obtain ⟨st1, h1_fv, h1_oc, h1_bp, _, h1_oc_f, h1_bp_f⟩ := half_stages_2_to_4 D
  obtain ⟨st2, h2_fv, h2_oc, h2_bp, _, h2_oc_f, _⟩ := half_stages_2_to_4 D.swap
  -- Helpers relating `D.swap` lists back to `D` lists:
  have h2_fv_orig : ∀ v : V, (st2.fv v).isSome ↔
      (v ∉ V₁ ∧ ¬ ∃ Q ∈ D.fourCycles, Q.side = false ∧ v ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄]) := by
    intro v; rw [h2_fv v]
    simp only [Lemma5Decomp.swap, Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_map,
      exists_exists_and_eq_and, Bool.not_eq_true']
  have h2_oc_orig : ∀ C ∈ D.oddCycles, C.side = false → ∀ (k : ℕ) (hk : k < C.es.length),
      (st2.fe3 (C.es[k]'hk)).isSome ↔ (2 ≤ k ∧ k % 2 = 0) := by
    intro C hC hs k hk
    exact h2_oc _ (List.mem_map.mpr ⟨C, hC, rfl⟩) (by simp [hs]) k hk
  have h2_bp_orig : ∀ P ∈ D.badPaths, P.side = false →
      st2.fe3 P.e₁₂ = none ∧ st2.fe3 P.e₂₃ = none ∧ (st2.fe3 P.e₃₄).isSome := by
    intro P hP hs
    exact h2_bp _ (List.mem_map.mpr ⟨P, hP, rfl⟩) (by simp [hs])
  have h2_oc_t : ∀ C ∈ D.oddCycles, C.side = true → ∀ e ∈ C.es, st2.fe3 e = none := by
    intro C hC hs e he
    exact h2_oc_f _ (List.mem_map.mpr ⟨C, hC, rfl⟩) (by simp [hs]) e he
  -- Helper: `st1.fe1` and `st2.fe1` are proper on `G` AND satisfy all Stage 2 (2)–(4) shrinking inequalities!
  have hfe1_G_prop : ∀ e₁ e₂ : {e : E // e ∈ F₁}, e₁ ≠ e₂ → (∃ v, v ∈ G.ends e₁.1 ∧ v ∈ G.ends e₂.1) →
      st1.fe1 e₁ ≠ st1.fe1 e₂ := fun e₁ e₂ hne ⟨v, h1, h2⟩ =>
    st1.fe1_proper_R1 e₁ e₂ hne ⟨shrinkMap D v,
      by simp [graphR1, Sym2.mem_map]; exact ⟨v, h1, rfl⟩,
      by simp [graphR1, Sym2.mem_map]; exact ⟨v, h2, rfl⟩⟩
  have hfe2_G_prop : ∀ e₁ e₂ : {e : E // e ∈ F₂}, e₁ ≠ e₂ → (∃ v, v ∈ G.ends e₁.1 ∧ v ∈ G.ends e₂.1) →
      st2.fe1 e₁ ≠ st2.fe1 e₂ := fun e₁ e₂ hne ⟨v, h1, h2⟩ =>
    st2.fe1_proper_R1 e₁ e₂ hne ⟨shrinkMap D.swap v,
      by simp [graphR1, Sym2.mem_map]; exact ⟨v, h1, rfl⟩,
      by simp [graphR1, Sym2.mem_map]; exact ⟨v, h2, rfl⟩⟩
  have hfe1_G_compat : ∀ (v : V) (e : {e : E // e ∈ F₁}) (c : Fin 3),
      v ∈ G.ends e.1 → st1.fv v = some c → st1.fe1 e ≠ c := fun v e c hv hvc =>
    st1.fe1_compat_fv v e c (by
      simp [graphR1, Sym2.mem_map]
      exact ⟨v, hv, (shrinkMap_props D).2.2.1 v (st1.fv_sub_V1 v c hvc)⟩) hvc
  have hfe2_G_compat : ∀ (v : V) (e : {e : E // e ∈ F₂}) (c : Fin 3),
      v ∈ G.ends e.1 → st2.fv v = some c → st2.fe1 e ≠ c := fun v e c hv hvc =>
    st2.fe1_compat_fv v e c (by
      simp [graphR1, Sym2.mem_map]
      exact ⟨v, hv, (shrinkMap_props D.swap).2.2.1 v (st2.fv_sub_V1 v c hvc)⟩) hvc
  -- Shrinking inequalities from `st1.fe1_proper_R1` and `st2.fe1_proper_R1`!
  have hshrink_F1 : ∀ p ∈ shrinkPairs D, ∀ (e₁ e₂ : {e : E // e ∈ F₁}),
      p.1 ∈ G.ends e₁.1 → p.2 ∈ G.ends e₂.1 → st1.fe1 e₁ ≠ st1.fe1 e₂ := by
    intro p hp e₁ e₂ h1 h2
    have hsp := (shrinkPairs_spec D).1 p hp
    have hsm := (shrinkMap_props D).1 p hp
    have hne : e₁ ≠ e₂ := fun h => by
      subst h
      obtain ⟨u, hu⟩ := G.ends_eq_otherEnd_any h1
      have hcr := V3_F12_cross D hsp.2.2.2.1 (Finset.mem_union_left _ e₁.2) h1 hu
      rw [hu, Sym2.mem_iff] at h2
      rcases h2 with h2 | h2
      · exact hsp.1 h2.symm
      · exact hsp.2.2.1 (h2 ▸ hcr.mpr hsp.2.1)
    exact st1.fe1_proper_R1 e₁ e₂ hne ⟨p.1,
      by simp [graphR1, Sym2.mem_map]; exact ⟨p.1, h1, hsm.1⟩,
      by simp [graphR1, Sym2.mem_map]; exact ⟨p.2, h2, hsm.2⟩⟩
  have hshrink_F2 : ∀ p ∈ shrinkPairs D.swap, ∀ (e₁ e₂ : {e : E // e ∈ F₂}),
      p.1 ∈ G.ends e₁.1 → p.2 ∈ G.ends e₂.1 → st2.fe1 e₁ ≠ st2.fe1 e₂ := by
    intro p hp e₁ e₂ h1 h2
    have hsp := (shrinkPairs_spec D.swap).1 p hp
    have hsm := (shrinkMap_props D.swap).1 p hp
    have hne : e₁ ≠ e₂ := fun h => by
      subst h
      obtain ⟨u, hu⟩ := G.ends_eq_otherEnd_any h1
      have hcr := V3_F12_cross D.swap hsp.2.2.2.1 (Finset.mem_union_left _ e₁.2) h1 hu
      rw [hu, Sym2.mem_iff] at h2
      rcases h2 with h2 | h2
      · exact hsp.1 h2.symm
      · exact hsp.2.2.1 (h2 ▸ hcr.mpr hsp.2.1)
    exact st2.fe1_proper_R1 e₁ e₂ hne ⟨p.1,
      by simp [graphR1, Sym2.mem_map]; exact ⟨p.1, h1, hsm.1⟩,
      by simp [graphR1, Sym2.mem_map]; exact ⟨p.2, h2, hsm.2⟩⟩
  -- `st1.fe3` and `st2.fe3` are disjointly supported (since `st1.fe3` edges have endpoints in `V₁`, `st2.fe3` in `V₁ᶜ`)!
  let fv0 : V → Option (Fin 6) := fun v =>
    if v ∈ V₁ then (st1.fv v).map col1_6 else (st2.fv v).map col2_6
  let fe0 : E → Option (Fin 6) := fun e =>
    if h1 : e ∈ F₁ then some (col1_6 (st1.fe1 ⟨e, h1⟩))
    else if h2 : e ∈ F₂ then some (col2_6 (st2.fe1 ⟨e, h2⟩))
    else if (st1.fe3 e).isSome then (st1.fe3 e).map col1_6
    else (st2.fe3 e).map col2_6
  have hfe0_F1 : ∀ (e : E) (h : e ∈ F₁), fe0 e = some (col1_6 (st1.fe1 ⟨e, h⟩)) := fun e h => by
    simp [fe0, h]
  have hfe0_F2 : ∀ (e : E) (h : e ∈ F₂), fe0 e = some (col2_6 (st2.fe1 ⟨e, h⟩)) := fun e h => by
    have hn1 : e ∉ F₁ := fun h1 => Finset.disjoint_left.mp D.disj12 h1 h
    simp [fe0, hn1, h]
  have hfe0_F3 : ∀ (e : E), e ∈ F₃ →
      fe0 e = if (st1.fe3 e).isSome then (st1.fe3 e).map col1_6 else (st2.fe3 e).map col2_6 := fun e h => by
    have hn1 : e ∉ F₁ := fun h1 => Finset.disjoint_left.mp D.disj13 h1 h
    have hn2 : e ∉ F₂ := fun h2 => Finset.disjoint_left.mp D.disj23 h2 h
    simp [fe0, hn1, hn2]
  have hfe0_pi : ∀ e ∈ π, fe0 e = none := fun e h => by
    have hn1 : e ∉ F₁ := fun h1 => Finset.disjoint_left.mp D.disj_pi h (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
    have hn2 : e ∉ F₂ := fun h2 => Finset.disjoint_left.mp D.disj_pi h (Finset.mem_union_left _ (Finset.mem_union_right _ h2))
    have hn3 : e ∉ F₃ := fun h3 => Finset.disjoint_left.mp D.disj_pi h (Finset.mem_union_right _ h3)
    have h1n : st1.fe3 e = none := by
      cases hc : st1.fe3 e with | none => rfl | some c => exact absurd (st1.fe3_sub_F3 e c hc) hn3
    have h2n : st2.fe3 e = none := by
      cases hc : st2.fe3 e with | none => rfl | some c => exact absurd (st2.fe3_sub_F3 e c hc) hn3
    simp [fe0, hn1, hn2, h1n, h2n]
  -- Classify any `fe0 e = some c` into its `F₁ / F₂ / st1.fe3 / st2.fe3` source!
  have hfe0_cases : ∀ e c, fe0 e = some c →
      (∃ h : e ∈ F₁, c = col1_6 (st1.fe1 ⟨e, h⟩)) ∨
      (∃ h : e ∈ F₂, c = col2_6 (st2.fe1 ⟨e, h⟩)) ∨
      (∃ c1, st1.fe3 e = some c1 ∧ c = col1_6 c1) ∨
      (∃ c2, st2.fe3 e = some c2 ∧ c = col2_6 c2) := by
    intro e c h
    dsimp only [fe0] at h
    by_cases h1 : e ∈ F₁
    · simp only [h1, ↓reduceDIte] at h; exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
    · simp only [h1, ↓reduceDIte] at h
      by_cases h2 : e ∈ F₂
      · simp only [h2, ↓reduceDIte] at h; exact Or.inr (Or.inl ⟨h2, (Option.some.inj h).symm⟩)
      · simp only [h2, ↓reduceDIte] at h
        by_cases h3 : (st1.fe3 e).isSome
        · simp only [h3, ↓reduceIte] at h
          obtain ⟨c1, hc1⟩ := Option.isSome_iff_exists.mp h3
          rw [hc1] at h; exact Or.inr (Or.inr (Or.inl ⟨c1, hc1, (Option.some.inj h).symm⟩))
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
          cases hc2 : st2.fe3 e with
          | none => rw [hc2] at h; cases h
          | some c2 => simp only [hc2, Option.map_some, Option.some.injEq] at h; exact Or.inr (Or.inr (Or.inr ⟨c2, rfl, h.symm⟩))
  let g0 : GlobalColorState D :=
    { fv := fv0, fe := fe0
      fv_proper := fun e u v he c₁ c₂ h1 h2 => by
        dsimp only [fv0] at h1 h2
        by_cases hu : u ∈ V₁ <;> by_cases hv : v ∈ V₁ <;> simp only [hu, hv, ↓reduceIte] at h1 h2
        · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h1
          obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h2
          exact fun h => st1.fv_proper_G e u v he a b ha hb (colSide_inj true h)
        · obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h1
          obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp h2
          exact col1_ne_col2 a b
        · obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h1
          obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp h2
          exact (col1_ne_col2 b a).symm
        · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h1
          obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h2
          exact fun h => st2.fv_proper_G e u v he a b ha hb (colSide_inj false h)
      fe_proper := fun e₁ e₂ hne hinc c₁ c₂ h1 h2 => by
        rcases hfe0_cases e₁ c₁ h1 with ⟨ha1, rfl⟩ | ⟨ha2, rfl⟩ | ⟨a, ha3, rfl⟩ | ⟨a, ha4, rfl⟩ <;>
        rcases hfe0_cases e₂ c₂ h2 with ⟨hb1, rfl⟩ | ⟨hb2, rfl⟩ | ⟨b, hb3, rfl⟩ | ⟨b, hb4, rfl⟩
        · exact fun h => hfe1_G_prop ⟨e₁, ha1⟩ ⟨e₂, hb1⟩ (fun hx => hne (congrArg Subtype.val hx)) hinc (colSide_inj true h)
        · exact col1_ne_col2 _ _
        · exact fun h => st1.fe3_compat_fe1 ⟨e₁, ha1⟩ e₂ b hinc hb3 (colSide_inj true h)
        · exact col1_ne_col2 _ _
        · exact (col1_ne_col2 _ _).symm
        · exact fun h => hfe2_G_prop ⟨e₁, ha2⟩ ⟨e₂, hb2⟩ (fun hx => hne (congrArg Subtype.val hx)) hinc (colSide_inj false h)
        · exact (col1_ne_col2 _ _).symm
        · exact fun h => st2.fe3_compat_fe1 ⟨e₁, ha2⟩ e₂ b hinc hb4 (colSide_inj false h)
        · exact fun h => st1.fe3_compat_fe1 ⟨e₂, hb1⟩ e₁ a (by rcases hinc with ⟨v, hv1, hv2⟩; exact ⟨v, hv2, hv1⟩) ha3 (colSide_inj true h).symm
        · exact col1_ne_col2 _ _
        · exact fun h => st1.fe3_proper e₁ e₂ a b hne hinc ha3 hb3 (colSide_inj true h)
        · exact col1_ne_col2 _ _
        · exact (col1_ne_col2 _ _).symm
        · exact fun h => st2.fe3_compat_fe1 ⟨e₂, hb2⟩ e₁ a (by rcases hinc with ⟨v, hv1, hv2⟩; exact ⟨v, hv2, hv1⟩) ha4 (colSide_inj false h).symm
        · exact (col1_ne_col2 _ _).symm
        · exact fun h => st2.fe3_proper e₁ e₂ a b hne hinc ha4 hb4 (colSide_inj false h)
      fv_fe_compat := fun v e c₁ c₂ hv h1 h2 => by
        dsimp only [fv0] at h1
        by_cases hv1 : v ∈ V₁
        · simp only [hv1, ↓reduceIte] at h1
          obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h1
          rcases hfe0_cases e c₂ h2 with ⟨he1, rfl⟩ | ⟨_, rfl⟩ | ⟨b, hb3, rfl⟩ | ⟨_, _, rfl⟩
          · exact fun h => hfe1_G_compat v ⟨e, he1⟩ a hv ha (colSide_inj true h).symm
          · exact col1_ne_col2 _ _
          · exact fun h => st1.fe3_compat_fv v e a b hv ha hb3 (colSide_inj true h)
          · exact col1_ne_col2 _ _
        · simp only [hv1, ↓reduceIte] at h1
          obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h1
          rcases hfe0_cases e c₂ h2 with ⟨_, rfl⟩ | ⟨he2, rfl⟩ | ⟨_, _, rfl⟩ | ⟨b, hb4, rfl⟩
          · exact (col1_ne_col2 _ _).symm
          · exact fun h => hfe2_G_compat v ⟨e, he2⟩ a hv ha (colSide_inj false h).symm
          · exact (col1_ne_col2 _ _).symm
          · exact fun h => st2.fe3_compat_fv v e a b hv ha hb4 (colSide_inj false h)
      fe_pi_none := hfe0_pi
      fv_palette := fun v c h => by
        dsimp only [fv0] at h
        by_cases hv1 : v ∈ V₁
        · simp only [hv1, ↓reduceIte] at h
          obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
          simp [hv1, col1_6]
        · simp only [hv1, ↓reduceIte] at h
          obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
          simp only [hv1, false_iff, col2_6]; omega
      fe_F1_pal := fun e he => ⟨st1.fe1 ⟨e, he⟩, hfe0_F1 e he⟩
      fe_F2_pal := fun e he => ⟨st2.fe1 ⟨e, he⟩, hfe0_F2 e he⟩
      fe_badPath_e34_pal := fun P hP => by
        cases hs : P.side
        · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (h2_bp_orig P hP hs).2.2
          refine ⟨c, ?_⟩
          simp only [hfe0_F3 P.e₃₄ P.e₃₄_F3, h1_bp_f P hP hs P.e₃₄ (by simp), Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hc]
          rfl
        · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (h1_bp P hP hs).2.2
          refine ⟨c, ?_⟩
          simp only [hfe0_F3 P.e₃₄ P.e₃₄_F3, hc, Option.isSome_some, ↓reduceIte]
          rfl }
  -- Helper: unique `F₁`/`F₂` edge at a vertex `v` of `subDegree = 1`, and its color in `g0`!
  have hg0_shrink_F1 : ∀ p ∈ shrinkPairs D, ∀ e₁ ∈ F₁, ∀ e₂ ∈ F₁,
      p.1 ∈ G.ends e₁ → p.2 ∈ G.ends e₂ → g0.fe e₁ ≠ g0.fe e₂ := fun p hp e₁ h1 e₂ h2 hv1 hv2 h => by
    dsimp only [g0] at h; rw [hfe0_F1 e₁ h1, hfe0_F1 e₂ h2] at h
    exact hshrink_F1 p hp ⟨e₁, h1⟩ ⟨e₂, h2⟩ hv1 hv2 (colSide_inj true (Option.some.inj h))
  have hg0_shrink_F2 : ∀ p ∈ shrinkPairs D.swap, ∀ e₁ ∈ F₂, ∀ e₂ ∈ F₂,
      p.1 ∈ G.ends e₁ → p.2 ∈ G.ends e₂ → g0.fe e₁ ≠ g0.fe e₂ := fun p hp e₁ h1 e₂ h2 hv1 hv2 h => by
    dsimp only [g0] at h; rw [hfe0_F2 e₁ h1, hfe0_F2 e₂ h2] at h
    exact hshrink_F2 p hp ⟨e₁, h1⟩ ⟨e₂, h2⟩ hv1 hv2 (colSide_inj false (Option.some.inj h))
  -- Fold Stage 5 over all `D.oddCycles`!
  have fold_s5_oc : ∀ (l : List (BadOddCycle G V₁ π F₃)),
      (∀ C ∈ l, C ∈ D.oddCycles) →
      l.Pairwise (fun C₁ C₂ => ∀ v, v ∈ C₁.vs → v ∉ C₂.vs) →
      ∃ g : GlobalColorState D,
        g.fv = g0.fv ∧
        (∀ e, (∀ C ∈ l, e ∉ C.es) → g.fe e = g0.fe e) ∧
        (∀ C ∈ l, ∀ e ∈ C.es, (g.fe e).isSome) := by
    intro l; induction l with
    | nil => intro _ _; exact ⟨g0, rfl, fun _ _ => rfl, (fun _ h => by cases h)⟩
    | cons C rest ih =>
      intro hsub hpw; rw [List.pairwise_cons] at hpw
      obtain ⟨g1, hfv1, hfe1_out, hfe1_in⟩ := ih (fun C' hC' => hsub C' (List.mem_cons_of_mem _ hC')) hpw.2
      have hC_in := hsub C (List.mem_cons_self ..)
      have hnot_rest : ∀ e ∈ C.es, ∀ C' ∈ rest, e ∉ C'.es := fun e he C' hC' he' => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
        obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp he'
        have hi' : i < C.vs.length := by have := C.len_eq; omega
        have hj' : j < C'.vs.length := by have := C'.len_eq; omega
        have hm : C.vs[i]'hi' ∈ G.ends (C'.es[j]'hj) := heq ▸ (C.ends_ok i hi') ▸ Sym2.mem_mk_left _ _
        rw [C'.ends_ok j hj', Sym2.mem_iff] at hm
        rcases hm with hm | hm <;> exact hpw.1 C' hC' _ (List.getElem_mem hi') (hm ▸ List.getElem_mem _)
      have hC_init : ∀ (k : ℕ) (hk : k < C.es.length),
          if 2 ≤ k ∧ k % 2 = 0 then ∃ c : Fin 3, g1.fe (C.es[k]'hk) = some (colSide C.side c)
          else g1.fe (C.es[k]'hk) = none := fun k hk => by
        by_cases hev : 2 ≤ k ∧ k % 2 = 0
        · simp only [hev]
          rw [hfe1_out _ (hnot_rest _ (List.getElem_mem hk))]
          dsimp only [g0]; rw [hfe0_F3 _ (C.es_in_F3 _ (List.getElem_mem hk))]
          cases hs : C.side
          · have h1n := h1_oc_f C hC_in hs _ (List.getElem_mem hk)
            obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((h2_oc_orig C hC_in hs k hk).mpr hev)
            exact ⟨c, by simp [h1n, hc]; rfl⟩
          · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((h1_oc C hC_in hs k hk).mpr hev)
            exact ⟨c, by simp [hc]; rfl⟩
        · simp only [hev, ↓reduceIte]
          rw [hfe1_out _ (hnot_rest _ (List.getElem_mem hk))]
          dsimp only [g0]; rw [hfe0_F3 _ (C.es_in_F3 _ (List.getElem_mem hk))]
          cases hs : C.side
          · have h1n := h1_oc_f C hC_in hs _ (List.getElem_mem hk)
            have h2n : st2.fe3 (C.es[k]'hk) = none := by
              cases hc : st2.fe3 (C.es[k]'hk) with
              | none => rfl
              | some c => exact absurd ((h2_oc_orig C hC_in hs k hk).mp (by rw [hc]; rfl)) hev
            simp [h1n, h2n]
          · have h1n : st1.fe3 (C.es[k]'hk) = none := by
              cases hc : st1.fe3 (C.es[k]'hk) with
              | none => rfl
              | some c => exact absurd ((h1_oc C hC_in hs k hk).mp (by rw [hc]; rfl)) hev
            have h2n := h2_oc_t C hC_in hs _ (List.getElem_mem hk)
            simp [h1n, h2n]
      have hC_shrink : ∀ e₀ e₂ : E, (if C.side then e₀ ∈ F₂ ∧ e₂ ∈ F₂ else e₀ ∈ F₁ ∧ e₂ ∈ F₁) →
          C.vs[0]'(by have := C.len_ge; omega) ∈ G.ends e₀ →
          C.vs[2]'(by have := C.len_ge; omega) ∈ G.ends e₂ → g1.fe e₀ ≠ g1.fe e₂ := fun e₀ e₂ hF hv0 hv2 => by
        cases hs : C.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hF
        · rw [hfe1_out e₀ (fun C' _ h => Finset.disjoint_left.mp D.disj13 hF.1 (C'.es_in_F3 _ h)),
              hfe1_out e₂ (fun C' _ h => Finset.disjoint_left.mp D.disj13 hF.2 (C'.es_in_F3 _ h))]
          exact hg0_shrink_F1 (C.vs[0]'(by have := C.len_ge; omega), C.vs[2]'(by have := C.len_ge; omega))
            (by simp only [shrinkPairs, List.mem_append, List.mem_filterMap]; left; left; exact ⟨C, hC_in, by simp [hs]⟩)
            e₀ hF.1 e₂ hF.2 hv0 hv2
        · rw [hfe1_out e₀ (fun C' _ h => Finset.disjoint_left.mp D.disj23 hF.1 (C'.es_in_F3 _ h)),
              hfe1_out e₂ (fun C' _ h => Finset.disjoint_left.mp D.disj23 hF.2 (C'.es_in_F3 _ h))]
          exact hg0_shrink_F2 (C.vs[0]'(by have := C.len_ge; omega), C.vs[2]'(by have := C.len_ge; omega))
            (by simp only [shrinkPairs, Lemma5Decomp.swap, List.mem_append, List.mem_filterMap, List.mem_map]; left; left; exact ⟨_, ⟨C, hC_in, rfl⟩, by simp [hs]⟩)
            e₀ hF.1 e₂ hF.2 hv0 hv2
      obtain ⟨g2, hfv2, hfe2_out, hfe2_in⟩ := stage5_oc_one D g1 C hC_in hC_shrink hC_init
      refine ⟨g2, hfv2.trans hfv1, fun e he => by
        rw [hfe2_out e (he C (List.mem_cons_self ..))]
        exact hfe1_out e fun C' hC' => he C' (List.mem_cons_of_mem _ hC'),
        fun C' hC' e he => by
          rcases List.mem_cons.mp hC' with rfl | hC'
          · exact hfe2_in e he
          · rw [hfe2_out e (fun h => hnot_rest e h C' hC' he)]; exact hfe1_in C' hC' e he⟩
  obtain ⟨g_s5a, h5a_fv, h5a_out, h5a_in⟩ := fold_s5_oc D.oddCycles (fun _ h => h) D.oddCycles_nodup
  -- Fold Stage 5 over all `D.badPaths`!
  have fold_s5_bp : ∀ (l : List (BadPath G V₁ π F₁ F₂ F₃)),
      (∀ P ∈ l, P ∈ D.badPaths) →
      l.Pairwise (fun P₁ P₂ => ∀ v, v ∈ [P₁.v₁, P₁.v₂, P₁.v₃, P₁.v₄] → v ∉ [P₂.v₁, P₂.v₂, P₂.v₃, P₂.v₄]) →
      ∃ g : GlobalColorState D,
        g.fv = g0.fv ∧
        (∀ e, (∀ P ∈ l, e ≠ P.e₁₂ ∧ e ≠ P.e₂₃) → g.fe e = g_s5a.fe e) ∧
        (∀ P ∈ l, (g.fe P.e₁₂).isSome ∧ (g.fe P.e₂₃).isSome) := by
    intro l; induction l with
    | nil => intro _ _; exact ⟨g_s5a, h5a_fv, fun _ _ => rfl, (fun _ h => by cases h)⟩
    | cons P rest ih =>
      intro hsub hpw; rw [List.pairwise_cons] at hpw
      obtain ⟨g1, hfv1, hfe1_out, hfe1_in⟩ := ih (fun P' hP' => hsub P' (List.mem_cons_of_mem _ hP')) hpw.2
      have hP_in := hsub P (List.mem_cons_self ..)
      have hdisj_rest : ∀ P' ∈ rest, P.e₁₂ ≠ P'.e₁₂ ∧ P.e₁₂ ≠ P'.e₂₃ ∧ P.e₂₃ ≠ P'.e₁₂ ∧ P.e₂₃ ≠ P'.e₂₃ := fun P' hP' => by
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · have hm : P.v₁ ∈ G.ends P'.e₁₂ := h ▸ P.e₁₂_ends ▸ Sym2.mem_mk_left _ _
          rw [P'.e₁₂_ends, Sym2.mem_iff] at hm; rcases hm with hm | hm <;> exact hpw.1 P' hP' P.v₁ (by simp) (by rw [hm]; simp)
        · have hm : P.v₁ ∈ G.ends P'.e₂₃ := h ▸ P.e₁₂_ends ▸ Sym2.mem_mk_left _ _
          rw [P'.e₂₃_ends, Sym2.mem_iff] at hm; rcases hm with hm | hm <;> exact hpw.1 P' hP' P.v₁ (by simp) (by rw [hm]; simp)
        · have hm : P.v₂ ∈ G.ends P'.e₁₂ := h ▸ P.e₂₃_ends ▸ Sym2.mem_mk_left _ _
          rw [P'.e₁₂_ends, Sym2.mem_iff] at hm; rcases hm with hm | hm <;> exact hpw.1 P' hP' P.v₂ (by simp) (by rw [hm]; simp)
        · have hm : P.v₂ ∈ G.ends P'.e₂₃ := h ▸ P.e₂₃_ends ▸ Sym2.mem_mk_left _ _
          rw [P'.e₂₃_ends, Sym2.mem_iff] at hm; rcases hm with hm | hm <;> exact hpw.1 P' hP' P.v₂ (by simp) (by rw [hm]; simp)
      have hF12_g1 : ∀ e, e ∉ F₃ → g1.fe e = g0.fe e := fun e hn3 => by
        rw [hfe1_out e (fun P' _ => ⟨fun h => hn3 (h ▸ P'.e₁₂_F3), fun h => hn3 (h ▸ P'.e₂₃_F3)⟩)]
        exact h5a_out e fun C _ h => hn3 (C.es_in_F3 e h)
      have hP_shrink : ∀ e₁ e₃ : E, (if P.side then e₁ ∈ F₂ ∧ e₃ ∈ F₂ else e₁ ∈ F₁ ∧ e₃ ∈ F₁) →
          P.v₁ ∈ G.ends e₁ → P.v₃ ∈ G.ends e₃ → g1.fe e₁ ≠ g1.fe e₃ := fun e₁ e₃ hF hv1 hv3 => by
        cases hs : P.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hF
        · rw [hF12_g1 e₁ (fun h3 => Finset.disjoint_left.mp D.disj13 hF.1 h3),
              hF12_g1 e₃ (fun h3 => Finset.disjoint_left.mp D.disj13 hF.2 h3)]
          exact hg0_shrink_F1 (P.v₁, P.v₃) (by simp only [shrinkPairs, List.mem_append, List.mem_filterMap]; left; right; exact ⟨P, hP_in, by simp [hs]⟩)
            e₁ hF.1 e₃ hF.2 hv1 hv3
        · rw [hF12_g1 e₁ (fun h3 => Finset.disjoint_left.mp D.disj23 hF.1 h3),
              hF12_g1 e₃ (fun h3 => Finset.disjoint_left.mp D.disj23 hF.2 h3)]
          exact hg0_shrink_F2 (P.v₁, P.v₃) (by simp only [shrinkPairs, Lemma5Decomp.swap, List.mem_append, List.mem_filterMap, List.mem_map]; left; right; exact ⟨_, ⟨P, hP_in, rfl⟩, by simp [hs]⟩)
            e₁ hF.1 e₃ hF.2 hv1 hv3
      obtain ⟨g2, hfv2, hfe2_out, h12_s, h23_s⟩ := stage5_bp_one D g1 P hP_in hP_shrink
      refine ⟨g2, hfv2.trans hfv1, fun e he => by
        rw [hfe2_out e (he P (List.mem_cons_self ..)).1 (he P (List.mem_cons_self ..)).2]
        exact hfe1_out e fun P' hP' => he P' (List.mem_cons_of_mem _ hP'),
        fun P' hP' => by
          rcases List.mem_cons.mp hP' with rfl | hP'
          · exact ⟨h12_s, h23_s⟩
          · rw [hfe2_out P'.e₁₂ (hdisj_rest P' hP').1.symm (hdisj_rest P' hP').2.2.1.symm,
                hfe2_out P'.e₂₃ (hdisj_rest P' hP').2.1.symm (hdisj_rest P' hP').2.2.2.symm]
            exact hfe1_in P' hP'⟩
  obtain ⟨g_s5, h5_fv, h5_out, h5_bp_in⟩ := fold_s5_bp D.badPaths (fun _ h => h) D.badPaths_nodup
  have h5_F12 : ∀ e, e ∉ F₃ → g_s5.fe e = g0.fe e := fun e hn3 => by
    rw [h5_out e (fun P _ => ⟨fun h => hn3 (h ▸ P.e₁₂_F3), fun h => hn3 (h ▸ P.e₂₃_F3)⟩)]
    exact h5a_out e fun C _ h => hn3 (C.es_in_F3 e h)
  have h5_oc_in : ∀ C ∈ D.oddCycles, ∀ e ∈ C.es, (g_s5.fe e).isSome := fun C hC e he => by
    rw [h5_out e (fun P hP => ⟨fun h => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      have hi' : i < C.vs.length := by have := C.len_eq; omega
      have hm : C.vs[i]'hi' ∈ G.ends P.e₁₂ := h ▸ (C.ends_ok i hi') ▸ Sym2.mem_mk_left _ _
      rw [P.e₁₂_ends, Sym2.mem_iff] at hm; rcases hm with hm | hm <;> exact D.disj_odd_path C hC P hP _ (List.getElem_mem hi') (by rw [hm]; simp),
      fun h => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      have hi' : i < C.vs.length := by have := C.len_eq; omega
      have hm : C.vs[i]'hi' ∈ G.ends P.e₂₃ := h ▸ (C.ends_ok i hi') ▸ Sym2.mem_mk_left _ _
      rw [P.e₂₃_ends, Sym2.mem_iff] at hm; rcases hm with hm | hm <;> exact D.disj_odd_path C hC P hP _ (List.getElem_mem hi') (by rw [hm]; simp)⟩)]
    exact h5a_in C hC e he
  have fold_s6 : ∀ (l : List (SpecialFourCycle G V₁ π F₁ F₂ F₃)),
      (∀ Q ∈ l, Q ∈ D.fourCycles) →
      l.Pairwise (fun Q₁ Q₂ => ∀ v, v ∈ [Q₁.v₁, Q₁.v₂, Q₁.v₃, Q₁.v₄] → v ∉ [Q₂.v₁, Q₂.v₂, Q₂.v₃, Q₂.v₄]) →
      ∃ g : GlobalColorState D,
        (∀ v, (∀ Q ∈ l, v ∉ [Q.v₁, Q.v₂, Q.v₃, Q.v₄]) → g.fv v = g_s5.fv v) ∧
        (∀ Q ∈ l, ∀ v ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄], (g.fv v).isSome) ∧
        (∀ e, (∀ Q ∈ l, e ∉ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁]) →
          (∀ Q ∈ l, e ∉ [Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄]) → g.fe e = g_s5.fe e) ∧
        (∀ Q ∈ l, ∀ e ∈ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁], (g.fe e).isSome) ∧
        (∀ Q ∈ D.fourCycles, Q ∉ l → ∀ v ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄],
          ∀ e : E, (if Q.side then e ∈ F₂ else e ∈ F₁) → v ∈ G.ends e → g.fe e = g0.fe e) ∧
        (∀ e ∈ F₁ ∪ F₂, (g.fe e).isSome) ∧
        (∀ C ∈ D.oddCycles, ∀ e ∈ C.es, (g.fe e).isSome) ∧
        (∀ P ∈ D.badPaths, ∀ e ∈ [P.e₁₂, P.e₂₃, P.e₃₄], (g.fe e).isSome) := by
    intro l; induction l with
    | nil =>
      intro _ _
      refine ⟨g_s5, fun _ _ => rfl, (fun _ h => by cases h), fun _ _ _ => rfl, (fun _ h => by cases h),
        fun Q _ _ _ _ e heF _ => h5_F12 e (by
          cases hs : Q.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at heF
          · exact fun h3 => Finset.disjoint_left.mp D.disj13 heF h3
          · exact fun h3 => Finset.disjoint_left.mp D.disj23 heF h3),
        (fun e he => by
          rcases Finset.mem_union.mp he with h1 | h2
          · obtain ⟨c, hc⟩ := g_s5.fe_F1_pal e h1; rw [hc]; rfl
          · obtain ⟨c, hc⟩ := g_s5.fe_F2_pal e h2; rw [hc]; rfl),
        h5_oc_in, (fun P hP e he => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · exact (h5_bp_in P hP).1
          · exact (h5_bp_in P hP).2
          · obtain ⟨c, hc⟩ := g_s5.fe_badPath_e34_pal P hP; rw [hc]; rfl)⟩
    | cons Q rest ih =>
      intro hsub hpw; rw [List.pairwise_cons] at hpw
      have hQ_in := hsub Q (List.mem_cons_self ..)
      have hQ_not_rest : Q ∉ rest := fun h => hpw.1 Q h Q.v₁ (by simp) (by simp)
      obtain ⟨g1, hfv1_out, hfv1_in, hfe1_out, hfe1_fc, hfe1_opp, hfe1_12, hfe1_oc, hfe1_bp⟩ :=
        ih (fun Q' hQ' => hsub Q' (List.mem_cons_of_mem _ hQ')) hpw.2
      have hQ_shrink : ∀ (u w : V), ((u = Q.v₁ ∧ w = Q.v₃) ∨ (u = Q.v₂ ∧ w = Q.v₄)) →
          ∀ eu ew : E, (if Q.side then eu ∈ F₂ else eu ∈ F₁) →
          (if Q.side then ew ∈ F₂ else ew ∈ F₁) →
          u ∈ G.ends eu → w ∈ G.ends ew → g1.fe eu ≠ g1.fe ew := fun u w hpair eu ew heu hew huv hwv => by
        have huQ : u ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄] := by rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
        have hwQ : w ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄] := by rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
        rw [hfe1_opp Q hQ_in hQ_not_rest u huQ eu heu huv, hfe1_opp Q hQ_in hQ_not_rest w hwQ ew hew hwv]
        cases hs : Q.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at heu hew
        · exact hg0_shrink_F1 (u, w) (by
            simp only [shrinkPairs, List.mem_append, List.mem_flatMap]
            right; exact ⟨Q, hQ_in, by simp only [hs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩)
            eu heu ew hew huv hwv
        · exact hg0_shrink_F2 (u, w) (by
            simp only [shrinkPairs, Lemma5Decomp.swap, List.mem_append, List.mem_flatMap, List.mem_map]
            right; exact ⟨_, ⟨Q, hQ_in, rfl⟩, by simp only [hs, Bool.not_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩)
            eu heu ew hew huv hwv
      obtain ⟨g2, hfv2_out, hfv2_in, hfe2_out, hfe2_fc, hfe2_ext_deg⟩ :=
        stage6_one D g1 Q hQ_in hQ_shrink
      -- Helper: any edge `e ∈ F₃` not in `Q` is not in the 8 updated edges of `Q`!
      have hnot8_of_F3 : ∀ e ∈ F₃, e ∉ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁] →
          e ∉ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁, Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄] := fun e he3 hn4 hm => by
        have h' := Q.ext_in_Fi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm hn4
        rcases hm with h | h | h | h | h | h | h | h
        · exact hn4 (Or.inl h)
        · exact hn4 (Or.inr (Or.inl h))
        · exact hn4 (Or.inr (Or.inr (Or.inl h)))
        · exact hn4 (Or.inr (Or.inr (Or.inr h)))
        · cases hs : Q.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h' <;>
            [exact Finset.disjoint_left.mp D.disj23 h'.1 (h ▸ he3); exact Finset.disjoint_left.mp D.disj13 h'.1 (h ▸ he3)]
        · cases hs : Q.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h' <;>
            [exact Finset.disjoint_left.mp D.disj23 h'.2.1 (h ▸ he3); exact Finset.disjoint_left.mp D.disj13 h'.2.1 (h ▸ he3)]
        · cases hs : Q.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h' <;>
            [exact Finset.disjoint_left.mp D.disj23 h'.2.2.1 (h ▸ he3); exact Finset.disjoint_left.mp D.disj13 h'.2.2.1 (h ▸ he3)]
        · cases hs : Q.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h' <;>
            [exact Finset.disjoint_left.mp D.disj23 h'.2.2.2 (h ▸ he3); exact Finset.disjoint_left.mp D.disj13 h'.2.2.2 (h ▸ he3)]
      refine ⟨g2,
        fun v hv => (hfv2_out v (hv Q (List.mem_cons_self ..))).trans (hfv1_out v fun Q' hQ' => hv Q' (List.mem_cons_of_mem _ hQ')),
        fun Q' hQ' v hv => by
          rcases List.mem_cons.mp hQ' with rfl | hQ'
          · exact hfv2_in v hv
          · rw [hfv2_out v (fun hvQ => hpw.1 Q' hQ' v hvQ hv)]; exact hfv1_in Q' hQ' v hv,
        fun e h1 h2 => by
          rw [hfe2_out e (by
            have ha := h1 Q (List.mem_cons_self ..); have hb := h2 Q (List.mem_cons_self ..)
            intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hm
            rcases hm with h | h | h | h | h | h | h | h
            · exact ha (Or.inl h)
            · exact ha (Or.inr (Or.inl h))
            · exact ha (Or.inr (Or.inr (Or.inl h)))
            · exact ha (Or.inr (Or.inr (Or.inr h)))
            · exact hb (Or.inl h)
            · exact hb (Or.inr (Or.inl h))
            · exact hb (Or.inr (Or.inr (Or.inl h)))
            · exact hb (Or.inr (Or.inr (Or.inr h))))]
          exact hfe1_out e (fun Q' hQ' => h1 Q' (List.mem_cons_of_mem _ hQ')) (fun Q' hQ' => h2 Q' (List.mem_cons_of_mem _ hQ')),
        fun Q' hQ' e he => by
          rcases List.mem_cons.mp hQ' with rfl | hQ'
          · exact hfe2_fc e he
          · have heF3 : e ∈ F₃ := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl | rfl | rfl; exact Q'.es_F3.1; exact Q'.es_F3.2.1; exact Q'.es_F3.2.2.1; exact Q'.es_F3.2.2.2
            have hn4 : e ∉ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁] := fun h => by
              have hve : ∃ v ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄], v ∈ G.ends e := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                rcases h with rfl | rfl | rfl | rfl
                · exact ⟨Q.v₁, by simp, Q.e₁₂_ends ▸ Sym2.mem_mk_left _ _⟩
                · exact ⟨Q.v₂, by simp, Q.e₂₃_ends ▸ Sym2.mem_mk_left _ _⟩
                · exact ⟨Q.v₃, by simp, Q.e₃₄_ends ▸ Sym2.mem_mk_left _ _⟩
                · exact ⟨Q.v₄, by simp, Q.e₄₁_ends ▸ Sym2.mem_mk_left _ _⟩
              obtain ⟨v, hvQ, hve⟩ := hve
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl | rfl | rfl
              · rw [Q'.e₁₂_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact hpw.1 Q' hQ' _ hvQ (by simp)
              · rw [Q'.e₂₃_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact hpw.1 Q' hQ' _ hvQ (by simp)
              · rw [Q'.e₃₄_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact hpw.1 Q' hQ' _ hvQ (by simp)
              · rw [Q'.e₄₁_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact hpw.1 Q' hQ' _ hvQ (by simp)
            rw [hfe2_out e (hnot8_of_F3 e heF3 hn4)]; exact hfe1_fc Q' hQ' e he,
        fun Q' hQ' hnot_l v hvQ' e heF hve => by
          have hne_QQ' : Q ≠ Q' := fun h => hnot_l (h ▸ List.mem_cons_self ..)
          have hnot_rest : Q' ∉ rest := fun h => hnot_l (List.mem_cons_of_mem _ h)
          have hn8 : e ∉ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁, Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄] := by
            intro hm
            have hnF3 : e ∉ F₃ := by
              cases hs : Q'.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at heF
              · exact fun h3 => Finset.disjoint_left.mp D.disj13 heF h3
              · exact fun h3 => Finset.disjoint_left.mp D.disj23 heF h3
            have he_ext : e ∈ [Q.ex₁, Q.ex₃, Q.ey₂, Q.ey₄] := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
              rcases hm with rfl | rfl | rfl | rfl | h
              · exact absurd Q.es_F3.1 hnF3
              · exact absurd Q.es_F3.2.1 hnF3
              · exact absurd Q.es_F3.2.2.1 hnF3
              · exact absurd Q.es_F3.2.2.2 hnF3
              · exact h
            -- Either `v ∈ Q` (contradicting vertex-disjointness of `Q` and `Q'`!) or `deg_{F_same}(v) = 2` (contradicting `fourCycle_deg1 Q'`!)
            rcases hfe2_ext_deg e he_ext v hve with hvQ | hdeg2
            · have hsym : ∀ {l' : List (SpecialFourCycle G V₁ π F₁ F₂ F₃)},
                  l'.Pairwise (fun A B => ∀ w, w ∈ [A.v₁, A.v₂, A.v₃, A.v₄] → w ∉ [B.v₁, B.v₂, B.v₃, B.v₄]) →
                  ∀ A ∈ l', ∀ B ∈ l', A ≠ B → ∀ w, w ∈ [A.v₁, A.v₂, A.v₃, A.v₄] → w ∉ [B.v₁, B.v₂, B.v₃, B.v₄] := by
                intro l' hpw'; induction l' with
                | nil => simp
                | cons a t ih =>
                  rw [List.pairwise_cons] at hpw'; intro A hA B hB hne w hwA hwB
                  rcases List.mem_cons.mp hA with rfl | hA' <;> rcases List.mem_cons.mp hB with rfl | hB'
                  · exact hne rfl
                  · exact hpw'.1 B hB' w hwA hwB
                  · exact hpw'.1 A hA' w hwB hwA
                  · exact ih hpw'.2 A hA' B hB' hne w hwA hwB
              exact hsym D.fourCycles_nodup Q hQ_in Q' hQ' hne_QQ' v hvQ hvQ'
            · have hd1 := D.fourCycle_deg1 Q' hQ' v hvQ'
              cases hs : Q.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hdeg2 <;> omega
          rw [hfe2_out e hn8]; exact hfe1_opp Q' hQ' hnot_rest v hvQ' e heF hve,
        fun e he => by
          rcases Finset.mem_union.mp he with h1 | h2
          · obtain ⟨c, hc⟩ := g2.fe_F1_pal e h1; rw [hc]; rfl
          · obtain ⟨c, hc⟩ := g2.fe_F2_pal e h2; rw [hc]; rfl,
        fun C hC e he => by
          have hn4 : e ∉ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁] := fun h => by
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
            have hi' : i < C.vs.length := by have := C.len_eq; omega
            have hm : C.vs[i]'hi' ∈ G.ends (C.es[i]'hi) := (C.ends_ok i hi') ▸ Sym2.mem_mk_left _ _
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with h | h | h | h <;> rw [h] at hm
            · rw [Q.e₁₂_ends, Sym2.mem_iff] at hm; rcases hm with hm | hm <;> exact D.disj_odd_four C hC Q hQ_in _ (List.getElem_mem hi') (by rw [hm]; simp)
            · rw [Q.e₂₃_ends, Sym2.mem_iff] at hm; rcases hm with hm | hm <;> exact D.disj_odd_four C hC Q hQ_in _ (List.getElem_mem hi') (by rw [hm]; simp)
            · rw [Q.e₃₄_ends, Sym2.mem_iff] at hm; rcases hm with hm | hm <;> exact D.disj_odd_four C hC Q hQ_in _ (List.getElem_mem hi') (by rw [hm]; simp)
            · rw [Q.e₄₁_ends, Sym2.mem_iff] at hm; rcases hm with hm | hm <;> exact D.disj_odd_four C hC Q hQ_in _ (List.getElem_mem hi') (by rw [hm]; simp)
          rw [hfe2_out e (hnot8_of_F3 e (C.es_in_F3 e he) hn4)]; exact hfe1_oc C hC e he,
        fun P hP e he => by
          have heF3 : e ∈ F₃ := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl; exact P.e₁₂_F3; exact P.e₂₃_F3; exact P.e₃₄_F3
          have hn4 : e ∉ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁] := fun h => by
            have hve : ∃ v ∈ [P.v₁, P.v₂, P.v₃, P.v₄], v ∈ G.ends e := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl | rfl
              · exact ⟨P.v₁, by simp, P.e₁₂_ends ▸ Sym2.mem_mk_left _ _⟩
              · exact ⟨P.v₂, by simp, P.e₂₃_ends ▸ Sym2.mem_mk_left _ _⟩
              · exact ⟨P.v₃, by simp, P.e₃₄_ends ▸ Sym2.mem_mk_left _ _⟩
            obtain ⟨v, hvP, hve⟩ := hve
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl | rfl | rfl
            · rw [Q.e₁₂_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact D.disj_path_four P hP Q hQ_in _ hvP (by simp)
            · rw [Q.e₂₃_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact D.disj_path_four P hP Q hQ_in _ hvP (by simp)
            · rw [Q.e₃₄_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact D.disj_path_four P hP Q hQ_in _ hvP (by simp)
            · rw [Q.e₄₁_ends, Sym2.mem_iff] at hve; rcases hve with rfl | rfl <;> exact D.disj_path_four P hP Q hQ_in _ hvP (by simp)
          rw [hfe2_out e (hnot8_of_F3 e heF3 hn4)]; exact hfe1_bp P hP e he⟩
  obtain ⟨g_fin, hfin_fv_out, hfin_fv_in, _, hfin_fc, _, hfin_12, hfin_oc, hfin_bp⟩ :=
    fold_s6 D.fourCycles (fun _ h => h) D.fourCycles_nodup
  -- =========================================================================
  -- STAGE 1 + FINAL TOTAL 7-COLORING ASSEMBLY!
  -- =========================================================================
  have hall_v : ∀ v : V, (g_fin.fv v).isSome := fun v => by
    by_cases hQ : ∃ Q ∈ D.fourCycles, v ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄]
    · obtain ⟨Q, hQ, hvQ⟩ := hQ; exact hfin_fv_in Q hQ v hvQ
    · push Not at hQ
      rw [hfin_fv_out v hQ, h5_fv]; dsimp only [g0, fv0]
      by_cases hv1 : v ∈ V₁
      · simp only [hv1, ↓reduceIte, Option.isSome_map]
        exact (h1_fv v).mpr ⟨hv1, fun ⟨Q, hQm, _, hvQ⟩ => hQ Q hQm hvQ⟩
      · simp only [hv1, ↓reduceIte, Option.isSome_map]
        exact (h2_fv_orig v).mpr ⟨hv1, fun ⟨Q, hQm, _, hvQ⟩ => hQ Q hQm hvQ⟩
  have hall_e : ∀ e : E, e ∉ π → (g_fin.fe e).isSome := fun e hnpi => by
    rcases edge_part_decomp D e with hpi | h1 | h2 | h3
    · exact absurd hpi hnpi
    · exact hfin_12 e (Finset.mem_union_left _ h1)
    · exact hfin_12 e (Finset.mem_union_right _ h2)
    · rcases (D.F3_edges_cover e).mp h3 with ⟨C, hC, heC⟩ | ⟨P, hP, heP⟩ | ⟨Q, hQ, heQ⟩
      · exact hfin_oc C hC e heC
      · exact hfin_bp P hP e heP
      · exact hfin_fc Q hQ e heQ
  let lift6 (c : Fin 6) : Fin 7 := ⟨c.val, by omega⟩
  have hlift6_inj : Function.Injective lift6 := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [lift6] at this; omega)
  have hlift6_ne6 : ∀ c : Fin 6, lift6 c ≠ (6 : Fin 7) := fun c h => by
    have := congrArg Fin.val h; dsimp [lift6] at this; omega
  let FV : V → Fin 7 := fun v => lift6 ((g_fin.fv v).get (hall_v v))
  let FE : E → Fin 7 := fun e => if h : e ∈ π then 6 else lift6 ((g_fin.fe e).get (hall_e e h))
  refine ⟨FV, FE, ?_, ?_, ?_⟩
  · -- Adjacent vertices have distinct colors
    intro e u v he
    exact fun h => g_fin.fv_proper e u v he _ _ (Option.some_get (hall_v u)).symm (Option.some_get (hall_v v)).symm (hlift6_inj h)
  · -- Adjacent distinct edges have distinct colors
    intro e₁ e₂ hne ⟨v, hv1, hv2⟩
    dsimp only [FE]
    by_cases h1 : e₁ ∈ π <;> by_cases h2 : e₂ ∈ π <;> simp only [h1, h2, ↓reduceDIte]
    · exfalso
      have hpm : (π.filter fun e => v ∈ G.ends e).card = 1 := by have h := D.opt.pm v; convert h
      exact hne (Finset.card_le_one.mp hpm.le e₁ (Finset.mem_filter.mpr ⟨h1, hv1⟩) e₂ (Finset.mem_filter.mpr ⟨h2, hv2⟩))
    · exact (hlift6_ne6 _).symm
    · exact hlift6_ne6 _
    · exact fun h => g_fin.fe_proper e₁ e₂ hne ⟨v, hv1, hv2⟩ _ _
        (Option.some_get (hall_e e₁ h1)).symm (Option.some_get (hall_e e₂ h2)).symm (hlift6_inj h)
  · -- Vertex and incident edge have distinct colors
    intro v e hv
    dsimp only [FV, FE]
    by_cases h : e ∈ π <;> simp only [h, ↓reduceDIte]
    · exact hlift6_ne6 _
    · exact fun heq => g_fin.fv_fe_compat v e _ _ hv
        (Option.some_get (hall_v v)).symm (Option.some_get (hall_e e h)).symm (hlift6_inj heq)

end FiveRegularColoring

end Multigraph
