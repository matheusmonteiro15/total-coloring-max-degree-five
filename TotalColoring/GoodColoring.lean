module

public import TotalColoring.Defs
public import TotalColoring.SmallDegree
public import TotalColoring.Eulerian

/-!
# `[W₁, W₂]`-Paths, `(G, W₁)`-Good Partial Colorings, and Kostochka's Lemma 3

We formalize Kostochka's (1996) key edge-coloring extension lemma (Lemma 3, pp. 201–203):

- `Multigraph.IsCutPath`: a `[W₁, W₁ᶜ]`-path `P = (x₀, x₁, ..., x_r)` of even length `r ≥ 4`
  with `V(P) ∩ W₁ᶜ = {x₂, x₄, ..., x_{r-2}}`.
- `Multigraph.IsGoodPartialColoring`: a proper partial `3`-coloring `fv : V → Option (Fin 3)`
  supported on `W₁` such that every `[W₁, W₁ᶜ]`-path has either (a) an uncolored vertex in
  `V(P) ∩ W₁`, (b) `fv x₀ ≠ fv x_r`, or (c) `fv x₀ ∈ {fv x₃, fv x₅, ..., fv x_{r-3}}`.
- `Multigraph.lemma3_good_coloring`: Given any finite loopless multigraph `G` with `Δ(G) ≤ 2`,
  a vertex set `W₁` with `Δ(G(W₁)) ≤ 1`, and a `(G, W₁)`-good partial `3`-coloring `fv`,
  there exists a proper `3`-edge-coloring `fe : E → Fin 3` compatible with `fv`.
-/

@[expose] public section

namespace Multigraph

section GoodColoringDefs

variable {V E : Type*} (G : Multigraph V E)

/-- A `[W₁, W₁ᶜ]`-path in `G` is a list of `r + 1` distinct vertices `[x₀, x₁, ..., x_r]`
with `r ≥ 4` even, consecutive vertices adjacent in `G`, and `x_j ∉ W₁ ↔ j ∈ {2, 4, ..., r - 2}`
(equivalently, `x₀, x_r ∈ W₁`, every odd index is in `W₁`, and every nonzero even index `< r`
is outside `W₁`). -/
structure IsCutPath (W₁ : Set V) (xs : List V) : Prop where
  nodup : xs.Nodup
  len_ge : 5 ≤ xs.length
  len_odd : xs.length % 2 = 1
  adj : ∀ (i : ℕ) (hi : i + 1 < xs.length), G.Adj xs[i] xs[i + 1]
  mem_iff : ∀ (i : ℕ) (hi : i < xs.length),
    xs[i] ∉ W₁ ↔ (0 < i ∧ i + 1 < xs.length ∧ i % 2 = 0)

/-- A partial `3`-coloring `fv : V → Option (Fin 3)` is `(G, W₁)`-good if:
1. Only vertices in `W₁` are colored (`fv v ≠ none → v ∈ W₁`).
2. Adjacent colored vertices receive distinct colors.
3. Every `[W₁, W₁ᶜ]`-path `xs = [x₀, ..., x_r]` satisfies at least one of:
   (a) some vertex `x_j ∈ W₁` on `xs` is uncolored (`fv x_j = none`);
   (b) `fv x₀ ≠ fv x_r`;
   (c) `fv x₀ = fv x_j` for some odd `j` with `3 ≤ j ≤ r - 3`. -/
structure IsGoodPartialColoring (W₁ : Set V) (fv : V → Option (Fin 3)) : Prop where
  supp : ∀ v c, fv v = some c → v ∈ W₁
  proper : ∀ e u v, G.ends e = s(u, v) → ∀ c₁ c₂, fv u = some c₁ → fv v = some c₂ → c₁ ≠ c₂
  cut_path : ∀ (xs : List V) (hxs : G.IsCutPath W₁ xs),
    (∃ v ∈ xs, v ∈ W₁ ∧ fv v = none) ∨
    (∀ c₀ cr, fv (xs[0]'(by have := hxs.len_ge; omega)) = some c₀ →
      fv (xs[xs.length - 1]'(by have := hxs.len_ge; omega)) = some cr →
      c₀ ≠ cr ∨ ∃ (j : ℕ) (hj : j < xs.length), 3 ≤ j ∧ j + 3 ≤ xs.length - 1 ∧ j % 2 = 1 ∧
        fv xs[j] = some c₀)

/-- Proper `3`-edge-coloring of `G` compatible with a partial vertex coloring `fv`. -/
def IsCompatibleEdgeColoring (fv : V → Option (Fin 3)) (fe : E → Fin 3) : Prop :=
  (∀ e₁ e₂ : E, e₁ ≠ e₂ → (∃ v : V, v ∈ G.ends e₁ ∧ v ∈ G.ends e₂) → fe e₁ ≠ fe e₂) ∧
  (∀ (v : V) (e : E), v ∈ G.ends e → ∀ c : Fin 3, fv v = some c → fe e ≠ c)

end GoodColoringDefs

section GoodColoringHelpers

private def thirdFin3 (a b : Fin 3) : Fin 3 :=
  if (0 : Fin 3) ≠ a ∧ (0 : Fin 3) ≠ b then 0
  else if (1 : Fin 3) ≠ a ∧ (1 : Fin 3) ≠ b then 1
  else 2

private lemma thirdFin3_ne (a b : Fin 3) : thirdFin3 a b ≠ a ∧ thirdFin3 a b ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma fin3_eq_of_ne_of_ne {x a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : x ≠ a) (hxb : x ≠ b) : x = c := by
  fin_cases x <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private lemma exists_fin3_avoiding (s : Finset (Fin 3)) (hs : s.card ≤ 2) :
    ∃ c : Fin 3, c ∉ s := by
  have hlt : s.card < (Finset.univ : Finset (Fin 3)).card := by simp; omega
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨c, hc⟩

/-- Deleting edges preserves `(G, W₁)`-goodness of a partial vertex coloring. -/
lemma IsGoodPartialColoring.restrictEdges {V E : Type*} {G : Multigraph V E}
    {W₁ : Set V} {fv : V → Option (Fin 3)}
    (h : G.IsGoodPartialColoring W₁ fv) (F : Finset E) :
    (G.restrictEdges F).IsGoodPartialColoring W₁ fv := by
  refine ⟨h.supp, fun e u v he => h.proper e.1 u v he, fun xs hxs => ?_⟩
  exact h.cut_path xs ⟨hxs.nodup, hxs.len_ge, hxs.len_odd,
    fun i hi => let ⟨e, he⟩ := hxs.adj i hi; ⟨e.1, he⟩, hxs.mem_iff⟩

/-- Helper to restrict `G` to a `Finset E` edge subset. -/
private def restrictFinset {V E : Type*} (G : Multigraph V E) (F : Finset E) :
    Multigraph V {e : E // e ∈ F} where
  ends e := G.ends e.1

private lemma restrictFinset_isLoopless {V E : Type*} {G : Multigraph V E}
    (hloop : G.IsLoopless) (F : Finset E) : (G.restrictFinset F).IsLoopless :=
  fun e => hloop e.1

private lemma nodup_getElem_ne {α : Type*} {L : List α} (h : L.Nodup) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (hij : i ≠ j) : L[i] ≠ L[j] :=
  fun heq => hij (congrArg Fin.val (List.nodup_iff_injective_getElem.mp h (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))

/-- A forcing chain starting from an edge `(x₀, x₁)` with `x₀, x₁ ∈ W₁'` (`fv x₀ = some c₀`,
`fv x₁ = some c₁`), alternating `x₂ ∉ W₁, x₃ ∈ W₁' (fv ≠ c₀), ..., x_{2k} ∉ W₁`. -/
private structure IsForcingChain {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : Multigraph V E) (W₁ : Set V) (fv : V → Option (Fin 3)) (F : Finset E)
    (c₀ c₁ : Fin 3) (vs : List V) (es : List E) : Prop where
  len_eq : vs.length = es.length + 1
  es_len_ge : 2 ≤ es.length
  es_len_even : es.length % 2 = 0
  vs_nodup : vs.Nodup
  es_nodup : es.Nodup
  es_mem : ∀ e ∈ es, e ∈ F
  ends_ok : ∀ (i : ℕ) (hi : i < es.length),
    G.ends es[i] = s(vs[i]'(by omega), vs[i + 1]'(by omega))
  v0_col : fv (vs[0]'(by omega)) = some c₀
  v1_col : fv (vs[1]'(by omega)) = some c₁
  even_out : ∀ (i : ℕ) (hi : i < vs.length), 0 < i → i % 2 = 0 → vs[i] ∉ W₁
  odd_in : ∀ (i : ℕ) (hi : i < vs.length), i % 2 = 1 → ∃ c, fv vs[i] = some c ∧ c ≠ c₀

/-- In ANY compatible edge coloring `fe` of `F'` containing all edges of a forcing chain,
every odd-indexed edge `es[2j - 1]` is forced to have color `c₀`, and `es[0]` has `thirdFin3 c₀ c₁`. -/
private lemma forcingChain_colors {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : Multigraph V E} {W₁ : Set V} {fv : V → Option (Fin 3)} {F : Finset E}
    {c₀ c₁ : Fin 3} (hc01 : c₀ ≠ c₁) {vs : List V} {es : List E}
    (hc : IsForcingChain G W₁ fv F c₀ c₁ vs es)
    {F' : Finset E} (hsub : ∀ e ∈ es, e ∈ F')
    {fe : {e : E // e ∈ F'} → Fin 3}
    (hfe : (G.restrictFinset F').IsCompatibleEdgeColoring fv fe) :
    fe ⟨es[0]'(by have := hc.es_len_ge; omega), hsub _ (List.getElem_mem _)⟩ = thirdFin3 c₀ c₁ ∧
    ∀ (j : ℕ) (hj : 2 * j + 1 < es.length),
      fe ⟨es[2 * j + 1], hsub _ (List.getElem_mem _)⟩ = c₀ := by
  have hc02 : c₀ ≠ thirdFin3 c₀ c₁ := (thirdFin3_ne c₀ c₁).1.symm
  have hc12 : c₁ ≠ thirdFin3 c₀ c₁ := (thirdFin3_ne c₀ c₁).2.symm
  have he0_eq : fe ⟨es[0]'(by have := hc.es_len_ge; omega), hsub _ (List.getElem_mem _)⟩ =
      thirdFin3 c₀ c₁ := by
    have he0_ends := hc.ends_ok 0 (by have := hc.es_len_ge; omega)
    have hne0 : fe ⟨es[0]'(by have := hc.es_len_ge; omega), hsub _ (List.getElem_mem _)⟩ ≠ c₀ :=
      hfe.2 (vs[0]'(by have := hc.len_eq; have := hc.es_len_ge; omega)) _
        (he0_ends ▸ Sym2.mem_mk_left _ _) c₀ hc.v0_col
    have hne1 : fe ⟨es[0]'(by have := hc.es_len_ge; omega), hsub _ (List.getElem_mem _)⟩ ≠ c₁ :=
      hfe.2 (vs[1]'(by have := hc.len_eq; have := hc.es_len_ge; omega)) _
        (he0_ends ▸ Sym2.mem_mk_right _ _) c₁ hc.v1_col
    exact fin3_eq_of_ne_of_ne hc01 hc02 hc12 hne0 hne1
  refine ⟨he0_eq, ?_⟩
  intro j
  induction j with
  | zero =>
    intro hj
    have he0_ends := hc.ends_ok 0 (by omega)
    have he1_ends := hc.ends_ok 1 hj
    have hne_e : (⟨es[1], hsub _ (List.getElem_mem _)⟩ : {e : E // e ∈ F'}) ≠
        ⟨es[0]'(by omega), hsub _ (List.getElem_mem _)⟩ := fun h =>
      nodup_getElem_ne hc.es_nodup hj (by omega) (by omega) (congrArg Subtype.val h)
    have hne_c2 : fe ⟨es[1], hsub _ (List.getElem_mem _)⟩ ≠ thirdFin3 c₀ c₁ := by
      rw [← he0_eq]
      exact hfe.1 _ _ hne_e ⟨vs[1]'(by have := hc.len_eq; omega),
        he1_ends ▸ Sym2.mem_mk_left _ _, he0_ends ▸ Sym2.mem_mk_right _ _⟩
    have hne_c1 : fe ⟨es[1], hsub _ (List.getElem_mem _)⟩ ≠ c₁ :=
      hfe.2 (vs[1]'(by have := hc.len_eq; omega)) _ (he1_ends ▸ Sym2.mem_mk_left _ _) c₁ hc.v1_col
    exact fin3_eq_of_ne_of_ne hc12 hc01.symm hc02.symm hne_c1 hne_c2
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    obtain ⟨cy, hcy_col, hcy_ne0⟩ :=
      hc.odd_in (2 * j + 3) (by have := hc.len_eq; omega) (by omega)
    have h_e2j1_ends := hc.ends_ok (2 * j + 1) (by omega)
    have h_e2j2_ends := hc.ends_ok (2 * j + 2) (by omega)
    have h_e2j3_ends := hc.ends_ok (2 * j + 3) hj
    have hne_12 : (⟨es[2 * j + 2]'(by omega), hsub _ (List.getElem_mem _)⟩ : {e : E // e ∈ F'}) ≠
        ⟨es[2 * j + 1]'(by omega), hsub _ (List.getElem_mem _)⟩ := fun h =>
      nodup_getElem_ne hc.es_nodup (by omega) (by omega) (by omega) (congrArg Subtype.val h)
    have hne_23 : (⟨es[2 * j + 3], hsub _ (List.getElem_mem _)⟩ : {e : E // e ∈ F'}) ≠
        ⟨es[2 * j + 2]'(by omega), hsub _ (List.getElem_mem _)⟩ := fun h =>
      nodup_getElem_ne hc.es_nodup hj (by omega) (by omega) (congrArg Subtype.val h)
    let c3 := thirdFin3 c₀ cy
    have hc03 : c₀ ≠ c3 := (thirdFin3_ne c₀ cy).1.symm
    have hcy3 : cy ≠ c3 := (thirdFin3_ne c₀ cy).2.symm
    have h2_ne0 : fe ⟨es[2 * j + 2]'(by omega), hsub _ (List.getElem_mem _)⟩ ≠ c₀ := by
      have hne := hfe.1 _ _ hne_12 ⟨vs[2 * j + 2]'(by have := hc.len_eq; omega),
        h_e2j2_ends ▸ Sym2.mem_mk_left _ _, h_e2j1_ends ▸ Sym2.mem_mk_right _ _⟩
      rwa [hprev] at hne
    have h2_ney : fe ⟨es[2 * j + 2]'(by omega), hsub _ (List.getElem_mem _)⟩ ≠ cy :=
      hfe.2 (vs[2 * j + 3]'(by have := hc.len_eq; omega)) _
        (h_e2j2_ends ▸ Sym2.mem_mk_right _ _) cy hcy_col
    have h2_eq : fe ⟨es[2 * j + 2]'(by omega), hsub _ (List.getElem_mem _)⟩ = c3 :=
      fin3_eq_of_ne_of_ne hcy_ne0.symm hc03 hcy3 h2_ne0 h2_ney
    have h3_ne3 : fe ⟨es[2 * j + 3], hsub _ (List.getElem_mem _)⟩ ≠ c3 := by
      rw [← h2_eq]
      exact hfe.1 _ _ hne_23 ⟨vs[2 * j + 3]'(by have := hc.len_eq; omega),
        h_e2j3_ends ▸ Sym2.mem_mk_left _ _, h_e2j2_ends ▸ Sym2.mem_mk_right _ _⟩
    have h3_ney : fe ⟨es[2 * j + 3], hsub _ (List.getElem_mem _)⟩ ≠ cy :=
      hfe.2 (vs[2 * j + 3]'(by have := hc.len_eq; omega)) _
        (h_e2j3_ends ▸ Sym2.mem_mk_left _ _) cy hcy_col
    exact fin3_eq_of_ne_of_ne hcy3 hcy_ne0 hc03.symm h3_ney h3_ne3

end GoodColoringHelpers

section Lemma3Proof

/-- **Kostochka's Lemma 3 (1996, pp. 202–203):**
Let `G` be a finite loopless multigraph with `Δ(G) ≤ 2`, let `W₁ ⊆ V` satisfy `Δ(G(W₁)) ≤ 1`,
and let `fv : V → Option (Fin 3)` be a `(G, W₁)`-good partial `3`-coloring. Then there exists
a proper `3`-edge-coloring `fe : E → Fin 3` of `G` compatible with `fv`. -/
theorem lemma3_good_coloring {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : Multigraph V E) (hloop : G.IsLoopless)
    (hdeg2 : G.MaxDegreeLE 2)
    (W₁ : Set V)
    (hW1 : ∀ v ∈ W₁, ∀ e₁ e₂ : E,
      v ∈ G.ends e₁ → (∀ w ∈ G.ends e₁, w ∈ W₁) →
      v ∈ G.ends e₂ → (∀ w ∈ G.ends e₂, w ∈ W₁) → e₁ = e₂)
    (fv : V → Option (Fin 3))
    (hgood : G.IsGoodPartialColoring W₁ fv) :
    ∃ fe : E → Fin 3, G.IsCompatibleEdgeColoring fv fe := by
  classical
  -- Prove by strong induction on edge subset cardinality `F.card` for `F : Finset E`.
  suffices hmain : ∀ (n : ℕ) (F : Finset E), F.card = n →
      ∃ fe : {e : E // e ∈ F} → Fin 3, (G.restrictFinset F).IsCompatibleEdgeColoring fv fe by
    obtain ⟨fe, hfe⟩ := hmain (Finset.univ : Finset E).card Finset.univ rfl
    refine ⟨fun e => fe ⟨e, Finset.mem_univ e⟩, ?_, ?_⟩
    · intro e₁ e₂ hne hinc
      exact hfe.1 ⟨e₁, Finset.mem_univ _⟩ ⟨e₂, Finset.mem_univ _⟩ (fun h => hne (congrArg Subtype.val h)) hinc
    · intro v e hv c hfv
      exact hfe.2 v ⟨e, Finset.mem_univ _⟩ hv c hfv
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F hFcard
    by_cases hFempty : F = ∅
    · refine ⟨fun e => (Finset.notMem_empty e.1 (hFempty ▸ e.2)).elim,
        fun e _ _ _ => (Finset.notMem_empty e.1 (hFempty ▸ e.2)).elim,
        fun _ e _ _ _ => (Finset.notMem_empty e.1 (hFempty ▸ e.2)).elim⟩
    -- Local degree function in `F` using our `[DecidableEq V]` to avoid instance mismatches.
    let degF (v : V) : ℕ := (F.filter fun e => v ∈ G.ends e).card
    have hdegF : ∀ v : V, degF v ≤ 2 := by
      intro v
      have hle : degF v ≤ (Finset.univ.filter fun e : E => v ∈ G.ends e).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ F))
      have heq : (Finset.univ.filter fun e : E => v ∈ G.ends e).card = G.degree v := by
        dsimp only [Multigraph.degree, Multigraph.subDegree]
        congr 1; ext e; simp
      exact hle.trans (heq ▸ hdeg2 v)
    -- Helper to extend a coloring of `F.erase e₀` to `F` given a valid color `col` for `e₀`.
    have extend_edge : ∀ (e₀ : E) (he₀ : e₀ ∈ F)
        (fe' : {e : E // e ∈ F.erase e₀} → Fin 3)
        (_ : (G.restrictFinset (F.erase e₀)).IsCompatibleEdgeColoring fv fe')
        (col : Fin 3)
        (_ : ∀ e : {e : E // e ∈ F.erase e₀}, (∃ v, v ∈ G.ends e₀ ∧ v ∈ G.ends e.1) → fe' e ≠ col)
        (_ : ∀ v ∈ G.ends e₀, ∀ c, fv v = some c → col ≠ c),
        ∃ fe : {e : E // e ∈ F} → Fin 3, (G.restrictFinset F).IsCompatibleEdgeColoring fv fe := by
      intro e₀ he₀ fe' hfe' col hne_adj hne_vert
      let fe : {e : E // e ∈ F} → Fin 3 := fun e =>
        if h : e.1 = e₀ then col else fe' ⟨e.1, Finset.mem_erase.mpr ⟨h, e.2⟩⟩
      refine ⟨fe, ?_, ?_⟩
      · intro e₁ e₂ hne ⟨v, hv₁, hv₂⟩
        by_cases h1 : e₁.1 = e₀ <;> by_cases h2 : e₂.1 = e₀
        · exact absurd (Subtype.ext (h1.trans h2.symm)) hne
        · dsimp only [fe]
          rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2)]
          exact (hne_adj ⟨e₂.1, Finset.mem_erase.mpr ⟨h2, e₂.2⟩⟩ ⟨v, h1 ▸ hv₁, hv₂⟩).symm
        · dsimp only [fe]
          rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
          exact hne_adj ⟨e₁.1, Finset.mem_erase.mpr ⟨h1, e₁.2⟩⟩ ⟨v, h2 ▸ hv₂, hv₁⟩
        · dsimp only [fe]
          rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
          exact hfe'.1 ⟨e₁.1, Finset.mem_erase.mpr ⟨h1, e₁.2⟩⟩ ⟨e₂.1, Finset.mem_erase.mpr ⟨h2, e₂.2⟩⟩
            (fun h => hne (Subtype.ext (Subtype.mk.inj h))) ⟨v, hv₁, hv₂⟩
      · intro v e hv c hfv
        by_cases h1 : e.1 = e₀
        · dsimp only [fe]
          rw [dite_eq_left_of_eq_true (eq_true h1)]
          exact hne_vert v (h1 ▸ hv) c hfv
        · dsimp only [fe]
          rw [dite_eq_right_of_eq_false (eq_false h1)]
          exact hfe'.2 v ⟨e.1, Finset.mem_erase.mpr ⟨h1, e.2⟩⟩ hv c hfv
    -- Helper: IH call on `F.erase e₀`.
    have ih_erase : ∀ e₀ ∈ F, ∃ fe' : {e : E // e ∈ F.erase e₀} → Fin 3,
        (G.restrictFinset (F.erase e₀)).IsCompatibleEdgeColoring fv fe' := by
      intro e₀ he₀
      exact ih (F.erase e₀).card (hFcard ▸ Finset.card_erase_lt_of_mem he₀) (F.erase e₀) rfl
    -- Helper: forbidden color set for an edge `e₀` under a coloring `fe'` of `F.erase e₀`.
    have extend_if_forb_le2 : ∀ (e₀ : E) (he₀ : e₀ ∈ F)
        (fe' : {e : E // e ∈ F.erase e₀} → Fin 3)
        (hfe' : (G.restrictFinset (F.erase e₀)).IsCompatibleEdgeColoring fv fe')
        (forb : Finset (Fin 3)),
        forb.card ≤ 2 →
        (∀ e : {e : E // e ∈ F.erase e₀}, (∃ v, v ∈ G.ends e₀ ∧ v ∈ G.ends e.1) → fe' e ∈ forb) →
        (∀ v ∈ G.ends e₀, ∀ c, fv v = some c → c ∈ forb) →
        ∃ fe : {e : E // e ∈ F} → Fin 3, (G.restrictFinset F).IsCompatibleEdgeColoring fv fe := by
      intro e₀ he₀ fe' hfe' forb hcard hedge hvert
      obtain ⟨col, hcol⟩ := exists_fin3_avoiding forb hcard
      exact extend_edge e₀ he₀ fe' hfe' col
        (fun e hinc heq => hcol (heq ▸ hedge e hinc))
        (fun v hv c hfv heq => hcol (heq ▸ hvert v hv c hfv))
    -- Check Reduction A: any edge with `(#colored endpoints) + (#other incident edges in F) ≤ 2`.
    let ColoredV (v : V) : Prop := (fv v).isSome
    let otherInc (e₀ : E) : Finset E :=
      (F.erase e₀).filter fun e => ∃ v, v ∈ G.ends e₀ ∧ v ∈ G.ends e
    let colEnds (e₀ : E) : Finset V :=
      Finset.univ.filter fun v => v ∈ G.ends e₀ ∧ ColoredV v
    by_cases hredA : ∃ e₀ ∈ F, (colEnds e₀).card + (otherInc e₀).card ≤ 2
    · obtain ⟨e₀, he₀, hle2⟩ := hredA
      obtain ⟨fe', hfe'⟩ := ih_erase e₀ he₀
      let sV : Finset (Fin 3) :=
        Finset.univ.filter fun c => ∃ v ∈ colEnds e₀, fv v = some c
      let sE : Finset (Fin 3) :=
        (Finset.univ.filter fun e : {e : E // e ∈ F.erase e₀} =>
          ∃ v, v ∈ G.ends e₀ ∧ v ∈ G.ends e.1).image fe'
      have hsV_le : sV.card ≤ (colEnds e₀).card := by
        let g : V → Fin 3 := fun v => (fv v).getD 0
        have hsub : sV ⊆ (colEnds e₀).image g := by
          intro c hc
          obtain ⟨v, hv, hfv⟩ := (Finset.mem_filter.mp hc).2
          exact Finset.mem_image.mpr ⟨v, hv, by simp [g, hfv]⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      have hsE_le : sE.card ≤ (otherInc e₀).card := by
        refine Finset.card_image_le.trans ?_
        refine Finset.card_le_card_of_injOn (fun e : {e : E // e ∈ F.erase e₀} => e.1)
          (fun e he => Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
      refine extend_if_forb_le2 e₀ he₀ fe' hfe' (sV ∪ sE)
        ((Finset.card_union_le sV sE).trans (by omega)) ?_ ?_
      · intro e hinc
        exact Finset.mem_union_right sV
          (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩, rfl⟩)
      · intro v hv c hfv
        exact Finset.mem_union_left sE
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, by simp [ColoredV, hfv]⟩, hfv⟩)
    -- Reduction A does NOT apply to any edge in `F`.
    push Not at hredA
    -- Derive consequences (5), (6), no 2-cycles, and other-edge helpers!
    have hother_le : ∀ e₀ ∈ F, ∀ u v, G.ends e₀ = s(u, v) →
        (otherInc e₀).card ≤ (degF u - 1) + (degF v - 1) := by
      intro e₀ he₀ u v he₀_ends
      let sU := (F.erase e₀).filter fun e => u ∈ G.ends e
      let sV := (F.erase e₀).filter fun e => v ∈ G.ends e
      have hsub : otherInc e₀ ⊆ sU ∪ sV := by
        intro e he
        obtain ⟨he', x, hx0, hx⟩ := Finset.mem_filter.mp he
        rw [he₀_ends, Sym2.mem_iff] at hx0
        rcases hx0 with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he', hx⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he', hx⟩)
      have hsU : sU.card = degF u - 1 := by
        have heq : sU = (F.filter fun e => u ∈ G.ends e).erase e₀ := by
          ext e; simp only [sU, Finset.mem_filter, Finset.mem_erase]; tauto
        rw [heq, Finset.card_erase_of_mem
          (Finset.mem_filter.mpr ⟨he₀, he₀_ends ▸ Sym2.mem_mk_left u v⟩)]
      have hsV : sV.card = degF v - 1 := by
        have heq : sV = (F.filter fun e => v ∈ G.ends e).erase e₀ := by
          ext e; simp only [sV, Finset.mem_filter, Finset.mem_erase]; tauto
        rw [heq, Finset.card_erase_of_mem
          (Finset.mem_filter.mpr ⟨he₀, he₀_ends ▸ Sym2.mem_mk_right u v⟩)]
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le sU sV).trans (by omega))
    have hcol_card : ∀ e₀ u v, G.ends e₀ = s(u, v) → u ≠ v →
        (colEnds e₀).card = (if ColoredV u then 1 else 0) + (if ColoredV v then 1 else 0) := by
      intro e₀ u v he₀_ends huv
      have hsub : colEnds e₀ = ({u, v} : Finset V).filter ColoredV := by
        ext x; simp [colEnds, he₀_ends, Sym2.mem_iff]
      rw [hsub, Finset.card_filter, Finset.sum_pair huv]
    -- Consequence (5): Every edge in `F` has at least one colored endpoint.
    have h5 : ∀ e₀ ∈ F, ∀ u v, G.ends e₀ = s(u, v) → ColoredV u ∨ ColoredV v := by
      intro e₀ he₀ u v he₀_ends
      have huv : u ≠ v := fun h => hloop e₀ (he₀_ends ▸ h ▸ Sym2.mk_isDiag_iff.mpr rfl)
      have hgt := hredA e₀ he₀
      have ho := hother_le e₀ he₀ u v he₀_ends
      have hc := hcol_card e₀ u v he₀_ends huv
      have hu := hdegF u; have hv := hdegF v
      by_contra h
      push Not at h
      simp only [h.1, h.2, ↓reduceIte] at hc
      omega
    -- Consequence (6): If an endpoint `u` of `e₀ ∈ F` is uncolored, then `degF u = 2`.
    have h6 : ∀ e₀ ∈ F, ∀ u v, G.ends e₀ = s(u, v) → ¬ ColoredV u → degF u = 2 := by
      intro e₀ he₀ u v he₀_ends hnu
      have huv : u ≠ v := fun h => hloop e₀ (he₀_ends ▸ h ▸ Sym2.mk_isDiag_iff.mpr rfl)
      have hgt := hredA e₀ he₀
      have ho := hother_le e₀ he₀ u v he₀_ends
      have hc := hcol_card e₀ u v he₀_ends huv
      have hu := hdegF u; have hv := hdegF v
      have hpos : 1 ≤ degF u :=
        Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀, he₀_ends ▸ Sym2.mem_mk_left u v⟩⟩
      simp only [hnu, ↓reduceIte] at hc
      split_ifs at hc <;> omega
    -- Consequence: No 2-cycles in `F`!
    have hno_2cyc : ∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ → G.ends e₁ ≠ G.ends e₂ := by
      intro e₁ he₁ e₂ he₂ hne heq
      induction h1 : G.ends e₁ using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := fun h => hloop e₁ (h1 ▸ h ▸ Sym2.mk_isDiag_iff.mpr rfl)
        have h2 : G.ends e₂ = s(u, v) := heq.symm.trans h1
        have hother1 : otherInc e₁ = {e₂} := by
          ext e
          simp only [otherInc, Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hne1, heF⟩, x, hx1, hx⟩
            rw [h1, Sym2.mem_iff] at hx1
            rcases hx1 with hxu | hxv
            · subst hxu
              have hsub : ({e₁, e₂} : Finset E) ⊆ F.filter (fun f => x ∈ G.ends f) := by
                intro f hf
                simp only [Finset.mem_insert, Finset.mem_singleton] at hf
                rcases hf with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨he₁, h1 ▸ Sym2.mem_mk_left x v⟩
                · exact Finset.mem_filter.mpr ⟨he₂, h2 ▸ Sym2.mem_mk_left x v⟩
              have hcard := Finset.eq_of_subset_of_card_le hsub
                (by rw [Finset.card_pair hne]; exact hdegF x)
              have he_mem : e ∈ ({e₁, e₂} : Finset E) := by
                rw [hcard]; exact Finset.mem_filter.mpr ⟨heF, hx⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at he_mem
              exact he_mem.resolve_left hne1
            · subst hxv
              have hsub : ({e₁, e₂} : Finset E) ⊆ F.filter (fun f => x ∈ G.ends f) := by
                intro f hf
                simp only [Finset.mem_insert, Finset.mem_singleton] at hf
                rcases hf with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨he₁, h1 ▸ Sym2.mem_mk_right u x⟩
                · exact Finset.mem_filter.mpr ⟨he₂, h2 ▸ Sym2.mem_mk_right u x⟩
              have hcard := Finset.eq_of_subset_of_card_le hsub
                (by rw [Finset.card_pair hne]; exact hdegF x)
              have he_mem : e ∈ ({e₁, e₂} : Finset E) := by
                rw [hcard]; exact Finset.mem_filter.mpr ⟨heF, hx⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at he_mem
              exact he_mem.resolve_left hne1
          · rintro rfl
            exact ⟨⟨hne.symm, he₂⟩, u, h1 ▸ Sym2.mem_mk_left u v, h2 ▸ Sym2.mem_mk_left u v⟩
        have hnot_both : ¬ (ColoredV u ∧ ColoredV v) := by
          rintro ⟨huC, hvC⟩
          obtain ⟨cu, hcu⟩ := Option.isSome_iff_exists.mp huC
          obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp hvC
          have huW : u ∈ W₁ := hgood.supp u cu hcu
          have hvW : v ∈ W₁ := hgood.supp v cv hcv
          exact hne (hW1 u huW e₁ e₂ (h1 ▸ Sym2.mem_mk_left u v)
            (fun w hw => by rw [h1, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption)
            (h2 ▸ Sym2.mem_mk_left u v)
            (fun w hw => by rw [h2, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption))
        have hgt := hredA e₁ he₁
        have hc := hcol_card e₁ u v h1 huv
        rw [hother1, Finset.card_singleton] at hgt
        by_cases hu : ColoredV u <;> by_cases hv : ColoredV v
        · exact hnot_both ⟨hu, hv⟩
        · simp only [hu, hv, ↓reduceIte] at hc; omega
        · simp only [hu, hv, ↓reduceIte] at hc; omega
        · simp only [hu, hv, ↓reduceIte] at hc; omega
    -- Helper: if `degF u = 2` and `e ∈ F` is incident to `u`, there is a unique other edge.
    have exists_other_edge : ∀ (u : V) (e : E), e ∈ F → u ∈ G.ends e → degF u = 2 →
        ∃ e' ∈ F, e' ≠ e ∧ u ∈ G.ends e' := by
      intro u e he hu hdeg
      have hcard : ((F.filter fun f => u ∈ G.ends f).erase e).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he, hu⟩)]
        dsimp only [degF] at hdeg; omega
      obtain ⟨e', he'⟩ := Finset.card_pos.mp (by omega : 0 < ((F.filter fun f => u ∈ G.ends f).erase e).card)
      exact ⟨e', (Finset.mem_filter.mp (Finset.mem_of_mem_erase he')).1,
        (Finset.mem_erase.mp he').1, (Finset.mem_filter.mp (Finset.mem_of_mem_erase he')).2⟩
    -- Helper: at most one other edge incident to `u` besides `e` in `F`.
    have unique_other_edge : ∀ (u : V) (e e₁ e₂ : E), e ∈ F → e₁ ∈ F → e₂ ∈ F →
        u ∈ G.ends e → u ∈ G.ends e₁ → u ∈ G.ends e₂ → e₁ ≠ e → e₂ ≠ e → e₁ = e₂ := by
      intro u e e₁ e₂ he he₁ he₂ hu hu₁ hu₂ h1 h2
      by_contra h12
      have hsub : ({e, e₁, e₂} : Finset E) ⊆ F.filter (fun f => u ∈ G.ends f) := by
        intro f hf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨‹_›, ‹_›⟩
      have h3 : ({e, e₁, e₂} : Finset E).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h1.symm, h2.symm]), Finset.card_pair h12]
      have := (Finset.card_le_card hsub).trans (hdegF u)
      omega
    -- Helper: unique W₁-neighbor of a vertex `u ∈ W₁` in `F`.
    have unique_W1_edge : ∀ (u : V) (e₁ e₂ : E), u ∈ W₁ → e₁ ∈ F → e₂ ∈ F →
        u ∈ G.ends e₁ → (∀ w ∈ G.ends e₁, w ∈ W₁) →
        u ∈ G.ends e₂ → (∀ w ∈ G.ends e₂, w ∈ W₁) → e₁ = e₂ :=
      fun u e₁ e₂ hu _ _ hu₁ hW₁ hu₂ hW₂ => hW1 u hu e₁ e₂ hu₁ hW₁ hu₂ hW₂
    -- Split into Case 1 (there exists an edge in `F` with both endpoints colored) and Case 2.
    by_cases hcase1 : ∃ e₀ ∈ F, ∃ u v, G.ends e₀ = s(u, v) ∧ ColoredV u ∧ ColoredV v
    · obtain ⟨e₀, he₀, u₀, v₀, he₀_ends, hu₀C, hv₀C⟩ := hcase1
      have huv₀ : u₀ ≠ v₀ := fun h => hloop e₀ (he₀_ends ▸ h ▸ Sym2.mk_isDiag_iff.mpr rfl)
      -- Since Reduction A failed on `e₀`, `otherInc e₀` is nonempty, so one of `u₀, v₀` has degree 2!
      have hdeg_some2 : degF u₀ = 2 ∨ degF v₀ = 2 := by
        have hgt := hredA e₀ he₀
        have ho := hother_le e₀ he₀ u₀ v₀ he₀_ends
        have hc := hcol_card e₀ u₀ v₀ he₀_ends huv₀
        simp only [hu₀C, hv₀C, ↓reduceIte] at hc
        have hu := hdegF u₀; have hv := hdegF v₀
        omega
      -- Orient `(x₀, x₁)` so that `degF x₁ = 2`.
      obtain ⟨x₀, x₁, he₀_orient, hx₀C, hx₁C, hx₁_deg2⟩ :
          ∃ x₀ x₁, G.ends e₀ = s(x₀, x₁) ∧ ColoredV x₀ ∧ ColoredV x₁ ∧ degF x₁ = 2 := by
        rcases hdeg_some2 with hu2 | hv2
        · exact ⟨v₀, u₀, he₀_ends.trans Sym2.eq_swap, hv₀C, hu₀C, hu2⟩
        · exact ⟨u₀, v₀, he₀_ends, hu₀C, hv₀C, hv2⟩
      obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp hx₀C
      obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.mp hx₁C
      have hc01 : c₀ ≠ c₁ := hgood.proper e₀ x₀ x₁ he₀_orient c₀ c₁ hc₀ hc₁
      have hx₀W : x₀ ∈ W₁ := hgood.supp x₀ c₀ hc₀
      have hx₁W : x₁ ∈ W₁ := hgood.supp x₁ c₁ hc₁
      have hx01 : x₀ ≠ x₁ := fun h => hloop e₀ (he₀_orient ▸ h ▸ Sym2.mk_isDiag_iff.mpr rfl)
      -- There exists at least one forcing chain of edge-length 2!
      have hchain_ex : ∃ vs es, IsForcingChain G W₁ fv F c₀ c₁ vs es := by
        obtain ⟨e₁, he₁F, he₁_ne, hx₁_in1⟩ :=
          exists_other_edge x₁ e₀ he₀ (he₀_orient ▸ Sym2.mem_mk_right x₀ x₁) hx₁_deg2
        obtain ⟨x₂, he₁_ends⟩ := G.ends_eq_otherEnd_any hx₁_in1
        have hx12 : x₁ ≠ x₂ := fun h => hloop e₁ (he₁_ends ▸ h ▸ Sym2.mk_isDiag_iff.mpr rfl)
        have hx02 : x₀ ≠ x₂ := by
          intro h; subst h
          exact hno_2cyc e₀ he₀ e₁ he₁F he₁_ne.symm (he₀_orient.trans (Sym2.eq_swap.trans he₁_ends.symm))
        have hx₂_notW : x₂ ∉ W₁ := by
          intro hx₂W
          have h1 := unique_W1_edge x₁ e₀ e₁ hx₁W he₀ he₁F
            (he₀_orient ▸ Sym2.mem_mk_right x₀ x₁)
            (fun w hw => by rw [he₀_orient, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption)
            (he₁_ends ▸ Sym2.mem_mk_left x₁ x₂)
            (fun w hw => by rw [he₁_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption)
          exact he₁_ne h1.symm
        refine ⟨[x₀, x₁, x₂], [e₀, e₁], ⟨rfl, le_refl 2, by simp, ?_, ?_, ?_, ?_, hc₀, hc₁, ?_, ?_⟩⟩
        · simp [hx01, hx02, hx12]
        · simp [he₁_ne.symm]
        · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> assumption
        · intro i hi
          have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
          rcases hi2 with rfl | rfl
          · exact he₀_orient
          · exact he₁_ends
        · intro i hi hpos heven
          have hi2 : i = 2 := by simp at hi; omega
          subst hi2; exact hx₂_notW
        · intro i hi hodd
          have hi1 : i = 1 := by simp at hi; omega
          subst hi1; exact ⟨c₁, hc₁, hc01.symm⟩
      -- Choose a forcing chain `(vs, es)` of MAXIMUM edge-length `m ≤ F.card`.
      let GoodLen (l : ℕ) : Prop :=
        ∃ vs es, IsForcingChain G W₁ fv F c₀ c₁ vs es ∧ es.length = l
      let validL : Finset ℕ := (Finset.range (F.card + 1)).filter GoodLen
      have hvalid_ne : validL.Nonempty := by
        obtain ⟨vs, es, hc⟩ := hchain_ex
        have hle : es.length ≤ F.card := by
          have := List.toFinset_card_of_nodup hc.es_nodup
          rw [← this]
          exact Finset.card_le_card (fun e he => hc.es_mem e (List.mem_toFinset.mp he))
        exact ⟨es.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), vs, es, hc, rfl⟩⟩
      set m := validL.max' hvalid_ne
      obtain ⟨vs, es, hc, hes_len⟩ := (Finset.mem_filter.mp (Finset.max'_mem validL hvalid_ne)).2
      change es.length = m at hes_len
      have hm_ge2 : 2 ≤ m := by rw [← hes_len]; exact hc.es_len_ge
      have hm_even : m % 2 = 0 := by rw [← hes_len]; exact hc.es_len_even
      have hvs_len : vs.length = m + 1 := by have := hc.len_eq; omega
      -- Let `u_end := vs[m]` and `e_prev := es[m - 1]`.
      let u_end := vs[m]'(by omega)
      let e_prev := es[m - 1]'(by omega)
      have he_prev_F : e_prev ∈ F := hc.es_mem _ (List.getElem_mem _)
      have he_prev_ends : G.ends e_prev = s(vs[m - 1]'(by omega), u_end) := by
        simpa [u_end, e_prev, Nat.sub_add_cancel (by omega : 1 ≤ m)] using hc.ends_ok (m - 1) (by omega)
      have hu_end_notW : u_end ∉ W₁ := hc.even_out m (by omega) (by omega) hm_even
      have hu_end_notC : ¬ ColoredV u_end := fun h => by
        obtain ⟨c, hfc⟩ := Option.isSome_iff_exists.mp h
        exact hu_end_notW (hgood.supp u_end c hfc)
      have hu_end_deg2 : degF u_end = 2 :=
        h6 e_prev he_prev_F u_end (vs[m - 1]'(by omega)) (he_prev_ends.trans Sym2.eq_swap) hu_end_notC
      obtain ⟨e_next, he_next_F, he_next_ne, hu_end_in_next⟩ :=
        exists_other_edge u_end e_prev he_prev_F (he_prev_ends ▸ Sym2.mem_mk_right _ _) hu_end_deg2
      obtain ⟨y, he_next_ends⟩ := G.ends_eq_otherEnd_any hu_end_in_next
      -- `e_next ∉ es`, and `y` cannot be any internal vertex `vs[1], ..., vs[m]`!
      have he_next_not_es : e_next ∉ es := by
        intro hmem
        obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
        have hi_lt : i < m - 1 := by
          have : i ≠ m - 1 := fun h => he_next_ne (by subst h; exact heq.symm)
          omega
        have hu_mem : u_end ∈ G.ends es[i] := heq ▸ hu_end_in_next
        rw [hc.ends_ok i hi, Sym2.mem_iff] at hu_mem
        rcases hu_mem with h | h
        · exact nodup_getElem_ne hc.vs_nodup (by omega) (by omega) (by omega) h
        · exact nodup_getElem_ne hc.vs_nodup (by omega) (by omega) (by omega) h
      have h_es_in_erase : ∀ e ∈ es, e ∈ F.erase e_next := fun e he =>
        Finset.mem_erase.mpr ⟨fun h => he_next_not_es (h ▸ he), hc.es_mem e he⟩
      have hy_not_mid : ∀ (i : ℕ) (hi : i < vs.length), 0 < i → y ≠ vs[i] := by
        intro i hi hi0 hy_eq
        by_cases him : i = m
        · subst him
          exact hloop e_next (he_next_ends ▸ hy_eq ▸ Sym2.mk_isDiag_iff.mpr rfl)
        · -- `vs[i]` (with `0 < i < m`) already has two distinct incident edges `es[i-1]` and `es[i]` in `es`!
          have hi_lt : i < m := by omega
          have heA_F : es[i - 1]'(by omega) ∈ F := hc.es_mem _ (List.getElem_mem _)
          have heB_F : es[i]'(by omega) ∈ F := hc.es_mem _ (List.getElem_mem _)
          have hne_AB : es[i - 1]'(by omega) ≠ es[i]'(by omega) :=
            nodup_getElem_ne hc.es_nodup (by omega) (by omega) (by omega)
          have hne_An : es[i - 1]'(by omega) ≠ e_next := fun h => he_next_not_es (h ▸ List.getElem_mem _)
          have hne_Bn : es[i]'(by omega) ≠ e_next := fun h => he_next_not_es (h ▸ List.getElem_mem _)
          have hv_inA : vs[i] ∈ G.ends (es[i - 1]'(by omega)) := by
            have := hc.ends_ok (i - 1) (by omega)
            have hidx : i - 1 + 1 = i := by omega
            simp only [hidx] at this
            exact this ▸ Sym2.mem_mk_right _ _
          have hv_inB : vs[i] ∈ G.ends (es[i]'(by omega)) :=
            (hc.ends_ok i (by omega)) ▸ Sym2.mem_mk_left _ _
          have hv_inN : vs[i] ∈ G.ends e_next := hy_eq ▸ (he_next_ends ▸ Sym2.mem_mk_right _ _)
          exact hne_Bn (unique_other_edge vs[i] (es[i - 1]'(by omega)) (es[i]'(by omega)) e_next
            heA_F heB_F he_next_F hv_inA hv_inB hv_inN hne_AB.symm hne_An.symm)
      -- Helper: every edge of `F.erase e_next` incident to `u_end` equals `e_prev`.
      have hu_end_only_prev : ∀ e : {e : E // e ∈ F.erase e_next}, u_end ∈ G.ends e.1 → e.1 = e_prev := by
        intro e hu
        exact unique_other_edge u_end e_next e.1 e_prev he_next_F
          (Finset.mem_of_mem_erase e.2) he_prev_F hu_end_in_next hu
          (he_prev_ends ▸ Sym2.mem_mk_right _ _) (Finset.mem_erase.mp e.2).1 he_next_ne.symm
      -- Subcase A: `y = vs[0]` (closes into an odd cycle of length `m + 1`).
      by_cases hy0 : y = vs[0]'(by omega)
      · obtain ⟨fe', hfe'⟩ := ih_erase e_next he_next_F
        obtain ⟨hfe0, hfe_odd⟩ := forcingChain_colors hc01 hc h_es_in_erase hfe'
        have hprev_col : fe' ⟨e_prev, h_es_in_erase _ (List.getElem_mem _)⟩ = c₀ := by
          have := hfe_odd (m / 2 - 1) (by omega)
          have hidx : 2 * (m / 2 - 1) + 1 = m - 1 := by omega
          simpa [e_prev, hidx] using this
        have hinc_v0 : ∀ e : {e : E // e ∈ F.erase e_next}, vs[0]'(by omega) ∈ G.ends e.1 →
            e.1 = es[0]'(by omega) := by
          intro e hv0
          exact unique_other_edge (vs[0]'(by omega)) e_next e.1 (es[0]'(by omega)) he_next_F
            (Finset.mem_of_mem_erase e.2) (hc.es_mem _ (List.getElem_mem _))
            (hy0 ▸ (he_next_ends ▸ Sym2.mem_mk_right _ _)) hv0
            ((hc.ends_ok 0 (by omega)) ▸ Sym2.mem_mk_left _ _)
            (Finset.mem_erase.mp e.2).1 (fun h => he_next_not_es (h ▸ List.getElem_mem _))
        refine extend_edge e_next he_next_F fe' hfe' c₁ ?_ ?_
        · intro e ⟨w, hw0, hwe⟩
          rw [he_next_ends, Sym2.mem_iff] at hw0
          rcases hw0 with rfl | rfl
          · have heq : e = ⟨e_prev, h_es_in_erase _ (List.getElem_mem _)⟩ :=
              Subtype.ext (hu_end_only_prev e hwe)
            rw [heq, hprev_col]; exact hc01
          · have heq : e = ⟨es[0]'(by omega), h_es_in_erase _ (List.getElem_mem _)⟩ :=
              Subtype.ext (hinc_v0 e (hy0 ▸ hwe))
            rw [heq, hfe0]; exact (thirdFin3_ne c₀ c₁).2
        · intro w hw c hfc
          rw [he_next_ends, Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact absurd (by simp [ColoredV, hfc]) hu_end_notC
          · rw [hy0, hc.v0_col] at hfc
            have := Option.some.inj hfc; subst this; exact hc01.symm
      -- Now `y ∉ vs`! And by (5) on `e_next = (u_end, y)`, `y` MUST be colored!
      have hy_not_vs : y ∉ vs := by
        intro hmem
        obtain ⟨i, hi, hy_eq⟩ := List.mem_iff_getElem.mp hmem
        by_cases hi0 : i = 0
        · subst hi0; exact hy0 hy_eq.symm
        · exact hy_not_mid i hi (by omega) hy_eq.symm
      have hyC : ColoredV y := (h5 e_next he_next_F u_end y he_next_ends).resolve_left hu_end_notC
      obtain ⟨cy, hcy⟩ := Option.isSome_iff_exists.mp hyC
      have hyW : y ∈ W₁ := hgood.supp y cy hcy
      -- Subcase B1: `cy = c₀`! Delete `e_next` and color it avoiding `{c₀}` + at most 1 other edge at `y`.
      by_cases hcy0 : cy = c₀
      · obtain ⟨fe', hfe'⟩ := ih_erase e_next he_next_F
        obtain ⟨_, hfe_odd⟩ := forcingChain_colors hc01 hc h_es_in_erase hfe'
        have hprev_col : fe' ⟨e_prev, h_es_in_erase _ (List.getElem_mem _)⟩ = c₀ := by
          have := hfe_odd (m / 2 - 1) (by omega)
          have hidx : 2 * (m / 2 - 1) + 1 = m - 1 := by omega
          simpa [e_prev, hidx] using this
        let sY : Finset (Fin 3) :=
          (Finset.univ.filter fun e : {e : E // e ∈ F.erase e_next} => y ∈ G.ends e.1).image fe'
        have hsY_le1 : sY.card ≤ 1 := by
          refine Finset.card_image_le.trans ?_
          have hcard_le : (Finset.univ.filter fun e : {e : E // e ∈ F.erase e_next} => y ∈ G.ends e.1).card ≤
              ((F.filter fun e => y ∈ G.ends e).erase e_next).card := by
            refine Finset.card_le_card_of_injOn (fun e : {e : E // e ∈ F.erase e_next} => e.1)
              (fun e he => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp e.2).1,
                Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase e.2, (Finset.mem_filter.mp he).2⟩⟩)
              (fun _ _ _ _ h => Subtype.ext h)
          rw [Finset.card_erase_of_mem
            (Finset.mem_filter.mpr ⟨he_next_F, he_next_ends ▸ Sym2.mem_mk_right _ _⟩)] at hcard_le
          have := hdegF y; dsimp only [degF] at this; omega
        refine extend_if_forb_le2 e_next he_next_F fe' hfe' (insert c₀ sY)
          ((Finset.card_insert_le c₀ sY).trans (by omega)) ?_ ?_
        · intro e ⟨w, hw0, hwe⟩
          rw [he_next_ends, Sym2.mem_iff] at hw0
          rcases hw0 with rfl | rfl
          · have heq : e = ⟨e_prev, h_es_in_erase _ (List.getElem_mem _)⟩ :=
              Subtype.ext (hu_end_only_prev e hwe)
            rw [heq, hprev_col]; exact Finset.mem_insert_self c₀ sY
          · exact Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwe⟩, rfl⟩)
        · intro w hw c hfc
          rw [he_next_ends, Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact absurd (by simp [ColoredV, hfc]) hu_end_notC
          · rw [hcy] at hfc; have := Option.some.inj hfc; rw [← this, hcy0]
            exact Finset.mem_insert_self c₀ sY
      -- Subcase B2: `cy ≠ c₀`! Since `u_end` is uncolored and Reduction A failed on `e_next`, `degF y = 2`!
      have hy_deg2 : degF y = 2 := by
        have hgt := hredA e_next he_next_F
        have huv : u_end ≠ y := fun h => hloop e_next (he_next_ends ▸ h ▸ Sym2.mk_isDiag_iff.mpr rfl)
        have ho := hother_le e_next he_next_F u_end y he_next_ends
        have hc' := hcol_card e_next u_end y he_next_ends huv
        simp only [hu_end_notC, hyC, ↓reduceIte] at hc'
        have hy_le := hdegF y
        omega
      obtain ⟨e_after, he_after_F, he_after_ne, hy_in_after⟩ :=
        exists_other_edge y e_next he_next_F (he_next_ends ▸ Sym2.mem_mk_right _ _) hy_deg2
      obtain ⟨z, he_after_ends⟩ := G.ends_eq_otherEnd_any hy_in_after
      have he_after_not_es : e_after ∉ es := by
        intro hmem
        obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
        have hy_in : y ∈ G.ends es[i] := heq ▸ hy_in_after
        rw [hc.ends_ok i hi, Sym2.mem_iff] at hy_in
        rcases hy_in with h | h
        · exact hy_not_vs (h ▸ List.getElem_mem _)
        · exact hy_not_vs (h ▸ List.getElem_mem _)
      have hz_ne_y : z ≠ y := fun h => hloop e_after (he_after_ends ▸ h ▸ Sym2.mk_isDiag_iff.mpr rfl)
      have hz_not_vs : z ∉ vs := by
        intro hmem
        obtain ⟨i, hi, hz_eq⟩ := List.mem_iff_getElem.mp hmem
        by_cases hi0 : i = 0
        · -- `z = vs[0] ∈ W₁`, so `vs[0]` has TWO edges inside `W₁`: `es[0]` and `e_after`!
          subst hi0
          have hv0W : vs[0]'(by omega) ∈ W₁ := hgood.supp _ c₀ hc.v0_col
          have hv1W : vs[1]'(by omega) ∈ W₁ := hgood.supp _ c₁ hc.v1_col
          have h1 := unique_W1_edge (vs[0]'(by omega)) (es[0]'(by omega)) e_after hv0W
            (hc.es_mem _ (List.getElem_mem _)) he_after_F
            ((hc.ends_ok 0 (by omega)) ▸ Sym2.mem_mk_left _ _)
            (fun w hw => by rw [hc.ends_ok 0 (by omega), Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption)
            (hz_eq ▸ (he_after_ends ▸ Sym2.mem_mk_right _ _))
            (fun w hw => by rw [he_after_ends, Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact hyW; exact hz_eq ▸ hv0W)
          exact he_after_not_es (h1 ▸ List.getElem_mem _)
        · by_cases him : i = m
          · -- `z = u_end`, giving a 2-cycle `(e_next, e_after)` between `u_end` and `y`!
            subst him
            exact hno_2cyc e_next he_next_F e_after he_after_F he_after_ne.symm
              (by rw [he_next_ends, he_after_ends, ← hz_eq, Sym2.eq_swap])
          · -- `vs[i]` (`0 < i < m`) already has degree 2 in `es`!
            have heA_F : es[i - 1]'(by omega) ∈ F := hc.es_mem _ (List.getElem_mem _)
            have heB_F : es[i]'(by omega) ∈ F := hc.es_mem _ (List.getElem_mem _)
            have hne_AB : es[i - 1]'(by omega) ≠ es[i]'(by omega) :=
              nodup_getElem_ne hc.es_nodup (by omega) (by omega) (by omega)
            have hne_Aa : es[i - 1]'(by omega) ≠ e_after := fun h => he_after_not_es (h ▸ List.getElem_mem _)
            have hne_Ba : es[i]'(by omega) ≠ e_after := fun h => he_after_not_es (h ▸ List.getElem_mem _)
            have hv_inA : vs[i] ∈ G.ends (es[i - 1]'(by omega)) := by
              have := hc.ends_ok (i - 1) (by omega)
              have hidx : i - 1 + 1 = i := by omega
              simp only [hidx] at this
              exact this ▸ Sym2.mem_mk_right _ _
            have hv_inB : vs[i] ∈ G.ends (es[i]'(by omega)) :=
              (hc.ends_ok i (by omega)) ▸ Sym2.mem_mk_left _ _
            have hv_inN : vs[i] ∈ G.ends e_after := hz_eq ▸ (he_after_ends ▸ Sym2.mem_mk_right _ _)
            exact hne_Ba (unique_other_edge vs[i] (es[i - 1]'(by omega)) (es[i]'(by omega)) e_after
              heA_F heB_F he_after_F hv_inA hv_inB hv_inN hne_AB.symm hne_Aa.symm)
      -- Split on whether `z ∈ W₁` or `z ∉ W₁`!
      by_cases hzW : z ∈ W₁
      · -- `z ∈ W₁`: first show `z` MUST be colored (otherwise `deg_F(z) = 2` gives a 2nd `W₁`-edge at `z`!).
        have hzC : ColoredV z := by
          by_contra hnzC
          have hz_deg2 : degF z = 2 :=
            h6 e_after he_after_F z y (he_after_ends.trans Sym2.eq_swap) hnzC
          obtain ⟨e_z, he_z_F, he_z_ne, hz_in_z⟩ :=
            exists_other_edge z e_after he_after_F (he_after_ends ▸ Sym2.mem_mk_right _ _) hz_deg2
          obtain ⟨w, he_z_ends⟩ := G.ends_eq_otherEnd_any hz_in_z
          have hwC : ColoredV w := (h5 e_z he_z_F z w he_z_ends).resolve_left hnzC
          obtain ⟨cw, hcw⟩ := Option.isSome_iff_exists.mp hwC
          have hwW : w ∈ W₁ := hgood.supp w cw hcw
          have h1 := unique_W1_edge z e_after e_z hzW he_after_F he_z_F
            (he_after_ends ▸ Sym2.mem_mk_right _ _)
            (fun a ha => by rw [he_after_ends, Sym2.mem_iff] at ha; rcases ha with rfl | rfl <;> assumption)
            (he_z_ends ▸ Sym2.mem_mk_left _ _)
            (fun a ha => by rw [he_z_ends, Sym2.mem_iff] at ha; rcases ha with rfl | rfl <;> assumption)
          exact he_z_ne h1.symm
        obtain ⟨cz, hcz⟩ := Option.isSome_iff_exists.mp hzC
        -- Form the `[W₁, W₁ᶜ]`-path `xs := vs ++ [y, z]` of length `m + 3 ≥ 5` (odd!).
        let xs : List V := vs ++ [y, z]
        have hxs_len : xs.length = m + 3 := by simp [xs, hvs_len]
        have hxs_cut : G.IsCutPath W₁ xs := by
          refine ⟨?_, by omega, by omega, ?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨hc.vs_nodup, by simp [hz_ne_y.symm], fun a ha b hb heq => ?_⟩
            subst heq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl
            · exact hy_not_vs ha
            · exact hz_not_vs ha
          · intro i hi
            by_cases h1 : i < m
            · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
              exact ⟨es[i]'(by omega), hc.ends_ok i (by omega)⟩
            · by_cases h2 : i = m
              · subst h2
                rw [List.getElem_append_left (by omega)]
                have hr : xs[m + 1]'(by omega) = y := by
                  rw [List.getElem_append_right (by omega)]
                  have : m + 1 - vs.length = 0 := by omega
                  simp [this]
                rw [hr]
                exact ⟨e_next, he_next_ends⟩
              · have hi_eq : i = m + 1 := by omega
                subst hi_eq
                have hl : xs[m + 1]'(by omega) = y := by
                  rw [List.getElem_append_right (by omega)]
                  have : m + 1 - vs.length = 0 := by omega
                  simp [this]
                have hr : xs[m + 2]'(by omega) = z := by
                  rw [List.getElem_append_right (by omega)]
                  have : m + 2 - vs.length = 1 := by omega
                  simp [this]
                rw [hl, hr]
                exact ⟨e_after, he_after_ends⟩
          · intro i hi
            by_cases h1 : i < m + 1
            · rw [List.getElem_append_left (by omega)]
              by_cases hi0 : i = 0
              · subst hi0; simp [hgood.supp _ c₀ hc.v0_col]
              · by_cases hev : i % 2 = 0
                · simp [hev, hc.even_out i (by omega) (by omega) hev]; omega
                · obtain ⟨c, hfc, _⟩ := hc.odd_in i (by omega) (by omega)
                  simp [hev, hgood.supp _ c hfc]
            · by_cases h2 : i = m + 1
              · subst h2
                have hr : xs[m + 1]'(by omega) = y := by
                  rw [List.getElem_append_right (by omega)]
                  have : m + 1 - vs.length = 0 := by omega
                  simp [this]
                rw [hr]; simp [hyW]; omega
              · have hi_eq : i = m + 2 := by omega
                subst hi_eq
                have hr : xs[m + 2]'(by omega) = z := by
                  rw [List.getElem_append_right (by omega)]
                  have : m + 2 - vs.length = 1 := by omega
                  simp [this]
                rw [hr]; simp [hzW]; omega
        -- Apply `(G, W₁)`-goodness to `xs`! Every `W₁`-vertex on `xs` is colored and odd interior ≠ `c₀`!
        have hcz_ne0 : cz ≠ c₀ := by
          rcases hgood.cut_path xs hxs_cut with ⟨v, hv_xs, hvW, hfv_none⟩ | hbc
          · exfalso
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv_xs
            by_cases h1 : i < m + 1
            · rw [List.getElem_append_left (by omega)] at hvW hfv_none
              by_cases hi0 : i = 0
              · subst hi0; rw [hc.v0_col] at hfv_none; cases hfv_none
              · by_cases hev : i % 2 = 0
                · exact hc.even_out i (by omega) (by omega) hev hvW
                · obtain ⟨c, hfc, _⟩ := hc.odd_in i (by omega) (by omega)
                  rw [hfc] at hfv_none; cases hfv_none
            · by_cases h2 : i = m + 1
              · subst h2
                have hr : xs[m + 1]'(by omega) = y := by
                  rw [List.getElem_append_right (by omega)]
                  have : m + 1 - vs.length = 0 := by omega
                  simp [this]
                rw [hr, hcy] at hfv_none; cases hfv_none
              · have hi_eq : i = m + 2 := by omega
                subst hi_eq
                have hr : xs[m + 2]'(by omega) = z := by
                  rw [List.getElem_append_right (by omega)]
                  have : m + 2 - vs.length = 1 := by omega
                  simp [this]
                rw [hr, hcz] at hfv_none; cases hfv_none
          · have h0_eq : xs[0]'(by omega) = vs[0]'(by omega) := List.getElem_append_left (by omega)
            have hlast_eq : xs[xs.length - 1]'(by omega) = z := by
              rw [List.getElem_append_right (by omega)]
              have : xs.length - 1 - vs.length = 1 := by omega
              simp [this]
            rcases hbc c₀ cz (h0_eq ▸ hc.v0_col) (hlast_eq ▸ hcz) with hne | ⟨j, _, hj3, hj_le, hj_odd, hj_col⟩
            · exact hne.symm
            · exfalso
              have hj_lt : j < m + 1 := by omega
              rw [List.getElem_append_left (by omega)] at hj_col
              obtain ⟨c, hfc, hc_ne0⟩ := hc.odd_in j (by omega) hj_odd
              rw [hfc] at hj_col
              exact hc_ne0 (Option.some.inj hj_col)
        have hcyz : cy ≠ cz := hgood.proper e_after y z he_after_ends cy cz hcy hcz
        -- Delete `e_next` and color `F.erase e_next` by IH! Both `e_prev` and `e_after` are forced to `c₀`!
        obtain ⟨fe', hfe'⟩ := ih_erase e_next he_next_F
        obtain ⟨_, hfe_odd⟩ := forcingChain_colors hc01 hc h_es_in_erase hfe'
        have hprev_col : fe' ⟨e_prev, h_es_in_erase _ (List.getElem_mem _)⟩ = c₀ := by
          have := hfe_odd (m / 2 - 1) (by omega)
          have hidx : 2 * (m / 2 - 1) + 1 = m - 1 := by omega
          simpa [e_prev, hidx] using this
        have he_after_in : e_after ∈ F.erase e_next := Finset.mem_erase.mpr ⟨he_after_ne, he_after_F⟩
        have hafter_col : fe' ⟨e_after, he_after_in⟩ = c₀ := by
          have h1 : fe' ⟨e_after, he_after_in⟩ ≠ cy :=
            hfe'.2 y _ (he_after_ends ▸ Sym2.mem_mk_left _ _) cy hcy
          have h2 : fe' ⟨e_after, he_after_in⟩ ≠ cz :=
            hfe'.2 z _ (he_after_ends ▸ Sym2.mem_mk_right _ _) cz hcz
          exact fin3_eq_of_ne_of_ne hcyz hcy0 hcz_ne0 h1 h2
        have hy_only_after : ∀ e : {e : E // e ∈ F.erase e_next}, y ∈ G.ends e.1 → e.1 = e_after := by
          intro e hy_e
          exact unique_other_edge y e_next e.1 e_after he_next_F
            (Finset.mem_of_mem_erase e.2) he_after_F (he_next_ends ▸ Sym2.mem_mk_right _ _)
            hy_e hy_in_after (Finset.mem_erase.mp e.2).1 he_after_ne
        refine extend_edge e_next he_next_F fe' hfe' cz ?_ ?_
        · intro e ⟨w, hw0, hwe⟩
          rw [he_next_ends, Sym2.mem_iff] at hw0
          rcases hw0 with rfl | rfl
          · have heq : e = ⟨e_prev, h_es_in_erase _ (List.getElem_mem _)⟩ :=
              Subtype.ext (hu_end_only_prev e hwe)
            rw [heq, hprev_col]; exact hcz_ne0.symm
          · have heq : e = ⟨e_after, he_after_in⟩ := Subtype.ext (hy_only_after e hwe)
            rw [heq, hafter_col]; exact hcz_ne0.symm
        · intro w hw c hfc
          rw [he_next_ends, Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact absurd (by simp [ColoredV, hfc]) hu_end_notC
          · rw [hcy] at hfc; have := Option.some.inj hfc; rw [← this]; exact hcyz.symm
      · -- `z ∉ W₁`: extend the forcing chain to length `m + 2`, contradicting maximality of `m`!
        exfalso
        let vs' := vs ++ [y, z]
        let es' := es ++ [e_next, e_after]
        have hc' : IsForcingChain G W₁ fv F c₀ c₁ vs' es' := by
          refine ⟨by simp [vs', es', hc.len_eq], by simp [es'], by simp [es']; omega,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨hc.vs_nodup, by simp [hz_ne_y.symm], fun a ha b hb heq => ?_⟩
            subst heq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl
            · exact hy_not_vs ha
            · exact hz_not_vs ha
          · rw [List.nodup_append]
            refine ⟨hc.es_nodup, by simp [he_after_ne.symm], fun a ha b hb heq => ?_⟩
            subst heq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl
            · exact he_next_not_es ha
            · exact he_after_not_es ha
          · intro e he
            rcases List.mem_append.mp he with he | he
            · exact hc.es_mem e he
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl <;> assumption
          · intro i hi
            by_cases h1 : i < m
            · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
                  List.getElem_append_left (by omega)]
              exact hc.ends_ok i (by omega)
            · by_cases h2 : i = m
              · subst h2
                rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega),
                    List.getElem_append_right (by omega)]
                have ha : m - es.length = 0 := by omega
                have hb : m + 1 - vs.length = 0 := by omega
                simp [ha, hb, u_end, he_next_ends]
              · have hi_eq : i = m + 1 := by simp [es'] at hi; omega
                subst hi_eq
                rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
                    List.getElem_append_right (by omega)]
                have ha : m + 1 - es.length = 1 := by omega
                have hb : m + 1 - vs.length = 0 := by omega
                have hc2 : m + 2 - vs.length = 1 := by omega
                simp [ha, hb, hc2, he_after_ends]
          · rw [List.getElem_append_left (by omega)]; exact hc.v0_col
          · rw [List.getElem_append_left (by omega)]; exact hc.v1_col
          · intro i hi hpos hev
            by_cases h1 : i < m + 1
            · rw [List.getElem_append_left (by omega)]; exact hc.even_out i (by omega) hpos hev
            · have hi_eq : i = m + 2 := by simp [vs', hvs_len] at hi; omega
              subst hi_eq
              rw [List.getElem_append_right (by omega)]
              have : m + 2 - vs.length = 1 := by omega
              simp [this, hzW]
          · intro i hi hodd
            by_cases h1 : i < m + 1
            · rw [List.getElem_append_left (by omega)]; exact hc.odd_in i (by omega) hodd
            · have hi_eq : i = m + 1 := by simp [vs', hvs_len] at hi; omega
              subst hi_eq
              rw [List.getElem_append_right (by omega)]
              have : m + 1 - vs.length = 0 := by omega
              simp [this]; exact ⟨cy, hcy, hcy0⟩
        have hlen' : es'.length = m + 2 := by simp [es', hes_len]
        have hle_card : m + 2 ≤ F.card := by
          rw [← hlen', ← List.toFinset_card_of_nodup hc'.es_nodup]
          exact Finset.card_le_card (fun e he => hc'.es_mem e (List.mem_toFinset.mp he))
        have hmem_v : m + 2 ∈ validL :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), vs', es', hc', hlen'⟩
        have hmax : m + 2 ≤ m := Finset.le_max' validL (m + 2) hmem_v
        omega
    · -- **Case 2:** Every edge in `F` has EXACTLY ONE colored endpoint, and every vertex incident to `F`
      -- has degree `2` in `F`! Pick any edge `e₀ ∈ F`, walk its connected component (an even cycle `C`),
      -- color `C` explicitly, and color `F \ E(C)` by IH!
      push Not at hcase1
      have hdeg_all2 : ∀ e ∈ F, ∀ v ∈ G.ends e, degF v = 2 := by
        intro e he v hv
        induction hends : G.ends e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := fun h => hloop e (hends ▸ h ▸ Sym2.mk_isDiag_iff.mpr rfl)
          have hgt := hredA e he
          have ho := hother_le e he a b hends
          have hc := hcol_card e a b hends hab
          have hnot_both : ¬ (ColoredV a ∧ ColoredV b) := fun ⟨ha, hb⟩ => hcase1 e he a b hends ha hb
          have ha_le := hdegF a; have hb_le := hdegF b
          have ha_pos : 1 ≤ degF a :=
            Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hends ▸ Sym2.mem_mk_left a b⟩⟩
          have hb_pos : 1 ≤ degF b :=
            Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hends ▸ Sym2.mem_mk_right a b⟩⟩
          rw [hends, Sym2.mem_iff] at hv
          by_cases ha : ColoredV a <;> by_cases hb : ColoredV b
          · exact absurd ⟨ha, hb⟩ hnot_both
          · simp only [ha, hb, ↓reduceIte] at hc; rcases hv with rfl | rfl <;> omega
          · simp only [ha, hb, ↓reduceIte] at hc; rcases hv with rfl | rfl <;> omega
          · simp only [ha, hb, ↓reduceIte] at hc; rcases hv with rfl | rfl <;> omega
      -- Every edge connects a colored vertex to an uncolored vertex.
      have hbip : ∀ e ∈ F, ∀ a b, G.ends e = s(a, b) → (ColoredV a ↔ ¬ ColoredV b) := by
        intro e he a b hends
        constructor
        · intro ha hb; exact hcase1 e he a b hends ha hb
        · intro hnb; exact (h5 e he a b hends).resolve_right hnb
      -- Build a simple graph `HF` on `V` from the edges in `F` (which has no 2-cycles!).
      let HF : SimpleGraph V := (G.restrictFinset F).toSimpleGraph (restrictFinset_isLoopless hloop F)
      have hHF_adj : ∀ u v, HF.Adj u v ↔ ∃ e ∈ F, G.ends e = s(u, v) := by
        intro u v
        constructor
        · rintro ⟨⟨e, heF⟩, hends⟩; exact ⟨e, heF, hends⟩
        · rintro ⟨e, heF, hends⟩; exact ⟨⟨e, heF⟩, hends⟩
      have hHF_deg : ∀ v, HF.degree v = degF v := by
        intro v
        rw [← HF.card_neighborFinset_eq_degree]
        dsimp only [degF]
        refine Finset.card_bij (fun w hw => ((hHF_adj v w).mp ((HF.mem_neighborFinset v w).mp hw)).choose)
          ?_ ?_ ?_
        · intro w hw
          have hspec := ((hHF_adj v w).mp ((HF.mem_neighborFinset v w).mp hw)).choose_spec
          exact Finset.mem_filter.mpr ⟨hspec.1, hspec.2.symm ▸ Sym2.mem_mk_left v w⟩
        · intro w₁ hw₁ w₂ hw₂ heq
          have h1 := ((hHF_adj v w₁).mp ((HF.mem_neighborFinset v w₁).mp hw₁)).choose_spec.2
          have h2 := ((hHF_adj v w₂).mp ((HF.mem_neighborFinset v w₂).mp hw₂)).choose_spec.2
          rw [heq] at h1
          have hs := h1.symm.trans h2
          rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h (HF.ne_of_adj ((HF.mem_neighborFinset v w₂).mp hw₂))
        · intro e he
          obtain ⟨heF, hv⟩ := Finset.mem_filter.mp he
          obtain ⟨w, hends⟩ := G.ends_eq_otherEnd_any hv
          have hw_nb : w ∈ HF.neighborFinset v :=
            (HF.mem_neighborFinset v w).mpr ((hHF_adj v w).mpr ⟨e, heF, hends⟩)
          refine ⟨w, hw_nb, ?_⟩
          have hspec := ((hHF_adj v w).mp ((HF.mem_neighborFinset v w).mp hw_nb)).choose_spec
          by_contra hne
          exact hno_2cyc _ hspec.1 e heF hne (hspec.2.trans hends.symm)
      -- Pick an arbitrary edge `e₀ ∈ F` and look at the connected component `K` of its endpoint in `HF`.
      obtain ⟨e₀, he₀⟩ := Finset.ne_empty_iff_nonempty.mp hFempty
      obtain ⟨v₀, hv₀_mem⟩ : ∃ v₀, v₀ ∈ G.ends e₀ := by
        induction h : G.ends e₀ using Sym2.ind with | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
      let comp := HF.connectedComponentMk v₀
      let Hc : SimpleGraph comp.supp := HF.induce comp.supp
      have hHc_conn : Hc.Connected := by
        have hne : Nonempty comp.supp := ⟨⟨v₀, rfl⟩⟩
        refine ⟨fun x y => ?_⟩
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp (x.2.trans y.2.symm)
        have hp_mem : ∀ z ∈ p.support, z ∈ comp.supp := fun z hz =>
          (SimpleGraph.ConnectedComponent.eq.mpr (p.takeUntil z hz).reachable.symm).trans x.2
        exact ⟨p.induce comp.supp hp_mem⟩
      have hHc_deg2 : ∀ u : comp.supp, Hc.degree u = 2 := by
        intro u
        have hdeg_u : HF.degree u.1 = 2 := by
          rw [hHF_deg]
          by_cases huv : u.1 = v₀
          · rw [huv]; exact hdeg_all2 e₀ he₀ v₀ hv₀_mem
          · obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp u.2
            generalize ha_eq : u.1 = a at p huv
            cases p with
            | nil => exact absurd rfl huv
            | @cons _ w _ huw _ =>
              obtain ⟨e, heF, hends⟩ := (hHF_adj a w).mp huw
              exact hdeg_all2 e heF a (hends ▸ Sym2.mem_mk_left _ _)
        rw [← Hc.card_neighborFinset_eq_degree, ← hdeg_u, ← HF.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun w _ => w.1)
          (fun w hw => (HF.mem_neighborFinset u.1 w.1).mpr ((Hc.mem_neighborFinset u w).mp hw))
          (fun _ _ _ _ h => Subtype.ext h)
          (fun w hw => ?_)
        have hadj : HF.Adj u.1 w := (HF.mem_neighborFinset u.1 w).mp hw
        have hw_supp : w ∈ comp.supp :=
          (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans u.2
        exact ⟨⟨w, hw_supp⟩, (Hc.mem_neighborFinset u ⟨w, hw_supp⟩).mpr hadj, rfl⟩
      -- By `connected_maxDegree_le_two_structure`, `Hc` is a cycle of length `m ≥ 3`!
      have hHc_cyc : ∃ (m : ℕ) (_ : 3 ≤ m) (p : Fin m ≃ comp.supp),
          ∀ i j : Fin m, Hc.Adj (p i) (p j) ↔
            (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val := by
        rcases TotalColoring.connected_maxDegree_le_two_structure Hc hHc_conn
            (fun u => (hHc_deg2 u).le) with h1 | ⟨m, hm, p, hpath⟩ | hcyc
        · exfalso
          have h0 := hHc_deg2 ⟨v₀, rfl⟩
          have hle : Hc.degree ⟨v₀, rfl⟩ < Fintype.card comp.supp := Hc.degree_lt_card_verts _
          omega
        · exfalso
          have h0 := hHc_deg2 (p ⟨0, by omega⟩)
          have hsub : Hc.neighborFinset (p ⟨0, by omega⟩) ⊆ {p ⟨1, by omega⟩} := by
            intro w hw
            have hadj := (hpath ⟨0, by omega⟩ (p.symm w)).mp
              (by simpa using (Hc.mem_neighborFinset _ _).mp hw)
            simp only [Finset.mem_singleton]
            rcases hadj with h | h
            · have : p.symm w = ⟨1, by omega⟩ := Fin.ext (by dsimp at h ⊢; omega)
              rw [← this, p.apply_symm_apply]
            · dsimp at h; omega
          have := Finset.card_le_card hsub
          rw [Hc.card_neighborFinset_eq_degree, Finset.card_singleton] at this
          omega
        · exact hcyc
      obtain ⟨m, hm3, p, hcyc⟩ := hHc_cyc
      -- Every edge of the cycle alternates `ColoredV`, so `m` is even!
      have hp_bip : ∀ i : Fin m, ColoredV (p i).1 ↔ ¬ ColoredV (p ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩).1 := by
        intro i
        have hadj : HF.Adj (p i).1 (p ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩).1 :=
          (hcyc i ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩).mpr (Or.inl rfl)
        obtain ⟨e, heF, hends⟩ := (hHF_adj _ _).mp hadj
        exact hbip e heF _ _ hends
      have hm_even : m % 2 = 0 := by
        have halt : ∀ t : ℕ, (ht : t < m) →
            (t % 2 = 0 → (ColoredV (p ⟨t, ht⟩).1 ↔ ColoredV (p ⟨0, by omega⟩).1)) ∧
            (t % 2 = 1 → (ColoredV (p ⟨t, ht⟩).1 ↔ ¬ ColoredV (p ⟨0, by omega⟩).1)) := by
          intro t
          induction t with
          | zero => intro _; exact ⟨fun _ => Iff.rfl, fun h => by omega⟩
          | succ t ih =>
            intro ht
            obtain ⟨he, ho⟩ := ih (by omega)
            have hstep := hp_bip ⟨t, by omega⟩
            have hmod : (t + 1) % m = t + 1 := Nat.mod_eq_of_lt ht
            have hidx : (⟨(t + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨t + 1, ht⟩ := Fin.ext hmod
            rw [hidx] at hstep
            constructor
            · intro h0
              have h1 : t % 2 = 1 := by omega
              have h2 := ho h1
              tauto
            · intro h1
              have h0 : t % 2 = 0 := by omega
              have h2 := he h0
              tauto
        have hlast := hp_bip ⟨m - 1, by omega⟩
        have hmod : (m - 1 + 1) % m = 0 := by
          have : m - 1 + 1 = m := by omega
          rw [this, Nat.mod_self]
        have hidx : (⟨(m - 1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hmod
        rw [hidx] at hlast
        by_contra hodd
        have h1 : (m - 1) % 2 = 0 := by omega
        have h2 := (halt (m - 1) (by omega)).1 h1
        tauto
      -- Shift `p` by `1` if needed so `ColoredV (p 0)` holds (hence even indices are colored, odd are not).
      obtain ⟨q, hq_cyc, hq0_col⟩ : ∃ q : Fin m ≃ comp.supp,
          (∀ i j : Fin m, Hc.Adj (q i) (q j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) ∧
          ColoredV (q ⟨0, by omega⟩).1 := by
        by_cases h0 : ColoredV (p ⟨0, by omega⟩).1
        · exact ⟨p, hcyc, h0⟩
        · let rot : Fin m ≃ Fin m :=
            { toFun := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
              invFun := fun i => ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
              left_inv := fun i => Fin.ext (by
                dsimp only
                have hi := i.isLt
                by_cases hlt : i.val + 1 < m
                · rw [Nat.mod_eq_of_lt hlt]
                  have : i.val + 1 + m - 1 = i.val + m := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
                · have him : i.val + 1 = m := by omega
                  rw [him, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega)
              right_inv := fun i => Fin.ext (by
                dsimp only
                have hi := i.isLt
                have : ((i.val + m - 1) % m + 1) % m = (i.val + m) % m := by
                  rw [Nat.mod_add_mod]; congr 1; omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]) }
          refine ⟨rot.trans p, fun i j => ?_, ?_⟩
          · rw [Equiv.trans_apply, Equiv.trans_apply, hcyc]
            have hstep : ∀ a b : Fin m, ((rot a).val + 1) % m = (rot b).val ↔ (a.val + 1) % m = b.val := by
              intro a b
              have ha := a.isLt; have hb := b.isLt
              dsimp only [rot]
              constructor
              · intro h
                have h2 : ((a.val + 1) % m + 1) % m = (b.val + 1) % m := h
                by_cases h1 : (a.val + 1) % m + 1 < m <;> by_cases h2' : b.val + 1 < m
                · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2'] at h2; omega
                · have hb1 : b.val + 1 = m := by omega
                  rw [Nat.mod_eq_of_lt h1, hb1, Nat.mod_self] at h2; omega
                · have ha1 : (a.val + 1) % m + 1 = m := by
                    have := Nat.mod_lt (a.val + 1) (by omega : 0 < m); omega
                  rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt h2'] at h2; omega
                · have ha1 : (a.val + 1) % m + 1 = m := by
                    have := Nat.mod_lt (a.val + 1) (by omega : 0 < m); omega
                  omega
              · intro h
                change ((a.val + 1) % m + 1) % m = (b.val + 1) % m
                rw [h]
            exact or_congr (hstep i j) (hstep j i)
          · have h1 := (hp_bip ⟨0, by omega⟩).not.mp h0
            simpa [rot] using not_not.mp h1
      have hq_bip : ∀ i : Fin m, ColoredV (q i).1 ↔ i.val % 2 = 0 := by
        have hstep_bip : ∀ i : Fin m,
            ColoredV (q i).1 ↔ ¬ ColoredV (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩).1 := by
          intro i
          have hadj : HF.Adj (q i).1 (q ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩).1 :=
            (hq_cyc i ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩).mpr (Or.inl rfl)
          obtain ⟨e, heF, hends⟩ := (hHF_adj _ _).mp hadj
          exact hbip e heF _ _ hends
        intro i
        have hrec : ∀ t : ℕ, (ht : t < m) → (ColoredV (q ⟨t, ht⟩).1 ↔ t % 2 = 0) := by
          intro t
          induction t with
          | zero => intro _; simpa using hq0_col
          | succ t ih =>
            intro ht
            have h1 := ih (by omega)
            have h2 := hstep_bip ⟨t, by omega⟩
            have hmod : (t + 1) % m = t + 1 := Nat.mod_eq_of_lt ht
            have hidx : (⟨(t + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨t + 1, ht⟩ := Fin.ext hmod
            rw [hidx] at h2
            have hpar : (t + 1) % 2 = 0 ↔ t % 2 ≠ 0 := by omega
            tauto
        exact hrec i.val i.isLt
      -- Colors of even vertices `q(2j)`:
      let k := m / 2
      have hmk : 2 * k = m := by omega
      have hk2 : 2 ≤ k := by omega
      have hv_even_col : ∀ j : Fin k, ∃ c : Fin 3, fv (q ⟨2 * j.val, by omega⟩).1 = some c := fun j =>
        Option.isSome_iff_exists.mp ((hq_bip ⟨2 * j.val, by omega⟩).mpr (by dsimp; omega))
      choose colV hcolV using hv_even_col
      -- Construct directional edge coloring `fe_dir : Fin m → Fin 3` of the even cycle!
      -- Edge `i` connects `q(i)` and `q((i + 1) % m)`:
      --   if `i` even (`i = 2j`), its colored endpoint is `q(2j)` with color `colV j`;
      --   if `i` odd (`i = 2j + 1`), its colored endpoint is `q((2j + 2) % m)` with color `colV ((j + 1) % k)`.
      have hex_dir : ∃ fe_dir : Fin m → Fin 3,
          (∀ i : Fin m, fe_dir i ≠ fe_dir ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) ∧
          (∀ j : Fin k, fe_dir ⟨2 * j.val, by omega⟩ ≠ colV j) ∧
          (∀ j : Fin k, fe_dir ⟨(2 * j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ ≠ colV j) := by
        by_cases hall : ∀ j : Fin k, colV j = colV ⟨0, by omega⟩
        · let c₀ := colV ⟨0, by omega⟩
          let c₁ : Fin 3 := ⟨(c₀.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
          let c₂ : Fin 3 := ⟨(c₀.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
          have hc12 : c₁ ≠ c₂ := by intro h; have := congrArg Fin.val h; dsimp [c₁, c₂] at this; omega
          have hc10 : c₁ ≠ c₀ := by intro h; have := congrArg Fin.val h; dsimp [c₁] at this; omega
          have hc20 : c₂ ≠ c₀ := by intro h; have := congrArg Fin.val h; dsimp [c₂] at this; omega
          refine ⟨fun i => if i.val % 2 = 0 then c₁ else c₂, ?_, ?_, ?_⟩
          · intro i; have hi := i.isLt
            by_cases hlt : i.val + 1 < m
            · simp only [Nat.mod_eq_of_lt hlt]
              split_ifs <;> first | exact hc12 | exact hc12.symm | omega
            · have him : i.val + 1 = m := by omega
              simp only [him, Nat.mod_self]
              split_ifs <;> first | exact hc12.symm | omega
          · intro j; rw [hall j]; simp only [Nat.mul_mod_right, ↓reduceIte]; exact hc10
          · intro j; rw [hall j]
            have hj_lt := j.isLt
            have hodd : (2 * j.val + m - 1) % m % 2 = 1 := by
              by_cases hj0 : j.val = 0
              · rw [hj0, mul_zero, zero_add]
                have hlt : m - 1 < m := by omega
                rw [Nat.mod_eq_of_lt hlt]; omega
              · have hsub : 2 * j.val + m - 1 = (2 * j.val - 1) + m := by omega
                have hlt : 2 * j.val - 1 < m := by omega
                rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]; omega
            simp only [hodd, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; exact hc20
        · -- Some `r : Fin k` has `colV r ≠ colV ((r + 1) % k)`!
          have hex_r : ∃ r : Fin k, colV r ≠ colV ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
            by_contra h; push Not at h; apply hall; intro j
            have hrec : ∀ t (ht : t < k), colV ⟨t, ht⟩ = colV ⟨0, by omega⟩ := by
              intro t; induction t with
              | zero => intro _; rfl
              | succ t ih =>
                intro ht
                have h1 := h ⟨t, by omega⟩
                have hidx : (⟨(t + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨t + 1, ht⟩ :=
                  Fin.ext (Nat.mod_eq_of_lt ht)
                rw [hidx] at h1
                exact h1.symm.trans (ih (by omega))
            exact hrec j.val j.isLt
          obtain ⟨r, hr⟩ := hex_r
          -- Walk greedily starting from edge `e_start := (2r + 1)` with color `colV r`!
          -- Wait: edge `2r + 1` connects `q(2r + 1)` (uncolored) to `q((2r + 2) % m)` (color `colV ((r + 1) % k) ≠ colV r`)!
          let startIdx : ℕ := 2 * r.val + 1
          have hstart_lt : startIdx < m := by omega
          -- Forbidden vertex color on edge `i`: `colV (i / 2)` if `i` even, `colV (((i + 1) % m) / 2)` if `i` odd.
          let forbE (i : Fin m) : Fin 3 :=
            if i.val % 2 = 0 then colV ⟨i.val / 2, by omega⟩
            else colV ⟨((i.val + 1) % m) / 2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m); omega⟩
          let idx (t : ℕ) : Fin m := ⟨(startIdx + t) % m, Nat.mod_lt _ (by omega)⟩
          let col : ℕ → Fin 3 :=
            Nat.rec (colV r) (fun t prev => thirdFin3 (forbE (idx (t + 1))) prev)
          have hcol_ne_forb : ∀ t, t < m → col t ≠ forbE (idx t) := by
            intro t _
            cases t with
            | zero =>
              change colV r ≠ forbE ⟨(startIdx + 0) % m, _⟩
              dsimp only [forbE]
              have hmod : (startIdx + 0) % m = startIdx := Nat.mod_eq_of_lt hstart_lt
              have hodd : startIdx % 2 = 1 := by omega
              simp only [hmod, hodd, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
              have hidx : (⟨(startIdx + 1) % m / 2, by have := Nat.mod_lt (startIdx + 1) (by omega : 0 < m); omega⟩ : Fin k) =
                  ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
                apply Fin.ext; dsimp only [startIdx]
                by_cases hlt : r.val + 1 < k
                · rw [Nat.mod_eq_of_lt (by omega : 2 * r.val + 1 + 1 < m), Nat.mod_eq_of_lt hlt]; omega
                · have hlast : r.val + 1 = k := by omega
                  have hm' : 2 * r.val + 1 + 1 = m := by omega
                  rw [hm', Nat.mod_self, hlast, Nat.mod_self]
              rw [hidx]; exact hr
            | succ t => exact (thirdFin3_ne _ _).1
          have hcol_ne_prev : ∀ t, col (t + 1) ≠ col t := fun t => (thirdFin3_ne _ _).2
          have hidx_last : idx (m - 1) = ⟨2 * r.val, by omega⟩ := by
            apply Fin.ext; dsimp only [idx, startIdx]
            have : 2 * r.val + 1 + (m - 1) = 2 * r.val + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          let tOf (i : Fin m) : ℕ := (i.val + m - startIdx) % m
          have htOf_lt : ∀ i, tOf i < m := fun i => Nat.mod_lt _ (by omega)
          have hidx_tOf : ∀ i, idx (tOf i) = i := by
            intro i; apply Fin.ext; dsimp only [idx, tOf]
            calc (startIdx + (i.val + m - startIdx) % m) % m
                = (startIdx + (i.val + m - startIdx)) % m := Nat.add_mod_mod _ _ _
              _ = (i.val + m) % m := by congr 1; omega
              _ = i.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          refine ⟨fun i => col (tOf i), ?_, ?_, ?_⟩
          · intro i
            set j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
            have htj : tOf j = (tOf i + 1) % m := by
              dsimp only [tOf, j]
              have hi := i.isLt
              by_cases hlt : i.val + 1 < m
              · rw [Nat.mod_eq_of_lt hlt]
                have hstep : i.val + 1 + m - startIdx = (i.val + m - startIdx) + 1 := by omega
                rw [hstep, ← Nat.mod_add_mod]
              · have hlast : i.val + 1 = m := by omega
                rw [hlast, Nat.mod_self]
                have hstep : (i.val + m - startIdx) + 1 = (0 + m - startIdx) + m := by omega
                calc (0 + m - startIdx) % m
                    = ((0 + m - startIdx) + m) % m := (Nat.add_mod_right _ _).symm
                  _ = ((i.val + m - startIdx) + 1) % m := by rw [← hstep]
                  _ = ((i.val + m - startIdx) % m + 1) % m := (Nat.mod_add_mod _ _ _).symm
            change col (tOf i) ≠ col (tOf j)
            rw [htj]
            by_cases hlt : tOf i + 1 < m
            · rw [Nat.mod_eq_of_lt hlt]; exact (hcol_ne_prev (tOf i)).symm
            · have hti : tOf i = m - 1 := by have := htOf_lt i; omega
              rw [hti]
              have hmod : (m - 1 + 1) % m = 0 := by
                have hadd : m - 1 + 1 = m := by omega
                rw [hadd, Nat.mod_self]
              rw [hmod]
              have h1 := hcol_ne_forb (m - 1) (by omega)
              rw [hidx_last] at h1
              dsimp only [forbE] at h1
              simp only [Nat.mul_mod_right, ↓reduceIte] at h1
              have hr_lt := r.isLt
              have hr_eq : (⟨2 * r.val / 2, by omega⟩ : Fin k) = r := Fin.ext (by dsimp only; omega)
              rw [hr_eq] at h1
              exact h1
          · intro j
            have hj_lt := j.isLt
            have h1 := hcol_ne_forb (tOf ⟨2 * j.val, by omega⟩) (htOf_lt _)
            rw [hidx_tOf] at h1
            dsimp only [forbE] at h1
            simp only [Nat.mul_mod_right, ↓reduceIte] at h1
            have hj_eq : (⟨2 * j.val / 2, by omega⟩ : Fin k) = j := Fin.ext (by dsimp only; omega)
            rwa [hj_eq] at h1
          · intro j
            have hj_lt := j.isLt
            have h1 := hcol_ne_forb (tOf ⟨(2 * j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩) (htOf_lt _)
            rw [hidx_tOf] at h1
            dsimp only [forbE] at h1
            have hodd : (2 * j.val + m - 1) % m % 2 = 1 := by
              by_cases hj0 : j.val = 0
              · rw [hj0, mul_zero, zero_add]
                have hlt : m - 1 < m := by omega
                rw [Nat.mod_eq_of_lt hlt]; omega
              · have hsub : 2 * j.val + m - 1 = (2 * j.val - 1) + m := by omega
                have hlt : 2 * j.val - 1 < m := by omega
                rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]; omega
            simp only [hodd, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at h1
            have hmod : ((2 * j.val + m - 1) % m + 1) % m = 2 * j.val := by
              rw [Nat.mod_add_mod]
              have hadd : 2 * j.val + m - 1 + 1 = 2 * j.val + m := by omega
              rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hj_eq : (⟨((2 * j.val + m - 1) % m + 1) % m / 2,
                by have := Nat.mod_lt ((2 * j.val + m - 1) % m + 1) (by omega : 0 < m); omega⟩ : Fin k) = j := by
              apply Fin.ext; dsimp only; rw [hmod]; omega
            rwa [hj_eq] at h1
      obtain ⟨fe_dir, hfe_adj, hfe_even, hfe_odd⟩ := hex_dir
      -- Partition `F` into `FC` (edges with endpoints in `comp.supp`) and `F_rest := F \ FC`.
      let FC : Finset E := F.filter fun e => ∀ w ∈ G.ends e, w ∈ comp.supp
      have hFC_mem_iff : ∀ e ∈ F, e ∈ FC ↔ ∃ w ∈ G.ends e, w ∈ comp.supp := by
        intro e heF
        constructor
        · intro heC
          induction h : G.ends e using Sym2.ind with
          | _ a b => exact ⟨a, Sym2.mem_mk_left a b, (Finset.mem_filter.mp heC).2 a (h ▸ Sym2.mem_mk_left a b)⟩
        · rintro ⟨w, hw, hw_supp⟩
          refine Finset.mem_filter.mpr ⟨heF, fun u hu => ?_⟩
          by_cases huw : u = w
          · exact huw ▸ hw_supp
          · obtain ⟨x, hx_ends⟩ := G.ends_eq_otherEnd_any hw
            rw [hx_ends, Sym2.mem_iff] at hu
            have hux : u = x := hu.resolve_left huw
            have hadj : HF.Adj w u := (hHF_adj w u).mpr ⟨e, heF, hux ▸ hx_ends⟩
            exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans hw_supp
      have he₀_in_FC : e₀ ∈ FC := (hFC_mem_iff e₀ he₀).mpr ⟨v₀, hv₀_mem, rfl⟩
      let F_rest : Finset E := F \ FC
      have hrest_lt : F_rest.card < n := by
        rw [← hFcard]
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
        exact ⟨e₀, he₀, fun h => (Finset.mem_sdiff.mp h).2 he₀_in_FC⟩
      obtain ⟨fe_rest, hfe_rest⟩ := ih F_rest.card hrest_lt F_rest rfl
      -- Define coloring of `FC` via `fe_dir`:
      have hnotboth : ∀ i j : Fin m, ¬ ((i.val + 1) % m = j.val ∧ (j.val + 1) % m = i.val) := by
        intro i j ⟨h1, h2⟩; have hi := i.isLt; have hj := j.isLt
        by_cases h1' : i.val + 1 < m <;> by_cases h2' : j.val + 1 < m
        · rw [Nat.mod_eq_of_lt h1'] at h1; rw [Nat.mod_eq_of_lt h2'] at h2; omega
        · have hj1 : j.val + 1 = m := by omega
          rw [hj1, Nat.mod_self] at h2; rw [Nat.mod_eq_of_lt h1'] at h1; omega
        · have hi1 : i.val + 1 = m := by omega
          rw [hi1, Nat.mod_self] at h1; rw [Nat.mod_eq_of_lt h2'] at h2; omega
        · have hi1 : i.val + 1 = m := by omega
          rw [hi1, Nat.mod_self] at h1; omega
      let fe_sym (i j : Fin m) : Fin 3 :=
        if (i.val + 1) % m = j.val ∧ (j.val + 1) % m ≠ i.val then fe_dir i
        else if (j.val + 1) % m = i.val ∧ (i.val + 1) % m ≠ j.val then fe_dir j
        else 0
      have hsym : ∀ i j, fe_sym i j = fe_sym j i := fun i j => by
        dsimp only [fe_sym]; split_ifs <;> tauto
      let feC (e : {e : E // e ∈ FC}) : Fin 3 :=
        Sym2.lift ⟨fun u v => fe_sym (q.symm u) (q.symm v), fun _ _ => hsym _ _⟩
          (sym2Subtype (G.ends e.1) (Finset.mem_filter.mp e.2).2)
      have hfeC_canon : ∀ (e : {e : E // e ∈ FC}) (v : V) (hv : v ∈ G.ends e.1),
          ∃ i j : Fin m, (i.val + 1) % m = j.val ∧
            (q i = ⟨v, (Finset.mem_filter.mp e.2).2 v hv⟩ ∨
             q j = ⟨v, (Finset.mem_filter.mp e.2).2 v hv⟩) ∧
            G.ends e.1 = s((q i).1, (q j).1) ∧ feC e = fe_dir i := by
        intro e v hv
        set s' := sym2Subtype (G.ends e.1) (Finset.mem_filter.mp e.2).2
        have hmap : s'.map Subtype.val = G.ends e.1 := sym2Subtype_map_val _ _
        induction hs' : s' using Sym2.ind with
        | _ a b =>
          have hends : G.ends e.1 = s(a.1, b.1) := by rw [← hmap, hs']; rfl
          have hadj : Hc.Adj a b := (hHF_adj a.1 b.1).mpr ⟨e.1, (Finset.mem_filter.mp e.2).1, hends⟩
          have hc' := (hq_cyc (q.symm a) (q.symm b)).mp (by simpa using hadj)
          have hfe_val : feC e = fe_sym (q.symm a) (q.symm b) := by
            change Sym2.lift _ s' = _; rw [hs']; rfl
          rw [hends, Sym2.mem_iff] at hv
          rcases hc' with hab | hba
          · refine ⟨q.symm a, q.symm b, hab, ?_, by simpa using hends, ?_⟩
            · rcases hv with h | h
              · left; exact Subtype.ext (by simp [h])
              · right; exact Subtype.ext (by simp [h])
            · rw [hfe_val]; dsimp only [fe_sym]
              have hnb := fun h => hnotboth (q.symm a) (q.symm b) ⟨hab, h⟩
              rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hab, hnb⟩)]
          · refine ⟨q.symm b, q.symm a, hba, ?_, by simpa [Sym2.eq_swap] using hends, ?_⟩
            · rcases hv with h | h
              · right; exact Subtype.ext (by simp [h])
              · left; exact Subtype.ext (by simp [h])
            · rw [hfe_val, hsym]; dsimp only [fe_sym]
              have hnb := fun h => hnotboth (q.symm b) (q.symm a) ⟨hba, h⟩
              rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hba, hnb⟩)]
      let fe : {e : E // e ∈ F} → Fin 3 := fun e =>
        if h : e.1 ∈ FC then feC ⟨e.1, h⟩ else fe_rest ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩
      refine ⟨fe, ?_, ?_⟩
      · intro e₁ e₂ hne ⟨v, hv₁, hv₂⟩
        by_cases h1 : e₁.1 ∈ FC <;> by_cases h2 : e₂.1 ∈ FC
        · dsimp only [fe]
          rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
          obtain ⟨i₁, j₁, hs₁, hv₁', he₁', hfe₁⟩ := hfeC_canon ⟨e₁.1, h1⟩ v hv₁
          obtain ⟨i₂, j₂, hs₂, hv₂', he₂', hfe₂⟩ := hfeC_canon ⟨e₂.1, h2⟩ v hv₂
          rw [hfe₁, hfe₂]
          rcases hv₁' with hi₁ | hj₁ <;> rcases hv₂' with hi₂ | hj₂
          · exfalso
            have hi : i₁ = i₂ := q.injective (hi₁.trans hi₂.symm)
            have hj : j₁ = j₂ := Fin.ext (hs₁.symm.trans (by rw [hi]; exact hs₂))
            exact hno_2cyc e₁.1 e₁.2 e₂.1 e₂.2 (fun h => hne (Subtype.ext h))
              (he₁'.trans (by rw [hi, hj, ← he₂']))
          · have hi_eq : i₁ = j₂ := q.injective (hi₁.trans hj₂.symm)
            have hstep : i₁ = ⟨(i₂.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext (hi_eq ▸ hs₂.symm)
            rw [hstep]; exact (hfe_adj i₂).symm
          · have hj_eq : j₁ = i₂ := q.injective (hj₁.trans hi₂.symm)
            have hstep : i₂ = ⟨(i₁.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext (hj_eq.symm ▸ hs₁.symm)
            rw [hstep]; exact hfe_adj i₁
          · exfalso
            have hj : j₁ = j₂ := q.injective (hj₁.trans hj₂.symm)
            have hi : i₁ = i₂ := by
              have h1l := i₁.isLt; have h2l := i₂.isLt
              have hjeq : j₁.val = j₂.val := congrArg Fin.val hj
              apply Fin.ext
              by_cases ha1 : i₁.val + 1 < m <;> by_cases ha2 : i₂.val + 1 < m
              · rw [Nat.mod_eq_of_lt ha1] at hs₁; rw [Nat.mod_eq_of_lt ha2] at hs₂; omega
              · have : i₂.val + 1 = m := by omega
                rw [this, Nat.mod_self] at hs₂; rw [Nat.mod_eq_of_lt ha1] at hs₁; omega
              · have : i₁.val + 1 = m := by omega
                rw [this, Nat.mod_self] at hs₁; rw [Nat.mod_eq_of_lt ha2] at hs₂; omega
              · omega
            exact hno_2cyc e₁.1 e₁.2 e₂.1 e₂.2 (fun h => hne (Subtype.ext h))
              (he₁'.trans (by rw [hi, hj, ← he₂']))
        · exact absurd ((hFC_mem_iff e₂.1 e₂.2).mpr ⟨v, hv₂, (Finset.mem_filter.mp h1).2 v hv₁⟩) h2
        · exact absurd ((hFC_mem_iff e₁.1 e₁.2).mpr ⟨v, hv₁, (Finset.mem_filter.mp h2).2 v hv₂⟩) h1
        · dsimp only [fe]
          rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
          exact hfe_rest.1 ⟨e₁.1, Finset.mem_sdiff.mpr ⟨e₁.2, h1⟩⟩ ⟨e₂.1, Finset.mem_sdiff.mpr ⟨e₂.2, h2⟩⟩
            (fun h => hne (Subtype.ext (Subtype.mk.inj h))) ⟨v, hv₁, hv₂⟩
      · intro v e hv c hfv
        by_cases h1 : e.1 ∈ FC
        · dsimp only [fe]
          rw [dite_eq_left_of_eq_true (eq_true h1)]
          obtain ⟨i, j, hstep, hv_ij, _, hfe_eq⟩ := hfeC_canon ⟨e.1, h1⟩ v hv
          rw [hfe_eq]
          have hvC : ColoredV v := by simp [ColoredV, hfv]
          rcases hv_ij with hi | hj
          · have hi_even : i.val % 2 = 0 :=
              (hq_bip i).mp (by rw [hi]; exact hvC)
            let j' : Fin k := ⟨i.val / 2, by omega⟩
            have hi_eq : i = ⟨2 * j'.val, by omega⟩ := Fin.ext (by dsimp [j']; omega)
            have hcj : colV j' = c := by
              have h1' := hcolV j'
              have hqv : (q ⟨2 * j'.val, by omega⟩).1 = v := by
                have : q ⟨2 * j'.val, by omega⟩ = q i := congrArg q hi_eq.symm
                rw [this, hi]
              rw [hqv, hfv] at h1'
              exact (Option.some.inj h1').symm
            rw [hi_eq, ← hcj]; exact hfe_even j'
          · have hj_even : j.val % 2 = 0 :=
              (hq_bip j).mp (by rw [hj]; exact hvC)
            let j' : Fin k := ⟨j.val / 2, by omega⟩
            have hj_eq : j = ⟨2 * j'.val, by omega⟩ := Fin.ext (by dsimp [j']; omega)
            have hi_eq : i = ⟨(2 * j'.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext
              dsimp only
              have hi_lt := i.isLt
              have hjv : j.val = 2 * j'.val := congrArg Fin.val hj_eq
              rw [hjv] at hstep
              by_cases hlt : i.val + 1 < m
              · rw [Nat.mod_eq_of_lt hlt] at hstep
                have hadd : 2 * j'.val + m - 1 = i.val + m := by omega
                rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
              · have him : i.val + 1 = m := by omega
                rw [him, Nat.mod_self] at hstep
                rw [← hstep, zero_add, Nat.mod_eq_of_lt (by omega)]
                omega
            have hcj : colV j' = c := by
              have h1' := hcolV j'
              have hqv : (q ⟨2 * j'.val, by omega⟩).1 = v := by
                have : q ⟨2 * j'.val, by omega⟩ = q j := congrArg q hj_eq.symm
                rw [this, hj]
              rw [hqv, hfv] at h1'
              exact (Option.some.inj h1').symm
            rw [hi_eq, ← hcj]; exact hfe_odd j'
        · dsimp only [fe]
          rw [dite_eq_right_of_eq_false (eq_false h1)]
          exact hfe_rest.2 v ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h1⟩⟩ hv c hfv

end Lemma3Proof

end Multigraph
