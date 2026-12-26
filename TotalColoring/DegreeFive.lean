module

public import TotalColoring.Defs
public import TotalColoring.SmallDegree
public import TotalColoring.DegreeFour
public import TotalColoring.FiveRegularColoring
public import Mathlib.Combinatorics.SimpleGraph.Tutte

@[expose] public section

namespace Multigraph

section DegreeFiveHelpers

open Classical

/-! ### Part 1: Finite Permutations and Color-Extension Helpers -/

/-- For any `a, b`, there is a permutation mapping `a ↦ b`. -/
private lemma exists_perm_one {α : Type*} [DecidableEq α] (a b : α) :
    ∃ σ : Equiv.Perm α, σ a = b :=
  ⟨Equiv.swap a b, Equiv.swap_apply_left a b⟩

/-- For distinct `a₁ ≠ a₂` and distinct `b₁ ≠ b₂`, there is a permutation mapping `a₁ ↦ b₁, a₂ ↦ b₂`. -/
private lemma exists_perm_two {α : Type*} [DecidableEq α] {a₁ a₂ b₁ b₂ : α}
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    ∃ σ : Equiv.Perm α, σ a₁ = b₁ ∧ σ a₂ = b₂ := by
  let σ₁ : Equiv.Perm α := Equiv.swap a₁ b₁
  have h1 : σ₁ a₁ = b₁ := Equiv.swap_apply_left a₁ b₁
  have h2ne : σ₁ a₂ ≠ b₁ := fun h => ha (σ₁.injective (h1.trans h.symm))
  refine ⟨Equiv.swap (σ₁ a₂) b₂ * σ₁, ?_, ?_⟩
  · change Equiv.swap (σ₁ a₂) b₂ (σ₁ a₁) = b₁
    rw [h1, Equiv.swap_apply_of_ne_of_ne h2ne.symm hb]
  · change Equiv.swap (σ₁ a₂) b₂ (σ₁ a₂) = b₂
    exact Equiv.swap_apply_left _ _

/-- For pairwise distinct `a₁, a₂, a₃` and `b₁, b₂, b₃`, there is a permutation mapping `aᵢ ↦ bᵢ`. -/
private lemma exists_perm_three {α : Type*} [DecidableEq α] {a₁ a₂ a₃ b₁ b₂ b₃ : α}
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
    (hb12 : b₁ ≠ b₂) (hb13 : b₁ ≠ b₃) (hb23 : b₂ ≠ b₃) :
    ∃ σ : Equiv.Perm α, σ a₁ = b₁ ∧ σ a₂ = b₂ ∧ σ a₃ = b₃ := by
  obtain ⟨σ₂, h1, h2⟩ := exists_perm_two ha12 hb12
  have h3ne1 : σ₂ a₃ ≠ b₁ := fun h => ha13 (σ₂.injective (h1.trans h.symm))
  have h3ne2 : σ₂ a₃ ≠ b₂ := fun h => ha23 (σ₂.injective (h2.trans h.symm))
  refine ⟨Equiv.swap (σ₂ a₃) b₃ * σ₂, ?_, ?_, ?_⟩
  · change Equiv.swap (σ₂ a₃) b₃ (σ₂ a₁) = b₁
    rw [h1, Equiv.swap_apply_of_ne_of_ne h3ne1.symm hb13]
  · change Equiv.swap (σ₂ a₃) b₃ (σ₂ a₂) = b₂
    rw [h2, Equiv.swap_apply_of_ne_of_ne h3ne2.symm hb23]
  · change Equiv.swap (σ₂ a₃) b₃ (σ₂ a₃) = b₃
    exact Equiv.swap_apply_left _ _

private lemma perm_inv_apply_self {α : Type*} (σ : Equiv.Perm α) (x : α) : σ⁻¹ (σ x) = x :=
  σ.symm_apply_apply x

private lemma perm_apply_inv_self {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

/-- Extend any injection from a `Finset` into a `Fintype` to a permutation of the whole type. -/
private lemma exists_perm_extending_finset {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (f : α → α) (hf : Set.InjOn f S) :
    ∃ σ : Equiv.Perm α, ∀ x ∈ S, σ x = f x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert a s ha ih =>
    have hfs : Set.InjOn f s := hf.mono (Finset.subset_insert a s)
    obtain ⟨σ₀, hσ₀⟩ := ih hfs
    have hfa_not_img : f a ∉ s.image f := by
      intro hmem
      obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp hmem
      exact ha (hf (Finset.mem_insert_of_mem hx) (Finset.mem_insert_self a s) hfx ▸ hx)
    have hσa_not_img : σ₀ a ∉ s.image f := by
      intro hmem
      obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp hmem
      have h1 : σ₀ x = σ₀ a := (hσ₀ x hx).trans hfx
      exact ha (σ₀.injective h1 ▸ hx)
    refine ⟨Equiv.swap (σ₀ a) (f a) * σ₀, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with hx_eq | hxs
    · rw [hx_eq]
      change Equiv.swap (σ₀ a) (f a) (σ₀ a) = f a
      exact Equiv.swap_apply_left _ _
    · change Equiv.swap (σ₀ a) (f a) (σ₀ x) = f x
      rw [hσ₀ x hxs]
      have hne1 : f x ≠ σ₀ a := fun h => hσa_not_img (h ▸ Finset.mem_image_of_mem f hxs)
      have hne2 : f x ≠ f a := fun h => hfa_not_img (h ▸ Finset.mem_image_of_mem f hxs)
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2

/-- Given `a, b ∈ Fin 7` and subsets `SA ⊆ (Fin 7) \ {a}`, `SB ⊆ (Fin 7) \ {b}` with `|SA| + |SB| ≤ 6`,
there exists a permutation `σ` of `Fin 7` with `σ b = a` and `σ '' SB` disjoint from `SA`. -/
private lemma exists_perm_avoid_sets (a b : Fin 7) (SA SB : Finset (Fin 7))
    (ha : a ∉ SA) (hb : b ∉ SB) (hcard : SA.card + SB.card ≤ 6) :
    ∃ σ : Equiv.Perm (Fin 7), σ b = a ∧ ∀ x ∈ SB, σ x ∉ SA := by
  let T : Finset (Fin 7) := Finset.univ \ insert a SA
  have hT_card : SB.card ≤ T.card := by
    have hsub : insert a SA ⊆ (Finset.univ : Finset (Fin 7)) := Finset.subset_univ _
    have hc : T.card = (Finset.univ : Finset (Fin 7)).card - (insert a SA).card :=
      Finset.card_sdiff_of_subset hsub
    have hia : (insert a SA).card = SA.card + 1 := Finset.card_insert_of_notMem ha
    have hu : (Finset.univ : Finset (Fin 7)).card = 7 := by simp
    omega
  have hne : Nonempty (SB ↪ T) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hT_card)
  obtain ⟨emb⟩ := hne
  let g : Fin 7 → Fin 7 := fun x => if h : x ∈ SB then (emb ⟨x, h⟩).1 else a
  have hg_inj : Set.InjOn g SB := fun x hx y hy hxy => by
    have hx' : x ∈ SB := Finset.mem_coe.mp hx
    have hy' : y ∈ SB := Finset.mem_coe.mp hy
    dsimp only [g] at hxy; simp only [hx', hy', ↓reduceDIte] at hxy
    exact congrArg Subtype.val (emb.injective (Subtype.ext hxy))
  have hg_mem : ∀ x ∈ SB, g x ∈ T := fun x hx => by
    dsimp only [g]; simp only [hx, ↓reduceDIte]; exact (emb ⟨x, hx⟩).2
  let f : Fin 7 → Fin 7 := fun x => if x = b then a else g x
  have hf_inj : Set.InjOn f ((insert b SB : Finset (Fin 7)) : Set (Fin 7)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
    dsimp only [f] at hxy
    rcases hx with hxb | hx <;> rcases hy with hyb | hy
    · exact hxb.trans hyb.symm
    · rw [hxb] at hxy
      simp only [↓reduceIte, show y ≠ b from fun h => hb (h ▸ hy)] at hxy
      exfalso
      have hmemT := hg_mem y hy
      rw [Finset.mem_sdiff] at hmemT
      exact hmemT.2 (hxy ▸ Finset.mem_insert_self a SA)
    · rw [hyb] at hxy
      simp only [↓reduceIte, show x ≠ b from fun h => hb (h ▸ hx)] at hxy
      exfalso
      have hmemT := hg_mem x hx
      rw [Finset.mem_sdiff] at hmemT
      exact hmemT.2 (hxy.symm ▸ Finset.mem_insert_self a SA)
    · have hxb : x ≠ b := fun h => hb (h ▸ hx)
      have hyb : y ≠ b := fun h => hb (h ▸ hy)
      simp only [hxb, hyb, ↓reduceIte] at hxy
      exact hg_inj hx hy hxy
  obtain ⟨σ, hσ⟩ := exists_perm_extending_finset (insert b SB) f hf_inj
  refine ⟨σ, ?_, ?_⟩
  · have := hσ b (Finset.mem_insert_self b SB); simpa [f] using this
  · intro x hx
    have hxb : x ≠ b := fun h => hb (h ▸ hx)
    have h1 := hσ x (Finset.mem_insert_of_mem hx)
    simp only [f, hxb, ↓reduceIte] at h1
    rw [h1]
    have hmemT := hg_mem x hx
    rw [Finset.mem_sdiff] at hmemT
    exact fun hSA => hmemT.2 (Finset.mem_insert_of_mem hSA)

/-! ### Part 2: Tutte's Theorem Bridge for 5-Regular Multigraphs -/

/-- If `H.toSimpleGraph hloop` has a perfect matching, then `H` has a multigraph perfect matching. -/
private lemma exists_multigraph_pm_of_simpleGraph {W F : Type*} [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] {H : Multigraph W F} (hloop : H.IsLoopless)
    {M : (H.toSimpleGraph hloop).Subgraph} (hM : M.IsPerfectMatching) :
    ∃ π : Finset F, H.IsPerfectMatching π := by
  have hex_edge : ∀ s ∈ M.edgeSet, ∃ e : F, H.ends e = s := by
    intro s hs
    induction s using Sym2.ind with
    | _ u v =>
      have hadj : (H.toSimpleGraph hloop).Adj u v := M.adj_sub (M.mem_edgeSet.mp hs)
      exact hadj
  let Mfin : Finset (Sym2 W) := M.edgeSet.toFinset
  let π : Finset F := Mfin.attach.image fun s => Classical.choose (hex_edge s.1 (Set.mem_toFinset.mp s.2))
  refine ⟨π, ?_⟩
  intro v
  obtain ⟨w, hvw, huniq⟩ := hM.1 (hM.2 v)
  have hsw : s(v, w) ∈ M.edgeSet := M.mem_edgeSet.mpr hvw
  have hsw_fin : s(v, w) ∈ Mfin := Set.mem_toFinset.mpr hsw
  let evw : F := Classical.choose (hex_edge s(v, w) hsw)
  have hevw_ends : H.ends evw = s(v, w) := Classical.choose_spec (hex_edge s(v, w) hsw)
  have hmem_pi : evw ∈ π := Finset.mem_image.mpr ⟨⟨s(v, w), hsw_fin⟩, Finset.mem_attach _ _, rfl⟩
  have hv_mem : v ∈ H.ends evw := by rw [hevw_ends]; exact Sym2.mem_mk_left v w
  rw [Finset.card_eq_one]
  refine ⟨evw, ?_⟩
  ext e
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨he_pi, hv_e⟩
    obtain ⟨⟨s, hs_fin⟩, _, rfl⟩ := Finset.mem_image.mp he_pi
    have hs : s ∈ M.edgeSet := Set.mem_toFinset.mp hs_fin
    have hspec : H.ends (Classical.choose (hex_edge s hs)) = s := Classical.choose_spec (hex_edge s hs)
    rw [hspec] at hv_e
    have hs_eq : s = s(v, w) := by
      induction s using Sym2.ind with
      | _ a b =>
        have hab : M.Adj a b := M.mem_edgeSet.mp hs
        rw [Sym2.mem_iff] at hv_e
        rcases hv_e with rfl | rfl
        · rw [huniq b hab]
        · rw [huniq a hab.symm, Sym2.eq_swap]
    subst hs_eq; rfl
  · rintro rfl
    exact ⟨hmem_pi, hv_mem⟩

/-- Every finite loopless 5-regular multigraph with no perfect matching contains three
pairwise disjoint, mutually non-adjacent odd vertex subsets `C₁, C₂, C₃`, each with
cut size `1` or `3`. -/
private lemma five_regular_tutte_three_cuts {W F : Type*} [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] (H : Multigraph W F) (hloop : H.IsLoopless)
    (hreg : H.IsRegularOfDegree 5) (hnoPM : ∀ π : Finset F, ¬ H.IsPerfectMatching π) :
    ∃ C₁ C₂ C₃ : Finset W,
      Disjoint C₁ C₂ ∧ Disjoint C₁ C₃ ∧ Disjoint C₂ C₃ ∧
      (∀ e : F, ∀ a ∈ C₁, ∀ b ∈ C₂, H.ends e ≠ s(a, b)) ∧
      (∀ e : F, ∀ a ∈ C₁, ∀ b ∈ C₃, H.ends e ≠ s(a, b)) ∧
      (∀ e : F, ∀ a ∈ C₂, ∀ b ∈ C₃, H.ends e ≠ s(a, b)) ∧
      Odd C₁.card ∧ Odd C₂.card ∧ Odd C₃.card ∧
      ((H.cutEdges C₁).card = 1 ∨ (H.cutEdges C₁).card = 3) ∧
      ((H.cutEdges C₂).card = 1 ∨ (H.cutEdges C₂).card = 3) ∧
      ((H.cutEdges C₃).card = 1 ∨ (H.cutEdges C₃).card = 3) := by
  let S := H.toSimpleGraph hloop
  have hnoM : ¬ ∃ M : S.Subgraph, M.IsPerfectMatching := by
    rintro ⟨M, hM⟩
    obtain ⟨π, hπ⟩ := exists_multigraph_pm_of_simpleGraph hloop hM
    exact hnoPM π hπ
  have hviol : ∃ u : Set W, S.IsTutteViolator u := by
    by_contra hall; push Not at hall
    exact hnoM (SimpleGraph.tutte.mpr hall)
  obtain ⟨u, hu⟩ := hviol
  let D := ((⊤ : S.Subgraph).deleteVerts u).coe
  -- Note `D` is a `SimpleGraph {v : W // v ∈ (⊤ : S.Subgraph).verts \ u}`
  let X : Finset W := u.toFinset
  let oc : Finset D.ConnectedComponent := D.oddComponents.toFinset
  have hX_lt_oc : X.card < oc.card := by
    have h1 : u.ncard = X.card := Set.ncard_eq_toFinset_card' u
    have h2 : D.oddComponents.ncard = oc.card := Set.ncard_eq_toFinset_card' D.oddComponents
    rw [← h1, ← h2]
    exact hu
  -- Map each connected component `c : D.ConnectedComponent` to its `Finset W` of vertices
  let VC : D.ConnectedComponent → Finset W :=
    fun c => Finset.univ.filter fun w => ∃ h : w ∈ ((⊤ : S.Subgraph).deleteVerts u).verts, D.connectedComponentMk ⟨w, h⟩ = c
  have hVC_disj_X : ∀ c, Disjoint (VC c) X := by
    intro c
    rw [Finset.disjoint_left]
    intro w hw hwx
    obtain ⟨hdel, _⟩ := (Finset.mem_filter.mp hw).2
    have hwu : w ∈ u := Set.mem_toFinset.mp hwx
    exact hdel.2 hwu
  have hVC_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (VC c₁) (VC c₂) := by
    intro c₁ c₂ hne
    rw [Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨h1d, hc1⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨h2d, hc2⟩ := (Finset.mem_filter.mp h2).2
    exact hne (hc1.symm.trans hc2)
  have hVC_card : ∀ c, (VC c).card = Nat.card c.supp := by
    intro c
    have hbij : (VC c).card = (Finset.univ.filter fun x : ((⊤ : S.Subgraph).deleteVerts u).verts => x ∈ c.supp).card := by
      refine Finset.card_bij (fun w hw => ⟨w, ((Finset.mem_filter.mp hw).2).1⟩) ?_ ?_ ?_
      · intro w hw
        obtain ⟨hdel, hc⟩ := (Finset.mem_filter.mp hw).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
      · intro w₁ _ w₂ _ heq; exact congrArg Subtype.val heq
      · intro x hx
        have hxc : D.connectedComponentMk x = c := (Finset.mem_filter.mp hx).2
        exact ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, hxc⟩, Subtype.ext rfl⟩
    rw [hbij]
    have hnat : Nat.card c.supp = Fintype.card c.supp := Nat.card_eq_fintype_card
    rw [hnat, Fintype.card_subtype]
  have hVC_odd : ∀ c ∈ oc, Odd (VC c).card := by
    intro c hc
    rw [hVC_card c]
    have hc' : c ∈ D.oddComponents := Set.mem_toFinset.mp hc
    exact hc'
  -- Partition of `W` into `X` and all components `VC c`
  have hW_card : Fintype.card W = X.card + ∑ c : D.ConnectedComponent, (VC c).card := by
    have hunion : (Finset.univ : Finset W) = X ∪ Finset.univ.biUnion VC := by
      ext w; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, true_and, true_iff]
      by_cases hwu : w ∈ u
      · exact Or.inl (Set.mem_toFinset.mpr hwu)
      · right
        have hdel : w ∈ ((⊤ : S.Subgraph).deleteVerts u).verts := ⟨trivial, hwu⟩
        exact ⟨D.connectedComponentMk ⟨w, hdel⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdel, rfl⟩⟩
    have hdisj_UX : Disjoint X (Finset.univ.biUnion VC) := by
      rw [Finset.disjoint_right]
      intro w hw
      obtain ⟨c, _, hwc⟩ := Finset.mem_biUnion.mp hw
      exact Finset.disjoint_left.mp (hVC_disj_X c) hwc
    calc Fintype.card W = (Finset.univ : Finset W).card := rfl
      _ = (X ∪ Finset.univ.biUnion VC).card := by rw [hunion]
      _ = X.card + (Finset.univ.biUnion VC).card := Finset.card_union_of_disjoint hdisj_UX
      _ = X.card + ∑ c : D.ConnectedComponent, (VC c).card := by
        rw [Finset.card_biUnion]
        intro c₁ _ c₂ _ hne
        exact hVC_disj c₁ c₂ hne
  -- Parity: `Even (Fintype.card W)` since `5 * |W| = 2 * |F|`
  have hreg' : ∀ v : W, H.degree v = 5 := hreg
  have hW_even : Even (Fintype.card W) := by
    have hsum := H.sum_degree hloop
    have h5 : ∑ v : W, H.degree v = 5 * Fintype.card W := by
      simp only [hreg', Finset.sum_const, Finset.card_univ, smul_eq_mul]; exact mul_comm _ _
    rw [h5] at hsum
    have hodd5 : Odd 5 := ⟨2, rfl⟩
    by_contra hnot
    have hoddW : Odd (Fintype.card W) := Nat.not_even_iff_odd.mp hnot
    have hoddProd : Odd (5 * Fintype.card W) := hodd5.mul hoddW
    rw [hsum] at hoddProd
    exact (Nat.not_even_iff_odd.mpr hoddProd) ⟨Fintype.card F, by omega⟩
  -- Parity of `∑ c, (VC c).card` equals parity of `oc.card`
  have hparity_oc : (∑ c : D.ConnectedComponent, (VC c).card) % 2 = oc.card % 2 := by
    have hsum_mod : (∑ c : D.ConnectedComponent, (VC c).card) % 2 =
        (∑ c : D.ConnectedComponent, (VC c).card % 2) % 2 := by
      rw [Finset.sum_nat_mod]
    rw [hsum_mod]
    have hfilt : ∑ c : D.ConnectedComponent, (VC c).card % 2 = oc.card := by
      have hite : ∀ c : D.ConnectedComponent, (VC c).card % 2 = if c ∈ oc then 1 else 0 := by
        intro c
        by_cases hc : c ∈ oc
        · simp only [hc, ↓reduceIte]
          exact Nat.odd_iff.mp (hVC_odd c hc)
        · simp only [hc, ↓reduceIte]
          have hnotodd : ¬ Odd (VC c).card := by
            rw [hVC_card c]
            intro hodd
            exact hc (Set.mem_toFinset.mpr hodd)
          exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp hnotodd)
      simp_rw [hite]
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext c; simp
    rw [hfilt]
  have hoc_ge : X.card + 2 ≤ oc.card := by
    have hW0 : Fintype.card W % 2 = 0 := Nat.even_iff.mp hW_even
    omega
  -- No edge connects two distinct components `VC c₁` and `VC c₂`, and every cut edge of `VC c` goes to `X`
  have hno_cross : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ e : F, ∀ a ∈ VC c₁, ∀ b ∈ VC c₂, H.ends e ≠ s(a, b) := by
    intro c₁ c₂ hne e a ha b hb he
    obtain ⟨ha_d, hca⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨hb_d, hcb⟩ := (Finset.mem_filter.mp hb).2
    have hadjD : D.Adj ⟨a, ha_d⟩ ⟨b, hb_d⟩ := by
      show ((⊤ : S.Subgraph).deleteVerts u).Adj a b
      exact ⟨ha_d, hb_d, ⟨e, he⟩⟩
    have hreach : D.Reachable ⟨a, ha_d⟩ ⟨b, hb_d⟩ := hadjD.reachable
    have heq : D.connectedComponentMk ⟨a, ha_d⟩ = D.connectedComponentMk ⟨b, hb_d⟩ :=
      SimpleGraph.ConnectedComponent.eq.mpr hreach
    exact hne (hca.symm.trans (heq.trans hcb))
  have hcut_to_X : ∀ c, ∀ e ∈ H.cutEdges (VC c), ∃ x ∈ X, x ∈ H.ends e := by
    intro c e he
    obtain ⟨a, b, hab, ha, hb⟩ := (H.mem_cutEdges (VC c) e).mp he
    by_cases hbu : b ∈ u
    · exact ⟨b, Set.mem_toFinset.mpr hbu, hab ▸ Sym2.mem_mk_right a b⟩
    · exfalso
      obtain ⟨ha_d, hca⟩ := (Finset.mem_filter.mp ha).2
      have hb_d : b ∈ ((⊤ : S.Subgraph).deleteVerts u).verts := ⟨trivial, hbu⟩
      have hadjD : D.Adj ⟨a, ha_d⟩ ⟨b, hb_d⟩ := ⟨ha_d, hb_d, ⟨e, hab⟩⟩
      have hcb : D.connectedComponentMk ⟨b, hb_d⟩ = c :=
        (SimpleGraph.ConnectedComponent.eq.mpr hadjD.symm.reachable).trans hca
      exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_d, hcb⟩)
  -- For each `c ∈ oc`, `(H.cutEdges (VC c)).card` is odd!
  have hcut_odd : ∀ c ∈ oc, Odd (H.cutEdges (VC c)).card := by
    intro c hc
    have hsum := H.sum_subDegree_subset hloop Finset.univ (VC c)
    have h5 : ∑ v ∈ VC c, H.subDegree Finset.univ v = 5 * (VC c).card := by
      simp only [H.subDegree_univ, hreg', Finset.sum_const, smul_eq_mul]; exact mul_comm _ _
    have hcut_eq : H.cutEdgesIn Finset.univ (VC c) = H.cutEdges (VC c) := rfl
    rw [h5, hcut_eq] at hsum
    have hodd5 : Odd (5 * (VC c).card) := Odd.mul ⟨2, rfl⟩ (hVC_odd c hc)
    rw [hsum] at hodd5
    rcases hodd5 with ⟨k, hk⟩
    refine ⟨k - (H.inducedEdgesIn Finset.univ (VC c)).card, by omega⟩
  -- Pairwise disjointness of `H.cutEdges (VC c)` across `c ∈ oc`
  have hcut_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (H.cutEdges (VC c₁)) (H.cutEdges (VC c₂)) := by
    intro c₁ c₂ hne
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨a, b, hab, ha, hb⟩ := (H.mem_cutEdges (VC c₁) e).mp h1
    obtain ⟨x, hx, hxe⟩ := hcut_to_X c₁ e h1
    rw [hab, Sym2.mem_iff] at hxe
    have hbx : b = x := by
      rcases hxe with rfl | rfl
      · exact absurd hx (Finset.disjoint_left.mp (hVC_disj_X c₁) ha)
      · rfl
    obtain ⟨a₂, b₂, hab₂, ha₂, _⟩ := (H.mem_cutEdges (VC c₂) e).mp h2
    have ha₂_in : a₂ ∈ H.ends e := hab₂ ▸ Sym2.mem_mk_left a₂ b₂
    rw [hab, Sym2.mem_iff] at ha₂_in
    rcases ha₂_in with rfl | rfl
    · exact Finset.disjoint_left.mp (hVC_disj c₁ c₂ hne) ha ha₂
    · exact Finset.disjoint_left.mp (hVC_disj_X c₂) ha₂ (hbx ▸ hx)
  -- Sum of cut sizes over `oc` is `≤ 5 * X.card`
  have hsum_cuts_le : ∑ c ∈ oc, (H.cutEdges (VC c)).card ≤ 5 * X.card := by
    rw [← Finset.card_biUnion (fun c₁ _ c₂ _ hne => hcut_disj c₁ c₂ hne)]
    have hsub : oc.biUnion (fun c => H.cutEdges (VC c)) ⊆ X.biUnion (fun x => H.incEdges x) := by
      intro e he
      obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp he
      obtain ⟨x, hx, hxe⟩ := hcut_to_X c e hec
      exact Finset.mem_biUnion.mpr ⟨x, hx, by simp [Multigraph.incEdges, hxe]⟩
    calc (oc.biUnion fun c => H.cutEdges (VC c)).card
        ≤ (X.biUnion fun x => H.incEdges x).card := Finset.card_le_card hsub
      _ ≤ ∑ x ∈ X, (H.incEdges x).card := Finset.card_biUnion_le
      _ = ∑ x ∈ X, H.degree x := by simp [H.card_incEdges]
      _ = 5 * X.card := by simp only [hreg', Finset.sum_const, smul_eq_mul]; exact mul_comm _ _
  -- Counting: `small := oc.filter (fun c => (H.cutEdges (VC c)).card ≤ 3)` has `card ≥ 3`
  let small := oc.filter fun c => (H.cutEdges (VC c)).card ≤ 3
  let large := oc.filter fun c => ¬ ((H.cutEdges (VC c)).card ≤ 3)
  have hpart : small.card + large.card = oc.card := Finset.card_filter_add_card_filter_not _
  have hsum_lb : small.card + 5 * large.card ≤ ∑ c ∈ oc, (H.cutEdges (VC c)).card := by
    have hsplit : ∑ c ∈ oc, (H.cutEdges (VC c)).card =
        (∑ c ∈ small, (H.cutEdges (VC c)).card) + ∑ c ∈ large, (H.cutEdges (VC c)).card :=
      (Finset.sum_filter_add_sum_filter_not oc _ _).symm
    rw [hsplit]
    have h1 : small.card ≤ ∑ c ∈ small, (H.cutEdges (VC c)).card := by
      calc small.card = ∑ _c ∈ small, 1 := by simp
        _ ≤ ∑ c ∈ small, (H.cutEdges (VC c)).card := Finset.sum_le_sum fun c hc => by
            have hodd := hcut_odd c (Finset.mem_filter.mp hc).1
            rcases hodd with ⟨k, hk⟩; omega
    have h5 : 5 * large.card ≤ ∑ c ∈ large, (H.cutEdges (VC c)).card := by
      calc 5 * large.card = ∑ _c ∈ large, 5 := by simp [mul_comm]
        _ ≤ ∑ c ∈ large, (H.cutEdges (VC c)).card := Finset.sum_le_sum fun c hc => by
            have hodd := hcut_odd c (Finset.mem_filter.mp hc).1
            have hgt := (Finset.mem_filter.mp hc).2
            rcases hodd with ⟨k, hk⟩; omega
    omega
  have hsmall_ge3 : 3 ≤ small.card := by omega
  obtain ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, h12, h13, h23⟩ :
      ∃ c₁ ∈ small, ∃ c₂ ∈ small, ∃ c₃ ∈ small, c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ := by
    obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp (by omega : 0 < small.card)
    have h2pos : 0 < (small.erase c₁).card := by rw [Finset.card_erase_of_mem hc₁]; omega
    obtain ⟨c₂, hc₂'⟩ := Finset.card_pos.mp h2pos
    have hc₂ : c₂ ∈ small := Finset.mem_of_mem_erase hc₂'
    have h21 : c₂ ≠ c₁ := (Finset.mem_erase.mp hc₂').1
    have h3pos : 0 < ((small.erase c₁).erase c₂).card := by
      rw [Finset.card_erase_of_mem hc₂', Finset.card_erase_of_mem hc₁]; omega
    obtain ⟨c₃, hc₃'⟩ := Finset.card_pos.mp h3pos
    have hc₃'' : c₃ ∈ small.erase c₁ := Finset.mem_of_mem_erase hc₃'
    exact ⟨c₁, hc₁, c₂, hc₂, c₃, Finset.mem_of_mem_erase hc₃'', h21.symm,
      (Finset.mem_erase.mp hc₃'').1.symm, (Finset.mem_erase.mp hc₃').1.symm⟩
  have h13_cut : ∀ c ∈ small, (H.cutEdges (VC c)).card = 1 ∨ (H.cutEdges (VC c)).card = 3 := by
    intro c hc
    have hodd := hcut_odd c (Finset.mem_filter.mp hc).1
    have hle := (Finset.mem_filter.mp hc).2
    rcases hodd with ⟨k, hk⟩; omega
  exact ⟨VC c₁, VC c₂, VC c₃,
    hVC_disj c₁ c₂ h12, hVC_disj c₁ c₃ h13, hVC_disj c₂ c₃ h23,
    hno_cross c₁ c₂ h12, hno_cross c₁ c₃ h13, hno_cross c₂ c₃ h23,
    hVC_odd c₁ (Finset.mem_filter.mp hc₁).1,
    hVC_odd c₂ (Finset.mem_filter.mp hc₂).1,
    hVC_odd c₃ (Finset.mem_filter.mp hc₃).1,
    h13_cut c₁ hc₁, h13_cut c₂ hc₂, h13_cut c₃ hc₃⟩

/-! ### Part 3: Lemma 7 (3-Edge Cut Conflict Resolution) -/

/-- **Kostochka (1996), Lemma 7:** Suppose `[V₁, V₂]` is a 3-edge cut `{e₁, e₂, e₃}` of `G`
with `eᵢ = (xᵢ, yᵢ)`, `xᵢ ∈ V₁`, `yᵢ ∈ V₂`. Suppose `(fv, fe)` is a 7-coloring of `G` which is
proper except possibly `fv (xᵢ) = fv (yᵢ)` for some `i ∈ {0, 1, 2}`, and satisfies (12):
whenever `fv (xⱼ) = fv (yⱼ)`, `fv (xⱼ) ∉ {fe e₀, fe e₁, fe e₂}`.
Then `G` is 7-total-colorable. -/
private lemma lemma7_three_edge_cut {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : Multigraph V E) (_hloop : G.IsLoopless)
    (V₁ : Finset V) (es : Fin 3 → E) (xs ys : Fin 3 → V)
    (hcut : G.cutEdges V₁ = {es 0, es 1, es 2})
    (hends : ∀ i : Fin 3, G.ends (es i) = s(xs i, ys i))
    (hxs : ∀ i : Fin 3, xs i ∈ V₁) (hys : ∀ i : Fin 3, ys i ∉ V₁)
    (fv : V → Fin 7) (fe : E → Fin 7)
    (hproper_v_noncut : ∀ e : E, e ∉ G.cutEdges V₁ → ∀ u v, G.ends e = s(u, v) → fv u ≠ fv v)
    (hproper_e : ∀ e₁ e₂ : E, e₁ ≠ e₂ → (∃ v, v ∈ G.ends e₁ ∧ v ∈ G.ends e₂) → fe e₁ ≠ fe e₂)
    (hproper_inc : ∀ v : V, ∀ e : E, v ∈ G.ends e → fv v ≠ fe e)
    (h12 : ∀ j : Fin 3, fv (xs j) = fv (ys j) → ∀ k : Fin 3, fv (xs j) ≠ fe (es k)) :
    G.TotalColorable 7 := by
  -- Induction on the number of conflicting indices `j : Fin 3` with `fv (xs j) = fv (ys j)`
  suffices ∀ n : ℕ, ∀ fv' : V → Fin 7, ∀ fe' : E → Fin 7,
      (Finset.univ.filter fun j : Fin 3 => fv' (xs j) = fv' (ys j)).card ≤ n →
      (∀ e : E, e ∉ G.cutEdges V₁ → ∀ u v, G.ends e = s(u, v) → fv' u ≠ fv' v) →
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → (∃ v, v ∈ G.ends e₁ ∧ v ∈ G.ends e₂) → fe' e₁ ≠ fe' e₂) →
      (∀ v : V, ∀ e : E, v ∈ G.ends e → fv' v ≠ fe' e) →
      (∀ j : Fin 3, fv' (xs j) = fv' (ys j) → ∀ k : Fin 3, fv' (xs j) ≠ fe' (es k)) →
      G.TotalColorable 7 by
    exact this 3 fv fe ((Finset.card_filter_le _ _).trans (by simp))
      hproper_v_noncut hproper_e hproper_inc h12
  intro n
  induction n with
  | zero =>
    intro fv' fe' hcard hpv hpe hpi _
    refine ⟨fv', fe', ?_, hpe, hpi⟩
    intro e u v he
    by_cases hcut_e : e ∈ G.cutEdges V₁
    · rw [hcut] at hcut_e
      have hidx : ∃ i : Fin 3, e = es i := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcut_e
        rcases hcut_e with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      obtain ⟨i, rfl⟩ := hidx
      have hne_i : fv' (xs i) ≠ fv' (ys i) := by
        intro heq
        have hmem : i ∈ Finset.univ.filter (fun j : Fin 3 => fv' (xs j) = fv' (ys j)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      rw [hends i, Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne_i
      · exact hne_i.symm
    · exact hpv e hcut_e u v he
  | succ n ih =>
    intro fv' fe' hcard hpv hpe hpi h12'
    by_cases hempty : (Finset.univ.filter fun j : Fin 3 => fv' (xs j) = fv' (ys j)).card = 0
    · exact ih fv' fe' (by omega) hpv hpe hpi h12'
    · obtain ⟨j, hj_mem⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun j : Fin 3 => fv' (xs j) = fv' (ys j)).card)
      have hj_eq : fv' (xs j) = fv' (ys j) := (Finset.mem_filter.mp hj_mem).2
      -- Define `φ(i) = if fv' (xs i) ≠ fv' (xs j) then fv' (xs i) else fv' (ys i)` for `i ≠ j`
      let φ : Fin 3 → Fin 7 := fun i => if fv' (xs i) ≠ fv' (xs j) then fv' (xs i) else fv' (ys i)
      let forbidden : Finset (Fin 7) :=
        {fv' (xs j)} ∪ ((Finset.univ.erase j).image φ) ∪ (Finset.univ.image fun k : Fin 3 => fe' (es k))
      have hforb_card : forbidden.card ≤ 6 := by
        have h1 : ({fv' (xs j)} : Finset (Fin 7)).card = 1 := by simp
        have h2 : ((Finset.univ.erase j).image φ).card ≤ 2 :=
          Finset.card_image_le.trans (by simp [Finset.card_erase_of_mem])
        have h3 : (Finset.univ.image fun k : Fin 3 => fe' (es k)).card ≤ 3 :=
          Finset.card_image_le.trans (by simp)
        calc forbidden.card
            ≤ ({fv' (xs j)} ∪ (Finset.univ.erase j).image φ).card + (Finset.univ.image fun k : Fin 3 => fe' (es k)).card :=
              Finset.card_union_le _ _
          _ ≤ ({fv' (xs j)} : Finset (Fin 7)).card + ((Finset.univ.erase j).image φ).card +
                (Finset.univ.image fun k : Fin 3 => fe' (es k)).card := by
              have := Finset.card_union_le ({fv' (xs j)} : Finset (Fin 7)) ((Finset.univ.erase j).image φ)
              omega
          _ ≤ 6 := by omega
      have hex_psi : ∃ ψ : Fin 7, ψ ∉ forbidden := by
        by_contra hall; push Not at hall
        have hsub : (Finset.univ : Finset (Fin 7)) ⊆ forbidden := fun c _ => hall c
        have := Finset.card_le_card hsub
        simp only [Finset.card_univ, Fintype.card_fin] at this
        omega
      obtain ⟨ψ, hψ⟩ := hex_psi
      have hψ_ne_xj : ψ ≠ fv' (xs j) := fun h => hψ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr h)))
      have hψ_ne_phi : ∀ i : Fin 3, i ≠ j → ψ ≠ φ i := fun i hi h =>
        hψ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, h.symm⟩)))
      have hψ_ne_fe : ∀ k : Fin 3, ψ ≠ fe' (es k) := fun k h =>
        hψ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h.symm⟩))
      -- Swap `fv' (xs j)` and `ψ` on `V₂ = V₁ᶜ` (vertices in `V₁ᶜ` and edges wholly in `V₁ᶜ`)
      let τ : Equiv.Perm (Fin 7) := Equiv.swap (fv' (xs j)) ψ
      have hτ_cut : ∀ k : Fin 3, τ (fe' (es k)) = fe' (es k) := fun k =>
        Equiv.swap_apply_of_ne_of_ne (h12' j hj_eq k).symm (hψ_ne_fe k).symm
      let fv'' : V → Fin 7 := fun v => if v ∈ V₁ then fv' v else τ (fv' v)
      let fe'' : E → Fin 7 := fun e => if ∀ v ∈ G.ends e, v ∉ V₁ then τ (fe' e) else fe' e
      -- Check `fv''` and `fe''` satisfy all conditions with strictly fewer conflicts!
      have hsub_conf : (Finset.univ.filter fun i : Fin 3 => fv'' (xs i) = fv'' (ys i)) ⊆
          (Finset.univ.filter fun i : Fin 3 => fv' (xs i) = fv' (ys i)).erase j := by
        intro i hi
        have heq_i : fv'' (xs i) = fv'' (ys i) := (Finset.mem_filter.mp hi).2
        simp only [fv'', hxs i, hys i, ↓reduceIte] at heq_i
        have hij : i ≠ j := by
          intro hij_eq
          rw [hij_eq, ← hj_eq] at heq_i
          have : τ (fv' (xs j)) = ψ := Equiv.swap_apply_left _ _
          rw [this] at heq_i
          exact hψ_ne_xj heq_i.symm
        refine Finset.mem_erase.mpr ⟨hij, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hne_phi := hψ_ne_phi i hij
        dsimp only [φ] at hne_phi
        by_cases hxi : fv' (xs i) = fv' (xs j)
        · -- Then `φ i = fv' (ys i)`, so `ψ ≠ fv' (ys i)`.
          simp only [hxi, ne_eq, not_true_eq_false, ↓reduceIte] at hne_phi
          -- And `heq_i : fv' (xs j) = τ (fv' (ys i))`, hence `fv' (ys i) = τ⁻¹ (fv' (xs j)) = ψ`!
          have h1 : τ (fv' (ys i)) = fv' (xs j) := heq_i.symm.trans hxi
          have h2 : fv' (ys i) = ψ := by
            have := congrArg τ h1
            simp only [τ, Equiv.swap_apply_self, Equiv.swap_apply_left] at this
            exact this
          exact absurd h2.symm hne_phi
        · -- Then `φ i = fv' (xs i)`, so `ψ ≠ fv' (xs i)` and `fv' (xs i) ≠ fv' (xs j)`.
          simp only [hxi, ne_eq, not_false_eq_true, ↓reduceIte] at hne_phi
          have hfix : τ (fv' (xs i)) = fv' (xs i) :=
            Equiv.swap_apply_of_ne_of_ne hxi (Ne.symm hne_phi)
          exact τ.injective (hfix.trans heq_i)
      have hcard' : (Finset.univ.filter fun i : Fin 3 => fv'' (xs i) = fv'' (ys i)).card ≤ n := by
        have h1 := Finset.card_le_card hsub_conf
        rw [Finset.card_erase_of_mem hj_mem] at h1
        omega
      -- Verify non-cut edges have distinct vertex colors
      have hpv'' : ∀ e : E, e ∉ G.cutEdges V₁ → ∀ u v, G.ends e = s(u, v) → fv'' u ≠ fv'' v := by
        intro e hnc u v he
        have hsame : u ∈ V₁ ↔ v ∈ V₁ := by
          constructor <;> intro h <;> by_contra h'
          · exact hnc ((G.mem_cutEdges V₁ e).mpr ⟨u, v, he, h, h'⟩)
          · exact hnc ((G.mem_cutEdges V₁ e).mpr ⟨v, u, he.trans Sym2.eq_swap, h, h'⟩)
        dsimp only [fv'']
        by_cases hu : u ∈ V₁
        · have hv : v ∈ V₁ := hsame.mp hu
          simp only [hu, hv, ↓reduceIte]
          exact hpv e hnc u v he
        · have hv : v ∉ V₁ := fun h => hu (hsame.mpr h)
          simp only [hu, hv, ↓reduceIte]
          exact fun heq => hpv e hnc u v he (τ.injective heq)
      -- Helper: for cut edges `e ∈ G.cutEdges V₁`, `fe'' e = fe' e = τ (fe' e)`!
      have hfe_cut_eq : ∀ e ∈ G.cutEdges V₁, fe'' e = fe' e ∧ τ (fe' e) = fe' e := by
        intro e he
        obtain ⟨a, b, hab, ha, _⟩ := (G.mem_cutEdges V₁ e).mp he
        have hnotall : ¬ ∀ v ∈ G.ends e, v ∉ V₁ := fun hall => hall a (hab ▸ Sym2.mem_mk_left a b) ha
        have h1 : fe'' e = fe' e := by dsimp only [fe'']; simp [hnotall]
        rw [hcut] at he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        have h2 : τ (fe' e) = fe' e := by
          rcases he with rfl | rfl | rfl <;> exact hτ_cut _
        exact ⟨h1, h2⟩
      -- Helper: for any `e` incident to `v`:
      -- if `v ∈ V₁`, then `fe'' e = fe' e`; if `v ∉ V₁`, then `fe'' e = τ (fe' e)`!
      have hfe_at_v : ∀ v e, v ∈ G.ends e → fe'' e = if v ∈ V₁ then fe' e else τ (fe' e) := by
        intro v e hv
        by_cases hv1 : v ∈ V₁
        · simp only [hv1, ↓reduceIte]
          have hnotall : ¬ ∀ w ∈ G.ends e, w ∉ V₁ := fun hall => hall v hv hv1
          dsimp only [fe'']; simp [hnotall]
        · simp only [hv1, ↓reduceIte]
          by_cases hce : e ∈ G.cutEdges V₁
          · obtain ⟨h1, h2⟩ := hfe_cut_eq e hce
            rw [h1, h2]
          · have hall : ∀ w ∈ G.ends e, w ∉ V₁ := by
              intro w hw hw1
              have hz := G.ends_eq_otherEnd hv
              rw [hz, Sym2.mem_iff] at hw
              rcases hw with rfl | hw_eq
              · exact hv1 hw1
              · exact hce ((G.mem_cutEdges V₁ e).mpr ⟨G.otherEnd e v hv, v, hz.trans Sym2.eq_swap, hw_eq ▸ hw1, hv1⟩)
            dsimp only [fe'']; split_ifs; rfl
      have hpe'' : ∀ e₁ e₂ : E, e₁ ≠ e₂ → (∃ v, v ∈ G.ends e₁ ∧ v ∈ G.ends e₂) → fe'' e₁ ≠ fe'' e₂ := by
        intro e₁ e₂ hne ⟨v, hv1, hv2⟩
        rw [hfe_at_v v e₁ hv1, hfe_at_v v e₂ hv2]
        by_cases h : v ∈ V₁
        · simp only [h, ↓reduceIte]; exact hpe e₁ e₂ hne ⟨v, hv1, hv2⟩
        · simp only [h, ↓reduceIte]; exact fun heq => hpe e₁ e₂ hne ⟨v, hv1, hv2⟩ (τ.injective heq)
      have hpi'' : ∀ v : V, ∀ e : E, v ∈ G.ends e → fv'' v ≠ fe'' e := by
        intro v e hv
        rw [hfe_at_v v e hv]
        dsimp only [fv'']
        by_cases h : v ∈ V₁
        · simp only [h, ↓reduceIte]; exact hpi v e hv
        · simp only [h, ↓reduceIte]; exact fun heq => hpi v e hv (τ.injective heq)
      have h12'' : ∀ i : Fin 3, fv'' (xs i) = fv'' (ys i) → ∀ k : Fin 3, fv'' (xs i) ≠ fe'' (es k) := by
        intro i hi k
        have hmem_old : i ∈ (Finset.univ.filter fun l : Fin 3 => fv' (xs l) = fv' (ys l)).erase j :=
          hsub_conf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        have hi_old : fv' (xs i) = fv' (ys i) := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hmem_old)).2
        have hfe_k : fe'' (es k) = fe' (es k) := by
          have hk_cut : es k ∈ G.cutEdges V₁ := by
            rw [hcut]; fin_cases k <;> simp
          exact (hfe_cut_eq (es k) hk_cut).1
        rw [hfe_k]
        simp only [fv'', hxs i, ↓reduceIte]
        exact h12' i hi_old k
      exact ih fv'' fe'' hcard' hpv'' hpe'' hpi'' h12''

/-! ### Part 4: Combinatorial Core of Lemma 8 -/

/-- Case 1 of Kostochka (1996), Lemma 8: assuming `fx 0 ≠ α₁ ∨ fy 0 ≠ β₁`, we can permute the
`V₂`-colors by `σ` and assign colors `c : Fin 3 → Fin 7` to the 3 cut edges so that all
conditions of Lemma 7 hold. -/
private lemma lemma8_case1
    {fx fy : Fin 3 → Fin 7} {Ox Oy : Fin 3 → Finset (Fin 7)}
    {α₁ β₁ : Fin 7} {sameX12 sameX13 sameY12 sameY13 : Prop}
    (hfx_not : ∀ i, fx i ∉ Ox i) (hfy_not : ∀ i, fy i ∉ Oy i)
    (hfx23 : fx 1 ≠ fx 2) (hfy23 : fy 1 ≠ fy 2)
    (hα₁ : α₁ ∈ Ox 1 ∧ α₁ ∈ Ox 2) (hβ₁ : β₁ ∈ Oy 1 ∧ β₁ ∈ Oy 2)
    (hOx_card : ∀ i, 2 ≤ (Ox i).card) (hOy_card : ∀ i, 2 ≤ (Oy i).card)
    (hX12 : sameX12 → 3 ≤ (Ox 0).card) (hX13 : sameX13 → 3 ≤ (Ox 0).card)
    (hY12 : sameY12 → 3 ≤ (Oy 0).card) (hY13 : sameY13 → 3 ≤ (Oy 0).card)
    (hcase1 : fx 0 ≠ α₁ ∨ fy 0 ≠ β₁) :
    ∃ (σ : Equiv.Perm (Fin 7)) (c : Fin 3 → Fin 7),
      (∀ i, c i ∈ Ox i ∧ σ⁻¹ (c i) ∈ Oy i) ∧
      (sameX12 → c 0 ≠ c 1) ∧ (sameX13 → c 0 ≠ c 2) ∧
      (sameY12 → c 0 ≠ c 1) ∧ (sameY13 → c 0 ≠ c 2) ∧
      (∀ j : Fin 3, fx j = σ (fy j) → ∀ k : Fin 3, fx j ≠ c k) := by
  -- Helper: Subcase 1.1 on the `X` side (`∃ α₂ ∈ Ox 0 \ {α₁, fx 1, fx 2}`)
  have sub11_X : ∀ α₂ ∈ Ox 0, α₂ ≠ α₁ → α₂ ≠ fx 1 → α₂ ≠ fx 2 →
      ∃ (σ : Equiv.Perm (Fin 7)) (c : Fin 3 → Fin 7),
        (∀ i, c i ∈ Ox i ∧ σ⁻¹ (c i) ∈ Oy i) ∧
        (sameX12 → c 0 ≠ c 1) ∧ (sameX13 → c 0 ≠ c 2) ∧
        (sameY12 → c 0 ≠ c 1) ∧ (sameY13 → c 0 ≠ c 2) ∧
        (∀ j : Fin 3, fx j = σ (fy j) → ∀ k : Fin 3, fx j ≠ c k) := by
    intro α₂ hα₂ hne1 hnefx1 hnefx2
    have hpos : 0 < ((Oy 0).erase β₁).card := by
      have := Finset.card_erase_le (s := Oy 0) (a := β₁)
      have h2 := hOy_card 0
      by_cases hb : β₁ ∈ Oy 0
      · rw [Finset.card_erase_of_mem hb]; omega
      · rw [Finset.erase_eq_of_notMem hb]; omega
    obtain ⟨β₂, hβ₂_er⟩ := Finset.card_pos.mp hpos
    have hβ₂_ne : β₂ ≠ β₁ := (Finset.mem_erase.mp hβ₂_er).1
    have hβ₂ : β₂ ∈ Oy 0 := Finset.mem_of_mem_erase hβ₂_er
    obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_two hβ₂_ne.symm hne1.symm
    let c : Fin 3 → Fin 7 := ![α₂, α₁, α₁]
    refine ⟨σ, c, ?_, fun _ => hne1, fun _ => hne1, fun _ => hne1, fun _ => hne1, ?_⟩
    · intro i; fin_cases i
      · exact ⟨hα₂, by dsimp [c]; rw [← hσ2, Equiv.symm_apply_apply]; exact hβ₂⟩
      · exact ⟨hα₁.1, by dsimp [c]; rw [← hσ1, Equiv.symm_apply_apply]; exact hβ₁.1⟩
      · exact ⟨hα₁.2, by dsimp [c]; rw [← hσ1, Equiv.symm_apply_apply]; exact hβ₁.2⟩
    · intro j hj k
      fin_cases j
      · fin_cases k
        · dsimp [c]; exact fun h => hfx_not 0 (h ▸ hα₂)
        · dsimp [c]; intro h
          have hfy0 : fy 0 = β₁ := σ.injective (hj.symm.trans (h.trans hσ1.symm))
          rcases hcase1 with h1 | h2
          · exact h1 h
          · exact h2 hfy0
        · dsimp [c]; intro h
          have hfy0 : fy 0 = β₁ := σ.injective (hj.symm.trans (h.trans hσ1.symm))
          rcases hcase1 with h1 | h2
          · exact h1 h
          · exact h2 hfy0
      · fin_cases k
        · dsimp [c]; exact hnefx1.symm
        · dsimp [c]; exact fun h => hfx_not 1 (h ▸ hα₁.1)
        · dsimp [c]; exact fun h => hfx_not 1 (h ▸ hα₁.1)
      · fin_cases k
        · dsimp [c]; exact hnefx2.symm
        · dsimp [c]; exact fun h => hfx_not 2 (h ▸ hα₁.2)
        · dsimp [c]; exact fun h => hfx_not 2 (h ▸ hα₁.2)
  -- Helper: Subcase 1.1 on the `Y` side (`∃ β₂ ∈ Oy 0 \ {β₁, fy 1, fy 2}`)
  have sub11_Y : ∀ β₂ ∈ Oy 0, β₂ ≠ β₁ → β₂ ≠ fy 1 → β₂ ≠ fy 2 →
      ∃ (σ : Equiv.Perm (Fin 7)) (c : Fin 3 → Fin 7),
        (∀ i, c i ∈ Ox i ∧ σ⁻¹ (c i) ∈ Oy i) ∧
        (sameX12 → c 0 ≠ c 1) ∧ (sameX13 → c 0 ≠ c 2) ∧
        (sameY12 → c 0 ≠ c 1) ∧ (sameY13 → c 0 ≠ c 2) ∧
        (∀ j : Fin 3, fx j = σ (fy j) → ∀ k : Fin 3, fx j ≠ c k) := by
    intro β₂ hβ₂ hne1 hnefy1 hnefy2
    have hpos : 0 < ((Ox 0).erase α₁).card := by
      have h2 := hOx_card 0
      by_cases ha : α₁ ∈ Ox 0
      · rw [Finset.card_erase_of_mem ha]; omega
      · rw [Finset.erase_eq_of_notMem ha]; omega
    obtain ⟨α₂, hα₂_er⟩ := Finset.card_pos.mp hpos
    have hα₂_ne : α₂ ≠ α₁ := (Finset.mem_erase.mp hα₂_er).1
    have hα₂ : α₂ ∈ Ox 0 := Finset.mem_of_mem_erase hα₂_er
    obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_two hne1.symm hα₂_ne.symm
    let c : Fin 3 → Fin 7 := ![α₂, α₁, α₁]
    refine ⟨σ, c, ?_, fun _ => hα₂_ne, fun _ => hα₂_ne, fun _ => hα₂_ne, fun _ => hα₂_ne, ?_⟩
    · intro i; fin_cases i
      · exact ⟨hα₂, by dsimp [c]; rw [← hσ2, Equiv.symm_apply_apply]; exact hβ₂⟩
      · exact ⟨hα₁.1, by dsimp [c]; rw [← hσ1, Equiv.symm_apply_apply]; exact hβ₁.1⟩
      · exact ⟨hα₁.2, by dsimp [c]; rw [← hσ1, Equiv.symm_apply_apply]; exact hβ₁.2⟩
    · intro j hj k
      fin_cases j
      · fin_cases k
        · dsimp [c]; exact fun h => hfx_not 0 (h ▸ hα₂)
        · dsimp [c]; intro h
          have hfy0 : fy 0 = β₁ := σ.injective (hj.symm.trans (h.trans hσ1.symm))
          rcases hcase1 with h1 | h2
          · exact h1 h
          · exact h2 hfy0
        · dsimp [c]; intro h
          have hfy0 : fy 0 = β₁ := σ.injective (hj.symm.trans (h.trans hσ1.symm))
          rcases hcase1 with h1 | h2
          · exact h1 h
          · exact h2 hfy0
      · fin_cases k
        · dsimp [c]; intro h
          have := σ.injective (hj.symm.trans (h.trans hσ2.symm))
          exact hnefy1 this.symm
        · dsimp [c]; exact fun h => hfx_not 1 (h ▸ hα₁.1)
        · dsimp [c]; exact fun h => hfx_not 1 (h ▸ hα₁.1)
      · fin_cases k
        · dsimp [c]; intro h
          have := σ.injective (hj.symm.trans (h.trans hσ2.symm))
          exact hnefy2 this.symm
        · dsimp [c]; exact fun h => hfx_not 2 (h ▸ hα₁.2)
        · dsimp [c]; exact fun h => hfx_not 2 (h ▸ hα₁.2)
  -- Subcase 1.2 helper given a chosen index `t ∈ {1, 2}` with `fx t ∈ Ox 0`
  have sub12_with : ∀ (t s : Fin 3), (t = 1 ∧ s = 2 ∨ t = 2 ∧ s = 1) → fx t ∈ Ox 0 →
      ∃ (σ : Equiv.Perm (Fin 7)) (c : Fin 3 → Fin 7),
        (∀ i, c i ∈ Ox i ∧ σ⁻¹ (c i) ∈ Oy i) ∧
        (sameX12 → c 0 ≠ c 1) ∧ (sameX13 → c 0 ≠ c 2) ∧
        (sameY12 → c 0 ≠ c 1) ∧ (sameY13 → c 0 ≠ c 2) ∧
        (∀ j : Fin 3, fx j = σ (fy j) → ∀ k : Fin 3, fx j ≠ c k) := by
    intro t s hts hfxt
    have hα₁_t : α₁ ∈ Ox t := by rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hα₁.1; exact hα₁.2
    have hα₁_s : α₁ ∈ Ox s := by rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hα₁.2; exact hα₁.1
    have hβ₁_t : β₁ ∈ Oy t := by rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hβ₁.1; exact hβ₁.2
    have hβ₁_s : β₁ ∈ Oy s := by rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hβ₁.2; exact hβ₁.1
    have hfxt_ne_α₁ : fx t ≠ α₁ := fun h => hfx_not t (h ▸ hα₁_t)
    have hfyt_ne_β₁ : fy t ≠ β₁ := fun h => hfy_not t (h ▸ hβ₁_t)
    have hfx_ts : fx t ≠ fx s := by rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hfx23; exact hfx23.symm
    have hfy_ts : fy t ≠ fy s := by rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hfy23; exact hfy23.symm
    -- Step A: is there `β₂ ∈ Oy 0 \ {β₁, fy t}`?
    by_cases hB : ∃ β₂ ∈ Oy 0, β₂ ≠ β₁ ∧ β₂ ≠ fy t
    · obtain ⟨β₂, hβ₂, hβ₂_1, hβ₂_t⟩ := hB
      obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_two hβ₂_1.symm hfxt_ne_α₁.symm
      let c : Fin 3 → Fin 7 := ![fx t, α₁, α₁]
      refine ⟨σ, c, ?_, fun _ => hfxt_ne_α₁, fun _ => hfxt_ne_α₁, fun _ => hfxt_ne_α₁, fun _ => hfxt_ne_α₁, ?_⟩
      · intro i; fin_cases i
        · exact ⟨hfxt, by dsimp [c]; rw [← hσ2, Equiv.symm_apply_apply]; exact hβ₂⟩
        · exact ⟨hα₁.1, by dsimp [c]; rw [← hσ1, Equiv.symm_apply_apply]; exact hβ₁.1⟩
        · exact ⟨hα₁.2, by dsimp [c]; rw [← hσ1, Equiv.symm_apply_apply]; exact hβ₁.2⟩
      · intro j hj k
        have hj_cases : 0 = j ∨ t = j ∨ s = j := by
          rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases j <;> simp
        rcases hj_cases with rfl | rfl | rfl
        · fin_cases k
          · dsimp [c]; exact fun h => hfx_not 0 (h ▸ hfxt)
          · dsimp [c]; intro h
            have hfy0 : fy 0 = β₁ := σ.injective (hj.symm.trans (h.trans hσ1.symm))
            rcases hcase1 with h1 | h2; exact h1 h; exact h2 hfy0
          · dsimp [c]; intro h
            have hfy0 : fy 0 = β₁ := σ.injective (hj.symm.trans (h.trans hσ1.symm))
            rcases hcase1 with h1 | h2; exact h1 h; exact h2 hfy0
        · exfalso; exact hβ₂_t (σ.injective (hσ2.trans hj))
        · fin_cases k
          · dsimp [c]; exact hfx_ts.symm
          · dsimp [c]; exact fun h => hfx_not s (h ▸ hα₁_s)
          · dsimp [c]; exact fun h => hfx_not s (h ▸ hα₁_s)
    · -- Otherwise `Oy 0 ⊆ {β₁, fy t}`, hence `Oy 0 = {β₁, fy t}` and `|Oy 0| = 2`, `β₁ ∈ Oy 0`, `fy t ∈ Oy 0`!
      push Not at hB
      have hOy0_sub : Oy 0 ⊆ {β₁, fy t} := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h1 : x = β₁
        · exact Or.inl h1
        · exact Or.inr (hB x hx h1)
      have hOy0_eq : Oy 0 = {β₁, fy t} := by
        apply Finset.eq_of_subset_of_card_le hOy0_sub
        have hc2 : ({β₁, fy t} : Finset (Fin 7)).card ≤ 2 := Finset.card_le_two
        have := hOy_card 0; omega
      have hβ₁_0 : β₁ ∈ Oy 0 := by rw [hOy0_eq]; simp
      have hfyt_0 : fy t ∈ Oy 0 := by rw [hOy0_eq]; simp
      have hOy0_card2 : (Oy 0).card = 2 := by
        rw [hOy0_eq, Finset.card_pair hfyt_ne_β₁.symm]
      -- Step B: is there `α₂ ∈ Ox 0 \ {α₁, fx t}`?
      by_cases hA : ∃ α₂ ∈ Ox 0, α₂ ≠ α₁ ∧ α₂ ≠ fx t
      · obtain ⟨α₂, hα₂, hα₂_1, hα₂_t⟩ := hA
        obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_two hfyt_ne_β₁.symm hα₂_1.symm
        let c : Fin 3 → Fin 7 := ![α₂, α₁, α₁]
        refine ⟨σ, c, ?_, fun _ => hα₂_1, fun _ => hα₂_1, fun _ => hα₂_1, fun _ => hα₂_1, ?_⟩
        · intro i; fin_cases i
          · exact ⟨hα₂, by dsimp [c]; rw [← hσ2, Equiv.symm_apply_apply]; exact hfyt_0⟩
          · exact ⟨hα₁.1, by dsimp [c]; rw [← hσ1, Equiv.symm_apply_apply]; exact hβ₁.1⟩
          · exact ⟨hα₁.2, by dsimp [c]; rw [← hσ1, Equiv.symm_apply_apply]; exact hβ₁.2⟩
        · intro j hj k
          have hj_cases : 0 = j ∨ t = j ∨ s = j := by
            rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases j <;> simp
          rcases hj_cases with rfl | rfl | rfl
          · fin_cases k
            · dsimp [c]; exact fun h => hfx_not 0 (h ▸ hα₂)
            · dsimp [c]; intro h
              have hfy0 : fy 0 = β₁ := σ.injective (hj.symm.trans (h.trans hσ1.symm))
              rcases hcase1 with h1 | h2; exact h1 h; exact h2 hfy0
            · dsimp [c]; intro h
              have hfy0 : fy 0 = β₁ := σ.injective (hj.symm.trans (h.trans hσ1.symm))
              rcases hcase1 with h1 | h2; exact h1 h; exact h2 hfy0
          · fin_cases k
            · dsimp [c]; exact hα₂_t.symm
            · dsimp [c]; exact fun h => hfx_not t (h ▸ hα₁_t)
            · dsimp [c]; exact fun h => hfx_not t (h ▸ hα₁_t)
          · fin_cases k
            · dsimp [c]; intro h
              have := σ.injective (hj.symm.trans (h.trans hσ2.symm))
              exact hfy_ts this.symm
            · dsimp [c]; exact fun h => hfx_not s (h ▸ hα₁_s)
            · dsimp [c]; exact fun h => hfx_not s (h ▸ hα₁_s)
      · -- Otherwise `Ox 0 = {α₁, fx t}`, so `|Ox 0| = 2` AND `|Oy 0| = 2`, hence none of `sameX/Y` hold!
        push Not at hA
        have hOx0_sub : Ox 0 ⊆ {α₁, fx t} := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases h1 : x = α₁; exact Or.inl h1; exact Or.inr (hA x hx h1)
        have hOx0_eq : Ox 0 = {α₁, fx t} := by
          apply Finset.eq_of_subset_of_card_le hOx0_sub
          have hc2 : ({α₁, fx t} : Finset (Fin 7)).card ≤ 2 := Finset.card_le_two
          have := hOx_card 0; omega
        have hα₁_0 : α₁ ∈ Ox 0 := by rw [hOx0_eq]; simp
        have hOx0_card2 : (Ox 0).card = 2 := by
          rw [hOx0_eq, Finset.card_pair hfxt_ne_α₁.symm]
        obtain ⟨σ, hσ1⟩ := exists_perm_one β₁ α₁
        let c : Fin 3 → Fin 7 := ![α₁, α₁, α₁]
        refine ⟨σ, c, ?_,
          fun h => by have := hX12 h; omega,
          fun h => by have := hX13 h; omega,
          fun h => by have := hY12 h; omega,
          fun h => by have := hY13 h; omega, ?_⟩
        · intro i; fin_cases i
          · exact ⟨hα₁_0, by dsimp [c]; rw [← hσ1, Equiv.symm_apply_apply]; exact hβ₁_0⟩
          · exact ⟨hα₁.1, by dsimp [c]; rw [← hσ1, Equiv.symm_apply_apply]; exact hβ₁.1⟩
          · exact ⟨hα₁.2, by dsimp [c]; rw [← hσ1, Equiv.symm_apply_apply]; exact hβ₁.2⟩
        · intro j hj k
          have hck : c k = α₁ := by fin_cases k <;> rfl
          rw [hck]
          fin_cases j
          · intro h
            have hfy0 : fy 0 = β₁ := σ.injective (hj.symm.trans (h.trans hσ1.symm))
            rcases hcase1 with h1 | h2; exact h1 h; exact h2 hfy0
          · exact fun h => hfx_not 1 (h ▸ hα₁.1)
          · exact fun h => hfx_not 2 (h ▸ hα₁.2)
  -- Dispatch Case 1: Subcase 1.1 on X, Subcase 1.1 on Y, or Subcase 1.2
  by_cases h11X : ∃ α₂ ∈ Ox 0, α₂ ≠ α₁ ∧ α₂ ≠ fx 1 ∧ α₂ ≠ fx 2
  · obtain ⟨α₂, h1, h2, h3, h4⟩ := h11X; exact sub11_X α₂ h1 h2 h3 h4
  · by_cases h11Y : ∃ β₂ ∈ Oy 0, β₂ ≠ β₁ ∧ β₂ ≠ fy 1 ∧ β₂ ≠ fy 2
    · obtain ⟨β₂, h1, h2, h3, h4⟩ := h11Y; exact sub11_Y β₂ h1 h2 h3 h4
    · push Not at h11X
      -- Since `|Ox 0| ≥ 2`, there is `a ∈ Ox 0` with `a ≠ α₁`; by `h11X`, `a = fx 1` or `a = fx 2`!
      have hpos : 0 < ((Ox 0).erase α₁).card := by
        have h2 := hOx_card 0
        by_cases ha : α₁ ∈ Ox 0
        · rw [Finset.card_erase_of_mem ha]; omega
        · rw [Finset.erase_eq_of_notMem ha]; omega
      obtain ⟨a, ha_er⟩ := Finset.card_pos.mp hpos
      have ha_ne : a ≠ α₁ := (Finset.mem_erase.mp ha_er).1
      have ha_mem : a ∈ Ox 0 := Finset.mem_of_mem_erase ha_er
      by_cases ha1 : a = fx 1
      · exact sub12_with 1 2 (Or.inl ⟨rfl, rfl⟩) (ha1 ▸ ha_mem)
      · have ha2 : a = fx 2 := h11X a ha_mem ha_ne ha1
        exact sub12_with 2 1 (Or.inr ⟨rfl, rfl⟩) (ha2 ▸ ha_mem)

/-- Helper for Case 2, Branch 2A of Lemma 8 (extracted so both the `X`-side and the symmetric
`Y`-side invoke it cleanly without duplication). -/
private lemma lemma8_branch2A
    {fx fy : Fin 3 → Fin 7} {Ox Oy : Fin 3 → Finset (Fin 7)}
    {α₁ β₁ : Fin 7}
    (hfx_not : ∀ i, fx i ∉ Ox i) (hfy_not : ∀ i, fy i ∉ Oy i)
    (hfx0 : fx 0 = α₁) (hfy0 : fy 0 = β₁)
    (_hfx23 : fx 1 ≠ fx 2) (hfy23 : fy 1 ≠ fy 2)
    (hα₁ : α₁ ∈ Ox 1 ∧ α₁ ∈ Ox 2) (hβ₁ : β₁ ∈ Oy 1 ∧ β₁ ∈ Oy 2)
    (hOx_card : ∀ i, 2 ≤ (Ox i).card) (hOy_card : ∀ i, 2 ≤ (Oy i).card)
    {s t : Fin 3} (hst : s = 1 ∧ t = 2 ∨ s = 2 ∧ t = 1)
    {αs αt βs βt α₄ : Fin 7}
    (hαs : αs ∈ Ox s) (hαt : αt ∈ Ox t) (hαs1 : αs ≠ α₁) (hαt1 : αt ≠ α₁) (_hαst : αs ≠ αt)
    (hβs : βs ∈ Oy s) (hβt : βt ∈ Oy t) (hβs1 : βs ≠ β₁) (hβt1 : βt ≠ β₁) (_hβst : βs ≠ βt)
    (hα₄ : α₄ ∈ Ox 0) (_hα₄s : α₄ ≠ αs) (hα₄t : α₄ ≠ αt) (hα₄fxt : α₄ ≠ fx t) :
    ∃ (σ : Equiv.Perm (Fin 7)) (c : Fin 3 → Fin 7),
      (∀ i, c i ∈ Ox i ∧ σ⁻¹ (c i) ∈ Oy i) ∧
      (∀ j : Fin 3, fx j = σ (fy j) → ∀ k : Fin 3, fx j ≠ c k) := by
  have pick_ne : ∀ (S : Finset (Fin 7)) (a : Fin 7), 2 ≤ S.card → ∃ x ∈ S, x ≠ a := by
    intro S a hS
    have hpos : 0 < (S.erase a).card := by
      by_cases ha : a ∈ S
      · rw [Finset.card_erase_of_mem ha]; omega
      · rw [Finset.erase_eq_of_notMem ha]; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact ⟨x, Finset.mem_of_mem_erase hx, (Finset.mem_erase.mp hx).1⟩
  have hα₄1 : α₄ ≠ α₁ := fun h => hfx_not 0 (hfx0 ▸ h ▸ hα₄)
  have hα₁_s : α₁ ∈ Ox s := by rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hα₁.1; exact hα₁.2
  have hα₁_t : α₁ ∈ Ox t := by rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hα₁.2; exact hα₁.1
  have hβ₁_s : β₁ ∈ Oy s := by rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hβ₁.1; exact hβ₁.2
  have hβ₁_t : β₁ ∈ Oy t := by rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hβ₁.2; exact hβ₁.1
  have hfy_st : fy s ≠ fy t := by rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hfy23; exact hfy23.symm
  have hmk_c : ∀ (c0 cs ct : Fin 7), ∃ c : Fin 3 → Fin 7, c 0 = c0 ∧ c s = cs ∧ c t = ct := by
    intro c0 cs ct
    rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨![c0, cs, ct], rfl, rfl, rfl⟩
    · exact ⟨![c0, ct, cs], rfl, rfl, rfl⟩
  -- Subcase 2A.1: `∃ β₄ ∈ Oy 0 \ {βs, fy s}`
  by_cases hβ₄ : ∃ β₄ ∈ Oy 0, β₄ ≠ βs ∧ β₄ ≠ fy s
  · obtain ⟨β₄, hβ₄_mem, hβ₄s, hβ₄fys⟩ := hβ₄
    have hβ₄1 : β₄ ≠ β₁ := fun h => hfy_not 0 (hfy0 ▸ h ▸ hβ₄_mem)
    obtain ⟨σ, hσ1, hσ2, hσ3⟩ :=
      exists_perm_three hβs1.symm hβ₄1.symm hβ₄s.symm hαt1 hα₄t.symm hα₄1.symm
    obtain ⟨c, hc0, hcs, hct⟩ := hmk_c α₄ α₁ αt
    refine ⟨σ, c, ?_, ?_⟩
    · intro i
      have hi : 0 = i ∨ s = i ∨ t = i := by
        rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;> simp
      rcases hi with rfl | rfl | rfl
      · rw [hc0]; exact ⟨hα₄, by rw [← hσ3, perm_inv_apply_self]; exact hβ₄_mem⟩
      · rw [hcs]; exact ⟨hα₁_s, by rw [← hσ2, perm_inv_apply_self]; exact hβs⟩
      · rw [hct]; exact ⟨hαt, by rw [← hσ1, perm_inv_apply_self]; exact hβ₁_t⟩
    · intro j hj k
      have hj' : 0 = j ∨ s = j ∨ t = j := by
        rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases j <;> simp
      have hk' : 0 = k ∨ s = k ∨ t = k := by
        rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases k <;> simp
      rcases hj' with rfl | rfl | rfl
      · exfalso; rw [hfx0, hfy0, hσ1] at hj; exact hαt1 hj.symm
      · rcases hk' with rfl | rfl | rfl
        · rw [hc0]; intro h; exact hβ₄fys (σ.injective (hσ3.trans (h.symm.trans hj)))
        · rw [hcs]; exact fun h => hfx_not s (h ▸ hα₁_s)
        · rw [hct]; intro h
          have : fy s = β₁ := σ.injective (hj.symm.trans (h.trans hσ1.symm))
          exact hfy_not s (this ▸ hβ₁_s)
      · rcases hk' with rfl | rfl | rfl
        · rw [hc0]; exact hα₄fxt.symm
        · rw [hcs]; exact fun h => hfx_not t (h ▸ hα₁_t)
        · rw [hct]; exact fun h => hfx_not t (h ▸ hαt)
  · -- Subcase 2A.2: `Oy 0 = {βs, fy s}`
    push Not at hβ₄
    have hOy0_sub : Oy 0 ⊆ {βs, fy s} := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : x = βs; exact Or.inl h1; exact Or.inr (hβ₄ x hx h1)
    have hβs_ne_fys : βs ≠ fy s := fun h => hfy_not s (h ▸ hβs)
    have hOy0_eq : Oy 0 = {βs, fy s} := by
      apply Finset.eq_of_subset_of_card_le hOy0_sub
      have := Finset.card_le_two (a := βs) (b := fy s)
      have := hOy_card 0; omega
    have hfys_0 : fy s ∈ Oy 0 := by rw [hOy0_eq]; simp
    have hfys_ne_β₁ : fy s ≠ β₁ := fun h => hfy_not s (h ▸ hβ₁_s)
    -- Subcase 2A.2a: `α₄ ≠ fx s`
    by_cases hα₄fxs : α₄ ≠ fx s
    · obtain ⟨σ, hσ1, hσ2, hσ3⟩ :=
        exists_perm_three hβs1.symm hfys_ne_β₁.symm hβs_ne_fys hαt1 hα₄t.symm hα₄1.symm
      obtain ⟨c, hc0, hcs, hct⟩ := hmk_c α₄ α₁ αt
      refine ⟨σ, c, ?_, ?_⟩
      · intro i
        have hi : 0 = i ∨ s = i ∨ t = i := by
          rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;> simp
        rcases hi with rfl | rfl | rfl
        · rw [hc0]; exact ⟨hα₄, by rw [← hσ3, perm_inv_apply_self]; exact hfys_0⟩
        · rw [hcs]; exact ⟨hα₁_s, by rw [← hσ2, perm_inv_apply_self]; exact hβs⟩
        · rw [hct]; exact ⟨hαt, by rw [← hσ1, perm_inv_apply_self]; exact hβ₁_t⟩
      · intro j hj k
        have hj' : 0 = j ∨ s = j ∨ t = j := by
          rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases j <;> simp
        have hk' : 0 = k ∨ s = k ∨ t = k := by
          rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases k <;> simp
        rcases hj' with rfl | rfl | rfl
        · exfalso; rw [hfx0, hfy0, hσ1] at hj; exact hαt1 hj.symm
        · exfalso; rw [hσ3] at hj; exact hα₄fxs hj.symm
        · rcases hk' with rfl | rfl | rfl
          · rw [hc0]; exact hα₄fxt.symm
          · rw [hcs]; exact fun h => hfx_not t (h ▸ hα₁_t)
          · rw [hct]; exact fun h => hfx_not t (h ▸ hαt)
    · -- Subcase 2A.2b: `α₄ = fx s`
      push Not at hα₄fxs
      obtain ⟨γ, hγ, hγα₄⟩ := pick_ne (Ox 0) α₄ (hOx_card 0)
      have hγ1 : γ ≠ α₁ := fun h => hfx_not 0 (hfx0 ▸ h ▸ hγ)
      by_cases hγαt : γ = αt
      · by_cases hβtfys : βt = fy s
        · -- Reduce directly to `lemma8_case1` with indices `0 ↔ s` and `(αt, βt)`!
          let sw : Fin 3 → Fin 3 := fun i => if i = 0 then s else if i = s then 0 else t
          have hsw_0 : sw 0 = s := by simp [sw]
          have hsw_inv : ∀ i : Fin 3, sw (sw i) = i := by
            rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> intro i <;> fin_cases i <;> rfl
          have hfx_sw12 : fx (sw 1) ≠ fx (sw 2) := by
            rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · intro h; dsimp [sw] at h; rw [hfx0] at h; exact hfx_not 2 (h ▸ hα₁.2)
            · intro h; dsimp [sw] at h; rw [hfx0] at h; exact hfx_not 1 (h.symm ▸ hα₁.1)
          have hfy_sw12 : fy (sw 1) ≠ fy (sw 2) := by
            rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · intro h; dsimp [sw] at h; rw [hfy0] at h; exact hfy_not 2 (h ▸ hβ₁.2)
            · intro h; dsimp [sw] at h; rw [hfy0] at h; exact hfy_not 1 (h.symm ▸ hβ₁.1)
          have hαt_sw : αt ∈ Ox (sw 1) ∧ αt ∈ Ox (sw 2) := by
            rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨by dsimp [sw]; exact hγαt ▸ hγ, by dsimp [sw]; exact hαt⟩
            · exact ⟨by dsimp [sw]; exact hαt, by dsimp [sw]; exact hγαt ▸ hγ⟩
          have hβt_sw : βt ∈ Oy (sw 1) ∧ βt ∈ Oy (sw 2) := by
            rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨by dsimp [sw]; exact hβtfys ▸ hfys_0, by dsimp [sw]; exact hβt⟩
            · exact ⟨by dsimp [sw]; exact hβt, by dsimp [sw]; exact hβtfys ▸ hfys_0⟩
          obtain ⟨σ, c', hc', _, _, _, _, h12'⟩ := lemma8_case1
            (fx := fun i => fx (sw i)) (fy := fun i => fy (sw i))
            (Ox := fun i => Ox (sw i)) (Oy := fun i => Oy (sw i))
            (α₁ := αt) (β₁ := βt)
            (sameX12 := False) (sameX13 := False) (sameY12 := False) (sameY13 := False)
            (fun i => hfx_not (sw i)) (fun i => hfy_not (sw i))
            hfx_sw12 hfy_sw12 hαt_sw hβt_sw
            (fun i => hOx_card (sw i)) (fun i => hOy_card (sw i))
            False.elim False.elim False.elim False.elim
            (Or.inl (by rw [hsw_0, ← hα₄fxs]; exact hα₄t))
          refine ⟨σ, fun i => c' (sw i), ?_, ?_⟩
          · intro i; simpa [hsw_inv i] using hc' (sw i)
          · intro j hj k
            have h := h12' (sw j) (by simpa [hsw_inv j] using hj) (sw k)
            simpa [hsw_inv j] using h
        · -- `γ = αt` and `βt ≠ fy s`: `σ : β₁ ↦ αs, βt ↦ α₁, fy s ↦ αt`, `c 0 = αt, c s = αs, c t = α₁`
          obtain ⟨σ, hσ1, hσ2, hσ3⟩ :=
            exists_perm_three hβt1.symm hfys_ne_β₁.symm hβtfys hαs1 _hαst hαt1.symm
          obtain ⟨c, hc0, hcs, hct⟩ := hmk_c αt αs α₁
          refine ⟨σ, c, ?_, ?_⟩
          · intro i
            have hi : 0 = i ∨ s = i ∨ t = i := by
              rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;> simp
            rcases hi with rfl | rfl | rfl
            · rw [hc0]; exact ⟨hγαt ▸ hγ, by rw [← hσ3, perm_inv_apply_self]; exact hfys_0⟩
            · rw [hcs]; exact ⟨hαs, by rw [← hσ1, perm_inv_apply_self]; exact hβ₁_s⟩
            · rw [hct]; exact ⟨hα₁_t, by rw [← hσ2, perm_inv_apply_self]; exact hβt⟩
          · intro j hj k
            have hj' : 0 = j ∨ s = j ∨ t = j := by
              rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases j <;> simp
            have hk' : 0 = k ∨ s = k ∨ t = k := by
              rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases k <;> simp
            rcases hj' with rfl | rfl | rfl
            · exfalso; rw [hfx0, hfy0, hσ1] at hj; exact hαs1 hj.symm
            · exfalso; rw [hσ3, ← hα₄fxs] at hj; exact hα₄t hj
            · rcases hk' with rfl | rfl | rfl
              · rw [hc0]; exact fun h => hfx_not t (h ▸ hαt)
              · rw [hcs]; intro h
                have : fy t = β₁ := σ.injective (hj.symm.trans (h.trans hσ1.symm))
                exact hfy_not t (this ▸ hβ₁_t)
              · rw [hct]; exact fun h => hfx_not t (h ▸ hα₁_t)
      · -- `γ ≠ αt`: `σ : β₁ ↦ αt, βs ↦ α₁, fy s ↦ γ`, `c 0 = γ, c s = α₁, c t = αt`
        obtain ⟨σ, hσ1, hσ2, hσ3⟩ :=
          exists_perm_three hβs1.symm hfys_ne_β₁.symm hβs_ne_fys hαt1 (Ne.symm hγαt) hγ1.symm
        obtain ⟨c, hc0, hcs, hct⟩ := hmk_c γ α₁ αt
        refine ⟨σ, c, ?_, ?_⟩
        · intro i
          have hi : 0 = i ∨ s = i ∨ t = i := by
            rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;> simp
          rcases hi with rfl | rfl | rfl
          · rw [hc0]; exact ⟨hγ, by rw [← hσ3, perm_inv_apply_self]; exact hfys_0⟩
          · rw [hcs]; exact ⟨hα₁_s, by rw [← hσ2, perm_inv_apply_self]; exact hβs⟩
          · rw [hct]; exact ⟨hαt, by rw [← hσ1, perm_inv_apply_self]; exact hβ₁_t⟩
        · intro j hj k
          have hj' : 0 = j ∨ s = j ∨ t = j := by
            rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases j <;> simp
          have hk' : 0 = k ∨ s = k ∨ t = k := by
            rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases k <;> simp
          rcases hj' with rfl | rfl | rfl
          · exfalso; rw [hfx0, hfy0, hσ1] at hj; exact hαt1 hj.symm
          · exfalso; rw [hσ3, ← hα₄fxs] at hj; exact hγα₄ hj.symm
          · rcases hk' with rfl | rfl | rfl
            · rw [hc0]; intro h
              have : fy t = fy s := σ.injective (hj.symm.trans (h.trans hσ3.symm))
              exact hfy_st this.symm
            · rw [hcs]; exact fun h => hfx_not t (h ▸ hα₁_t)
            · rw [hct]; exact fun h => hfx_not t (h ▸ hαt)

/-- Full combinatorial core of Kostochka (1996), Lemma 8 (both Case 1 and Case 2). -/
private lemma lemma8_comb
    {fx fy : Fin 3 → Fin 7} {Ox Oy : Fin 3 → Finset (Fin 7)}
    {α₁ β₁ : Fin 7} {sameX12 sameX13 sameY12 sameY13 : Prop}
    (hfx_not : ∀ i, fx i ∉ Ox i) (hfy_not : ∀ i, fy i ∉ Oy i)
    (hfx23 : fx 1 ≠ fx 2) (hfy23 : fy 1 ≠ fy 2)
    (hα₁ : α₁ ∈ Ox 1 ∧ α₁ ∈ Ox 2) (hβ₁ : β₁ ∈ Oy 1 ∧ β₁ ∈ Oy 2)
    (hOx_card : ∀ i, 2 ≤ (Ox i).card) (hOy_card : ∀ i, 2 ≤ (Oy i).card)
    (hX12 : sameX12 → fx 0 = fx 1 ∧ 3 ≤ (Ox 0).card)
    (hX13 : sameX13 → fx 0 = fx 2 ∧ 3 ≤ (Ox 0).card)
    (hY12 : sameY12 → fy 0 = fy 1 ∧ 3 ≤ (Oy 0).card)
    (hY13 : sameY13 → fy 0 = fy 2 ∧ 3 ≤ (Oy 0).card) :
    ∃ (σ : Equiv.Perm (Fin 7)) (c : Fin 3 → Fin 7),
      (∀ i, c i ∈ Ox i ∧ σ⁻¹ (c i) ∈ Oy i) ∧
      (sameX12 → c 0 ≠ c 1) ∧ (sameX13 → c 0 ≠ c 2) ∧
      (sameY12 → c 0 ≠ c 1) ∧ (sameY13 → c 0 ≠ c 2) ∧
      (∀ j : Fin 3, fx j = σ (fy j) → ∀ k : Fin 3, fx j ≠ c k) := by
  by_cases hc1 : fx 0 ≠ α₁ ∨ fy 0 ≠ β₁
  · exact lemma8_case1 hfx_not hfy_not hfx23 hfy23 hα₁ hβ₁ hOx_card hOy_card
      (fun h => (hX12 h).2) (fun h => (hX13 h).2) (fun h => (hY12 h).2) (fun h => (hY13 h).2) hc1
  · push Not at hc1
    obtain ⟨hfx0, hfy0⟩ := hc1
    have hnsX12 : ¬ sameX12 := fun h => hfx_not 1 ((hX12 h).1 ▸ hfx0 ▸ hα₁.1)
    have hnsX13 : ¬ sameX13 := fun h => hfx_not 2 ((hX13 h).1 ▸ hfx0 ▸ hα₁.2)
    have hnsY12 : ¬ sameY12 := fun h => hfy_not 1 ((hY12 h).1 ▸ hfy0 ▸ hβ₁.1)
    have hnsY13 : ¬ sameY13 := fun h => hfy_not 2 ((hY13 h).1 ▸ hfy0 ▸ hβ₁.2)
    by_cases hα' : ∃ α', α' ∈ Ox 1 ∧ α' ∈ Ox 2 ∧ α' ≠ α₁
    · obtain ⟨α', h1, h2, hne⟩ := hα'
      exact lemma8_case1 hfx_not hfy_not hfx23 hfy23 ⟨h1, h2⟩ hβ₁ hOx_card hOy_card
        (fun h => (hX12 h).2) (fun h => (hX13 h).2) (fun h => (hY12 h).2) (fun h => (hY13 h).2)
        (Or.inl (hfx0 ▸ hne.symm))
    · by_cases hβ' : ∃ β', β' ∈ Oy 1 ∧ β' ∈ Oy 2 ∧ β' ≠ β₁
      · obtain ⟨β', h1, h2, hne⟩ := hβ'
        exact lemma8_case1 hfx_not hfy_not hfx23 hfy23 hα₁ ⟨h1, h2⟩ hOx_card hOy_card
          (fun h => (hX12 h).2) (fun h => (hX13 h).2) (fun h => (hY12 h).2) (fun h => (hY13 h).2)
          (Or.inr (hfy0 ▸ hne.symm))
      · push Not at hα' hβ'
        have pick_ne : ∀ (S : Finset (Fin 7)) (a : Fin 7), 2 ≤ S.card → ∃ x ∈ S, x ≠ a := by
          intro S a hS
          have hpos : 0 < (S.erase a).card := by
            by_cases ha : a ∈ S
            · rw [Finset.card_erase_of_mem ha]; omega
            · rw [Finset.erase_eq_of_notMem ha]; omega
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
          exact ⟨x, Finset.mem_of_mem_erase hx, (Finset.mem_erase.mp hx).1⟩
        obtain ⟨α₂, hα₂, hα₂1⟩ := pick_ne (Ox 1) α₁ (hOx_card 1)
        obtain ⟨α₃, hα₃, hα₃1⟩ := pick_ne (Ox 2) α₁ (hOx_card 2)
        obtain ⟨β₂, hβ₂, hβ₂1⟩ := pick_ne (Oy 1) β₁ (hOy_card 1)
        obtain ⟨β₃, hβ₃, hβ₃1⟩ := pick_ne (Oy 2) β₁ (hOy_card 2)
        have hα₂₃ : α₂ ≠ α₃ := fun h => hα₂1 (hα' α₂ hα₂ (h ▸ hα₃))
        have hβ₂₃ : β₂ ≠ β₃ := fun h => hβ₂1 (hβ' β₂ hβ₂ (h ▸ hβ₃))
        by_cases h2AX : ∃ α₄ ∈ Ox 0, α₄ ≠ α₂ ∧ α₄ ≠ α₃
        · obtain ⟨α₄, hα₄, hα₄2, hα₄3⟩ := h2AX
          by_cases hf3 : α₄ ≠ fx 2
          · obtain ⟨σ, c, h1, h3⟩ := lemma8_branch2A hfx_not hfy_not hfx0 hfy0 hfx23 hfy23 hα₁ hβ₁ hOx_card hOy_card
              (Or.inl ⟨rfl, rfl⟩) hα₂ hα₃ hα₂1 hα₃1 hα₂₃ hβ₂ hβ₃ hβ₂1 hβ₃1 hβ₂₃ hα₄ hα₄2 hα₄3 hf3
            exact ⟨σ, c, h1, fun h => absurd h hnsX12, fun h => absurd h hnsX13,
              fun h => absurd h hnsY12, fun h => absurd h hnsY13, h3⟩
          · push Not at hf3
            have hf2 : α₄ ≠ fx 1 := fun h => hfx23 (h.symm.trans hf3)
            obtain ⟨σ, c, h1, h3⟩ := lemma8_branch2A hfx_not hfy_not hfx0 hfy0 hfx23 hfy23 hα₁ hβ₁ hOx_card hOy_card
              (Or.inr ⟨rfl, rfl⟩) hα₃ hα₂ hα₃1 hα₂1 hα₂₃.symm hβ₃ hβ₂ hβ₃1 hβ₂1 hβ₂₃.symm hα₄ hα₄3 hα₄2 hf2
            exact ⟨σ, c, h1, fun h => absurd h hnsX12, fun h => absurd h hnsX13,
              fun h => absurd h hnsY12, fun h => absurd h hnsY13, h3⟩
        · by_cases h2AY : ∃ β₄ ∈ Oy 0, β₄ ≠ β₂ ∧ β₄ ≠ β₃
          · obtain ⟨β₄, hβ₄, hβ₄2, hβ₄3⟩ := h2AY
            have hsym : ∃ (τ : Equiv.Perm (Fin 7)) (d : Fin 3 → Fin 7),
                (∀ i, d i ∈ Oy i ∧ τ⁻¹ (d i) ∈ Ox i) ∧
                (∀ j : Fin 3, fy j = τ (fx j) → ∀ k : Fin 3, fy j ≠ d k) := by
              by_cases hf3 : β₄ ≠ fy 2
              · exact lemma8_branch2A hfy_not hfx_not hfy0 hfx0 hfy23 hfx23 hβ₁ hα₁ hOy_card hOx_card
                  (Or.inl ⟨rfl, rfl⟩) hβ₂ hβ₃ hβ₂1 hβ₃1 hβ₂₃ hα₂ hα₃ hα₂1 hα₃1 hα₂₃ hβ₄ hβ₄2 hβ₄3 hf3
              · push Not at hf3
                have hf2 : β₄ ≠ fy 1 := fun h => hfy23 (h.symm.trans hf3)
                exact lemma8_branch2A hfy_not hfx_not hfy0 hfx0 hfy23 hfx23 hβ₁ hα₁ hOy_card hOx_card
                  (Or.inr ⟨rfl, rfl⟩) hβ₃ hβ₂ hβ₃1 hβ₂1 hβ₂₃.symm hα₃ hα₂ hα₃1 hα₂1 hα₂₃.symm hβ₄ hβ₄3 hβ₄2 hf2
            obtain ⟨τ, d, h1, h3⟩ := hsym
            refine ⟨τ⁻¹, fun i => τ⁻¹ (d i), ?_,
              fun h => absurd h hnsX12, fun h => absurd h hnsX13,
              fun h => absurd h hnsY12, fun h => absurd h hnsY13, ?_⟩
            · intro i; simp only [inv_inv, perm_apply_inv_self]; exact ⟨(h1 i).2, (h1 i).1⟩
            · intro j hj k heq
              have hj' : fy j = τ (fx j) := by
                have := congrArg τ hj; simpa using this.symm
              have hk' : fy j = d k := by
                rw [hj', heq, perm_apply_inv_self]
              exact h3 j hj' k hk'
          · -- Branch 2B: `Ox 0 = {α₂, α₃}` and `Oy 0 = {β₂, β₃}`!
            push Not at h2AX h2AY
            have hOx0_sub : Ox 0 ⊆ {α₂, α₃} := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton]
              by_cases h : x = α₂; exact Or.inl h; exact Or.inr (h2AX x hx h)
            have hOx0_eq : Ox 0 = {α₂, α₃} := by
              apply Finset.eq_of_subset_of_card_le hOx0_sub
              have := Finset.card_le_two (a := α₂) (b := α₃); have := hOx_card 0; omega
            have hOy0_sub : Oy 0 ⊆ {β₂, β₃} := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton]
              by_cases h : x = β₂; exact Or.inl h; exact Or.inr (h2AY x hx h)
            have hOy0_eq : Oy 0 = {β₂, β₃} := by
              apply Finset.eq_of_subset_of_card_le hOy0_sub
              have := Finset.card_le_two (a := β₂) (b := β₃); have := hOy_card 0; omega
            obtain ⟨σ, hσ1, hσ2, hσ3⟩ :=
              exists_perm_three hβ₂1.symm hβ₃1.symm hβ₂₃ hα₂₃ hα₂1 hα₃1
            let c : Fin 3 → Fin 7 := ![α₃, α₂, α₁]
            refine ⟨σ, c, ?_,
              fun h => absurd h hnsX12, fun h => absurd h hnsX13,
              fun h => absurd h hnsY12, fun h => absurd h hnsY13, ?_⟩
            · intro i; fin_cases i
              · exact ⟨by change c 0 ∈ Ox 0; rw [hOx0_eq]; simp [c],
                  by change σ⁻¹ (c 0) ∈ Oy 0; dsimp [c]; rw [← hσ2, Equiv.symm_apply_apply, hOy0_eq]; simp⟩
              · exact ⟨hα₂, by change σ⁻¹ (c 1) ∈ Oy 1; dsimp [c]; rw [← hσ1, Equiv.symm_apply_apply]; exact hβ₁.1⟩
              · exact ⟨hα₁.2, by change σ⁻¹ (c 2) ∈ Oy 2; dsimp [c]; rw [← hσ3, Equiv.symm_apply_apply]; exact hβ₃⟩
            · intro j hj k
              fin_cases j
              · exfalso; change fx 0 = σ (fy 0) at hj; rw [hfx0, hfy0, hσ1] at hj; exact hα₂1 hj.symm
              · fin_cases k
                · dsimp [c]; intro h
                  have : fy 1 = β₂ := σ.injective (hj.symm.trans (h.trans hσ2.symm))
                  exact hfy_not 1 (this ▸ hβ₂)
                · dsimp [c]; exact fun h => hfx_not 1 (h ▸ hα₂)
                · dsimp [c]; exact fun h => hfx_not 1 (h ▸ hα₁.1)
              · fin_cases k
                · dsimp [c]; exact fun h => hfx_not 2 (h ▸ hα₃)
                · dsimp [c]; intro h
                  have : fy 2 = β₁ := σ.injective (hj.symm.trans (h.trans hσ1.symm))
                  exact hfy_not 2 (this ▸ hβ₁.2)
                · dsimp [c]; exact fun h => hfx_not 2 (h ▸ hα₁.2)

end DegreeFiveHelpers


section Theorem3

open Classical

/-- Any finite multigraph with `≤ 2` vertices and `MaxDegreeLE 5` is `7`-total-colorable. -/
private lemma totalColorable_seven_of_card_le_two {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : Multigraph V E) (hloop : G.IsLoopless)
    (hdeg : G.MaxDegreeLE 5) (hV : Fintype.card V ≤ 2) :
    G.TotalColorable 7 := by
  have hV_emb : Nonempty (V ↪ Fin 2) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hV)
  obtain ⟨ev⟩ := hV_emb
  have hE_le5 : Fintype.card E ≤ 5 := by
    have hsum := G.sum_degree hloop
    have hle : ∑ v : V, G.degree v ≤ ∑ _v : V, 5 := Finset.sum_le_sum fun v _ => hdeg v
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    omega
  have hE_emb : Nonempty (E ↪ Fin 5) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hE_le5)
  obtain ⟨ee⟩ := hE_emb
  let fv : V → Fin 7 := fun v => ⟨(ev v).val, by omega⟩
  let fe : E → Fin 7 := fun e => ⟨(ee e).val + 2, by omega⟩
  refine ⟨fv, fe, ?_, ?_, ?_⟩
  · intro e u v he hfv
    have huv : u ≠ v := hloop.ne_of_ends he
    have h1 : (ev u).val = (ev v).val := by
      have := congrArg Fin.val hfv; dsimp [fv] at this; exact this
    exact huv (ev.injective (Fin.ext h1))
  · intro e₁ e₂ hne _ hfe
    have h1 : (ee e₁).val = (ee e₂).val := by
      have := congrArg Fin.val hfe; dsimp [fe] at this; omega
    exact hne (ee.injective (Fin.ext h1))
  · intro v e _ h
    have := congrArg Fin.val h; dsimp [fv, fe] at this; omega

/-- Transport `TotalColorable k` across vertex and edge equivalences. -/
private lemma totalColorable_of_equiv {V₁ E₁ V₂ E₂ : Type*} {k : ℕ}
    {G₁ : Multigraph V₁ E₁} {G₂ : Multigraph V₂ E₂}
    (eV : V₁ ≃ V₂) (eE : E₁ ≃ E₂)
    (hends : ∀ e : E₁, G₂.ends (eE e) = (G₁.ends e).map eV)
    (hcol : G₂.TotalColorable k) : G₁.TotalColorable k :=
  G₁.totalColorable_pullback eV eE eE.injective (fun e => hends e) hcol

/-- A minimal counterexample predicate on `(Fin n, Fin m)`: loopless, `Δ ≤ 5`, not 7-total-colorable,
smallest `n`, and among those on `Fin n`, largest `m`. -/
private structure MinCounterexample (n m : ℕ) where
  G : Multigraph (Fin n) (Fin m)
  hloop : G.IsLoopless
  hdeg : G.MaxDegreeLE 5
  hnot : ¬ G.TotalColorable 7
  hminV : ∀ {V' E' : Type} [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    (H : Multigraph V' E'), H.IsLoopless → H.MaxDegreeLE 5 → Fintype.card V' < n → H.TotalColorable 7
  hmaxE : ∀ {m' : ℕ} (H : Multigraph (Fin n) (Fin m')),
    H.IsLoopless → H.MaxDegreeLE 5 → m < m' → H.TotalColorable 7

/-- Every minimal counterexample has `n ≥ 3`. -/
private lemma MinCounterexample.n_ge_three {n m : ℕ} (M : MinCounterexample n m) : 3 ≤ n := by
  by_contra h
  exact M.hnot (totalColorable_seven_of_card_le_two M.G M.hloop M.hdeg (by simp; omega))

/-- Every minimal counterexample has at most one vertex of degree `< 5`. -/
private lemma MinCounterexample.at_most_one_lt_five {n m : ℕ} (M : MinCounterexample n m)
    {u v : Fin n} (hu : M.G.degree u < 5) (hv : M.G.degree v < 5) : u = v := by
  by_contra huv
  -- Add one new parallel edge `s(u, v)` to get a multigraph on `(Fin n, Fin (m + 1))`
  let H : Multigraph (Fin n) (Fin (m + 1)) :=
    { ends := fun e => if h : e.val < m then M.G.ends ⟨e.val, h⟩ else s(u, v) }
  have hH_loop : H.IsLoopless := by
    intro e
    dsimp only [H]
    by_cases h : e.val < m
    · simp only [h, ↓reduceDIte]; exact M.hloop ⟨e.val, h⟩
    · simp only [h, ↓reduceDIte, Sym2.mk_isDiag_iff]; exact huv
  have hH_deg : H.MaxDegreeLE 5 := by
    intro w
    rw [H.degree_eq_card_filter]
    let oldE : Finset (Fin (m + 1)) := Finset.univ.filter fun e => ∃ h : e.val < m, w ∈ M.G.ends ⟨e.val, h⟩
    let newE : Finset (Fin (m + 1)) := if w = u ∨ w = v then {Fin.last m} else ∅
    have hsub : (Finset.univ.filter fun e : Fin (m + 1) => w ∈ H.ends e) ⊆ oldE ∪ newE := by
      intro e he
      have hwe : w ∈ H.ends e := (Finset.mem_filter.mp he).2
      dsimp only [H] at hwe
      by_cases h : e.val < m
      · simp only [h, ↓reduceDIte] at hwe
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hwe⟩)
      · simp only [h, ↓reduceDIte, Sym2.mem_iff] at hwe
        have elast : e = Fin.last m := Fin.ext (by dsimp; omega)
        exact Finset.mem_union_right _ (by simp [newE, hwe, elast])
    have hold_card : oldE.card = M.G.degree w := by
      rw [M.G.degree_eq_card_filter]
      refine Finset.card_bij (fun e he => ⟨e.val, ((Finset.mem_filter.mp he).2).1⟩)
        (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp he).2).2⟩)
        (fun e₁ _ e₂ _ heq => Fin.ext (congrArg (@Fin.val m) heq))
        (fun e he => ⟨⟨e.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.isLt, (Finset.mem_filter.mp he).2⟩, Fin.ext rfl⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le oldE newE)
    rw [hold_card] at hle
    by_cases hw : w = u ∨ w = v
    · simp only [newE, hw, ↓reduceIte, Finset.card_singleton] at hle
      rcases hw with rfl | rfl <;> omega
    · simp only [newE, hw, ↓reduceIte, Finset.card_empty, add_zero] at hle
      exact hle.trans (M.hdeg w)
  have hcolH : H.TotalColorable 7 := M.hmaxE H hH_loop hH_deg (Nat.lt_succ_self m)
  refine M.hnot (M.G.totalColorable_pullback id (fun e : Fin m => ⟨e.val, by omega⟩)
    (fun a b h => Fin.ext (congrArg (@Fin.val (m + 1)) h)) ?_ hcolH)
  intro e; simp [H, e.isLt]

/-- Every vertex of a minimal counterexample has degree `≥ 3`. -/
private lemma MinCounterexample.degree_ge_three {n m : ℕ} (M : MinCounterexample n m)
    (v : Fin n) : 3 ≤ M.G.degree v := by
  by_contra hlt
  have hle2 : M.G.degree v ≤ 2 := by omega
  let S : Finset (Fin n) := Finset.univ.erase v
  have hScard : Fintype.card S < n := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    have := M.n_ge_three; omega
  have hcolS : (M.G.induce S).TotalColorable 7 :=
    M.hminV (M.G.induce S) (M.G.induce_isLoopless M.hloop S)
      (fun u => (M.G.induce_degree_le S u).trans (M.hdeg u.1)) hScard
  obtain ⟨fvS, feS, hS1, hS2, hS3⟩ := hcolS
  -- Helper: any edge `e` NOT incident to `v` lies in `M.G.inducedEdges S`
  have hnot_inc_in_S : ∀ e : Fin m, v ∉ M.G.ends e → e ∈ M.G.inducedEdges S := fun e hne =>
    (M.G.mem_inducedEdges_iff S e).mpr fun x hx =>
      Finset.mem_erase.mpr ⟨fun hxv => hne (hxv ▸ hx), Finset.mem_univ _⟩
  -- For any `w ≠ v`, the set of colors used on `w` and its `G[S]`-incident edges has size `≤ 1 + deg_{G[S]}(w)`
  let usedAt (w : Fin n) (hw : w ∈ S) : Finset (Fin 7) :=
    insert (fvS ⟨w, hw⟩)
      ((Finset.univ.filter fun e : M.G.inducedEdges S => ⟨w, hw⟩ ∈ (M.G.induce S).ends e).image feS)
  have hused_card : ∀ (w : Fin n) (hw : w ∈ S),
      (usedAt w hw).card ≤ 1 + (M.G.induce S).degree ⟨w, hw⟩ := by
    intro w hw
    have h1 := Finset.card_insert_le (fvS ⟨w, hw⟩)
      ((Finset.univ.filter fun e : M.G.inducedEdges S => ⟨w, hw⟩ ∈ (M.G.induce S).ends e).image feS)
    have h2 : ((Finset.univ.filter fun e : M.G.inducedEdges S => ⟨w, hw⟩ ∈ (M.G.induce S).ends e).image feS).card ≤
        (M.G.induce S).degree ⟨w, hw⟩ := by
      rw [(M.G.induce S).degree_eq_card_filter]; exact Finset.card_image_le
    dsimp only [usedAt]; omega
  -- Moreover, for any edge `e` connecting `v` to `w`, `w ∈ S` and `deg_{G[S]}(w) + #{f : ends f = s(v, w)} ≤ M.G.degree w ≤ 5`!
  have hind_deg_add : ∀ (w : Fin n) (hw : w ∈ S),
      (M.G.induce S).degree ⟨w, hw⟩ + (Finset.univ.filter fun e : Fin m => M.G.ends e = s(v, w)).card ≤ 5 := by
    intro w hw
    have hdisj : Disjoint
        ((M.G.inducedEdges S).filter fun e => w ∈ M.G.ends e)
        (Finset.univ.filter fun e : Fin m => M.G.ends e = s(v, w)) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      have hv_in : v ∈ M.G.ends e := (Finset.mem_filter.mp h2).2 ▸ Sym2.mem_mk_left v w
      exact (Finset.mem_erase.mp ((M.G.mem_inducedEdges_iff S e).mp (Finset.mem_filter.mp h1).1 v hv_in)).1 rfl
    have hsub : ((M.G.inducedEdges S).filter fun e => w ∈ M.G.ends e) ∪
        (Finset.univ.filter fun e : Fin m => M.G.ends e = s(v, w)) ⊆
        Finset.univ.filter fun e : Fin m => w ∈ M.G.ends e := by
      intro e he
      rcases Finset.mem_union.mp he with h1 | h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2 ▸ Sym2.mem_mk_right v w⟩
    have hcard_ind : (M.G.induce S).degree ⟨w, hw⟩ = ((M.G.inducedEdges S).filter fun e => w ∈ M.G.ends e).card := by
      rw [(M.G.induce S).degree_eq_card_filter]
      refine Finset.card_bij (fun e _ => e.1)
        (fun e he => Finset.mem_filter.mpr ⟨e.2, by
          have hm := (Finset.mem_filter.mp he).2
          have hmap := M.G.induce_ends_map S e
          rw [← hmap, Sym2.mem_map]; exact ⟨⟨w, hw⟩, hm, rfl⟩⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hm := (Finset.mem_filter.mp he).2
          have hmap := M.G.induce_ends_map S ⟨e, (Finset.mem_filter.mp he).1⟩
          rw [← hmap, Sym2.mem_map] at hm
          rcases hm with ⟨z, hz, hzw⟩
          exact (Subtype.ext hzw : z = ⟨w, hw⟩) ▸ hz⟩, rfl⟩)
    rw [hcard_ind, ← Finset.card_union_of_disjoint hdisj]
    have h5 := M.hdeg w; rw [M.G.degree_eq_card_filter] at h5
    exact (Finset.card_le_card hsub).trans h5
  -- Greedily assign colors to the `≤ 2` incident edges of `v`!
  let incV : Finset (Fin m) := M.G.incEdges v
  have hinc_mem : ∀ e : Fin m, e ∈ incV ↔ v ∈ M.G.ends e := fun e => by simp [incV, Multigraph.incEdges]
  have hinc_card : incV.card ≤ 2 := by rw [M.G.card_incEdges]; exact hle2
  have hex_inc_col : ∃ fInc : Fin m → Fin 7,
      (∀ e₁ ∈ incV, ∀ e₂ ∈ incV, e₁ ≠ e₂ → fInc e₁ ≠ fInc e₂) ∧
      (∀ e ∈ incV, ∀ (w : Fin n) (hw : w ∈ S), M.G.ends e = s(v, w) → fInc e ∉ usedAt w hw) := by
    -- Induction on a subset `T ⊆ incV` with `T.card ≤ 2`
    suffices ∀ T : Finset (Fin m), T ⊆ incV →
        ∃ fInc : Fin m → Fin 7,
          (∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁ ≠ e₂ → fInc e₁ ≠ fInc e₂) ∧
          (∀ e ∈ T, ∀ (w : Fin n) (hw : w ∈ S), M.G.ends e = s(v, w) → fInc e ∉ usedAt w hw) from
      this incV Finset.Subset.rfl
    intro T; induction T using Finset.induction_on with
    | empty => intro _; exact ⟨fun _ => 0, by simp, by simp⟩
    | @insert e₀ T' he₀ ih =>
      intro hsub
      obtain ⟨f0, hf0_inj, hf0_av⟩ := ih ((Finset.subset_insert e₀ T').trans hsub)
      have he₀_inc : v ∈ M.G.ends e₀ := (hinc_mem e₀).mp (hsub (Finset.mem_insert_self _ _))
      have hw₀_ends := M.G.ends_eq_otherEnd he₀_inc
      let w₀ := M.G.otherEnd e₀ v he₀_inc
      have hw₀_ne : w₀ ≠ v := (M.hloop.ne_of_ends hw₀_ends).symm
      have hw₀_S : w₀ ∈ S := Finset.mem_erase.mpr ⟨hw₀_ne, Finset.mem_univ _⟩
      -- Forbidden colors for `e₀`: `usedAt w₀ hw₀_S ∪ T'.image f0`
      -- How many edges are in `T'`? At most `1` (since `insert e₀ T' ⊆ incV` and `incV.card ≤ 2`)!
      have hT'_le1 : T'.card ≤ 1 := by
        have h1 : (insert e₀ T').card ≤ 2 := (Finset.card_le_card hsub).trans hinc_card
        rw [Finset.card_insert_of_notMem he₀] at h1; omega
      have hdeg_w₀ : (M.G.induce S).degree ⟨w₀, hw₀_S⟩ ≤ 4 := by
        have h1 := hind_deg_add w₀ hw₀_S
        have hpos : 1 ≤ (Finset.univ.filter fun e : Fin m => M.G.ends e = s(v, w₀)).card :=
          Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₀_ends⟩⟩
        omega
      let forb : Finset (Fin 7) := usedAt w₀ hw₀_S ∪ T'.image f0
      have hforb_le6 : forb.card ≤ 6 := by
        have h1 := Finset.card_union_le (usedAt w₀ hw₀_S) (T'.image f0)
        have h2 := hused_card w₀ hw₀_S
        have h3 : (T'.image f0).card ≤ T'.card := Finset.card_image_le
        dsimp only [forb]; omega
      have hex_c : ∃ c : Fin 7, c ∉ forb := by
        by_contra hall; push Not at hall
        have := Finset.card_le_card (show (Finset.univ : Finset (Fin 7)) ⊆ forb from fun c _ => hall c)
        simp only [Finset.card_univ, Fintype.card_fin] at this; omega
      obtain ⟨c, hc⟩ := hex_c
      refine ⟨Function.update f0 e₀ c, ?_, ?_⟩
      · intro e₁ h1 e₂ h2 hne
        rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
        · exact absurd rfl hne
        · rw [Function.update_self, Function.update_of_ne hne.symm]
          exact fun heq => hc (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e₂, h2', heq.symm⟩))
        · rw [Function.update_of_ne hne, Function.update_self]
          exact fun heq => hc (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e₁, h1', heq⟩))
        · have h1ne : e₁ ≠ e₀ := fun h => he₀ (h ▸ h1')
          have h2ne : e₂ ≠ e₀ := fun h => he₀ (h ▸ h2')
          rw [Function.update_of_ne h1ne, Function.update_of_ne h2ne]
          exact hf0_inj e₁ h1' e₂ h2' hne
      · intro e he w hw hwe
        rcases Finset.mem_insert.mp he with rfl | he'
        · rw [Function.update_self]
          have hww₀ : w = w₀ := by
            rcases Sym2.eq_iff.mp (hwe.symm.trans hw₀_ends) with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h.symm hw₀_ne
          subst hww₀; exact fun hmem => hc (Finset.mem_union_left _ hmem)
        · have hne : e ≠ e₀ := fun h => he₀ (h ▸ he')
          rw [Function.update_of_ne hne]
          exact hf0_av e he' w hw hwe
  obtain ⟨fInc, hfInc_inj, hfInc_av⟩ := hex_inc_col
  -- Pick color `cv : Fin 7` for `v` avoiding `incV.image fInc` and `fvS` of the `≤ 2` neighbors of `v`!
  let nbColors : Finset (Fin 7) :=
    incV.biUnion fun e =>
      if h : v ∈ M.G.ends e then
        let w := M.G.otherEnd e v h
        if hw : w ∈ S then {fInc e, fvS ⟨w, hw⟩} else {fInc e}
      else ∅
  have hnb_le4 : nbColors.card ≤ 4 := by
    calc nbColors.card
        ≤ ∑ e ∈ incV, (if h : v ∈ M.G.ends e then
            let w := M.G.otherEnd e v h
            if hw : w ∈ S then ({fInc e, fvS ⟨w, hw⟩} : Finset (Fin 7)) else {fInc e}
          else ∅).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ incV, 2 := Finset.sum_le_sum fun e _ => by
          by_cases h : v ∈ M.G.ends e
          · simp only [h, ↓reduceDIte]
            by_cases hw : M.G.otherEnd e v h ∈ S
            · simp only [hw, ↓reduceDIte]; exact Finset.card_le_two
            · simp only [hw, ↓reduceDIte, Finset.card_singleton]; omega
          · simp only [h, ↓reduceDIte, Finset.card_empty]; omega
      _ = 2 * incV.card := by simp [mul_comm]
      _ ≤ 4 := by omega
  have hex_cv : ∃ cv : Fin 7, cv ∉ nbColors := by
    by_contra hall; push Not at hall
    have := Finset.card_le_card (show (Finset.univ : Finset (Fin 7)) ⊆ nbColors from fun c _ => hall c)
    simp only [Finset.card_univ, Fintype.card_fin] at this; omega
  obtain ⟨cv, hcv⟩ := hex_cv
  let fv : Fin n → Fin 7 := fun u => if hu : u ∈ S then fvS ⟨u, hu⟩ else cv
  let fe : Fin m → Fin 7 := fun e => if he : e ∈ M.G.inducedEdges S then feS ⟨e, he⟩ else fInc e
  have hmem_ind_iff : ∀ e : Fin m, e ∈ M.G.inducedEdges S ↔ e ∉ incV := fun e => by
    constructor
    · intro h1 h2; exact (Finset.mem_erase.mp ((M.G.mem_inducedEdges_iff S e).mp h1 v ((hinc_mem e).mp h2))).1 rfl
    · intro h2; exact hnot_inc_in_S e fun hv => h2 ((hinc_mem e).mpr hv)
  have hcv_av : ∀ e ∈ incV, ∀ (w : Fin n) (hw : w ∈ S), M.G.ends e = s(v, w) → cv ≠ fInc e ∧ cv ≠ fvS ⟨w, hw⟩ := by
    intro e he w hw hwe
    have hve : v ∈ M.G.ends e := (hinc_mem e).mp he
    have hoth : M.G.otherEnd e v hve = w := M.G.otherEnd_eq_of_ends hwe hve
    have hmem_nb : ∀ x ∈ ({fInc e, fvS ⟨w, hw⟩} : Finset (Fin 7)), x ∈ nbColors := fun x hx => by
      refine Finset.mem_biUnion.mpr ⟨e, he, ?_⟩
      simp only [hve, hoth, hw, ↓reduceDIte]; exact hx
    exact ⟨fun h => hcv (h ▸ hmem_nb _ (by simp)), fun h => hcv (h ▸ hmem_nb _ (by simp))⟩
  refine M.hnot ⟨fv, fe, ?_, ?_, ?_⟩
  · -- Adjacent vertices have distinct colors
    intro e u w he
    by_cases heS : e ∈ M.G.inducedEdges S
    · have huS : u ∈ S := (M.G.mem_inducedEdges_iff S e).mp heS u (he ▸ Sym2.mem_mk_left _ _)
      have hwS : w ∈ S := (M.G.mem_inducedEdges_iff S e).mp heS w (he ▸ Sym2.mem_mk_right _ _)
      simp only [fv, huS, hwS, ↓reduceDIte]
      have he' : (M.G.induce S).ends ⟨e, heS⟩ = s(⟨u, huS⟩, ⟨w, hwS⟩) := by
        apply Sym2.map.injective Subtype.val_injective
        rw [M.G.induce_ends_map S ⟨e, heS⟩, Sym2.map_mk]; exact he
      exact hS1 ⟨e, heS⟩ ⟨u, huS⟩ ⟨w, hwS⟩ he'
    · have he_inc : e ∈ incV := by by_contra h; exact heS ((hmem_ind_iff e).mpr h)
      have hv_e : v ∈ M.G.ends e := (hinc_mem e).mp he_inc
      rw [he, Sym2.mem_iff] at hv_e
      rcases hv_e with rfl | rfl
      · have hwS : w ∈ S := Finset.mem_erase.mpr ⟨(M.hloop.ne_of_ends he).symm, Finset.mem_univ _⟩
        have hv_nS : v ∉ S := fun h => (Finset.mem_erase.mp h).1 rfl
        simp only [fv, hv_nS, hwS, ↓reduceDIte]
        exact (hcv_av e he_inc w hwS he).2
      · have huS : u ∈ S := Finset.mem_erase.mpr ⟨M.hloop.ne_of_ends he, Finset.mem_univ _⟩
        have hv_nS : v ∉ S := fun h => (Finset.mem_erase.mp h).1 rfl
        simp only [fv, huS, hv_nS, ↓reduceDIte]
        exact (hcv_av e he_inc u huS (he.trans Sym2.eq_swap)).2.symm
  · -- Distinct incident edges have distinct colors
    intro e₁ e₂ hne ⟨w, hw1, hw2⟩
    by_cases h1 : e₁ ∈ M.G.inducedEdges S <;> by_cases h2 : e₂ ∈ M.G.inducedEdges S
    · simp only [fe, h1, h2, ↓reduceDIte]
      have hwS : w ∈ S := (M.G.mem_inducedEdges_iff S e₁).mp h1 w hw1
      have hw1' : ⟨w, hwS⟩ ∈ (M.G.induce S).ends ⟨e₁, h1⟩ := by
        have hmap := M.G.induce_ends_map S ⟨e₁, h1⟩
        rw [← hmap, Sym2.mem_map] at hw1
        rcases hw1 with ⟨z, hz, hzw⟩; exact (Subtype.ext hzw : z = ⟨w, hwS⟩) ▸ hz
      have hw2' : ⟨w, hwS⟩ ∈ (M.G.induce S).ends ⟨e₂, h2⟩ := by
        have hmap := M.G.induce_ends_map S ⟨e₂, h2⟩
        rw [← hmap, Sym2.mem_map] at hw2
        rcases hw2 with ⟨z, hz, hzw⟩; exact (Subtype.ext hzw : z = ⟨w, hwS⟩) ▸ hz
      exact hS2 ⟨e₁, h1⟩ ⟨e₂, h2⟩ (fun h => hne (congrArg Subtype.val h)) ⟨⟨w, hwS⟩, hw1', hw2'⟩
    · simp only [fe, h1, h2, ↓reduceDIte]
      have hwS : w ∈ S := (M.G.mem_inducedEdges_iff S e₁).mp h1 w hw1
      have h2_inc : e₂ ∈ incV := by by_contra h; exact h2 ((hmem_ind_iff e₂).mpr h)
      have hv_e2 : v ∈ M.G.ends e₂ := (hinc_mem e₂).mp h2_inc
      have hw_ne_v : w ≠ v := (Finset.mem_erase.mp hwS).1
      have he2_ends : M.G.ends e₂ = s(v, w) := by
        have hz := M.G.ends_eq_otherEnd hv_e2
        rw [hz, Sym2.mem_iff] at hw2
        rcases hw2 with rfl | hw2_eq; exact absurd rfl hw_ne_v; exact hw2_eq ▸ hz
      have hnot := hfInc_av e₂ h2_inc w hwS he2_ends
      have hw1' : ⟨w, hwS⟩ ∈ (M.G.induce S).ends ⟨e₁, h1⟩ := by
        have hmap := M.G.induce_ends_map S ⟨e₁, h1⟩
        rw [← hmap, Sym2.mem_map] at hw1
        rcases hw1 with ⟨z, hz, hzw⟩; exact (Subtype.ext hzw : z = ⟨w, hwS⟩) ▸ hz
      exact fun heq => hnot (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨⟨e₁, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1'⟩, heq⟩))
    · simp only [fe, h1, h2, ↓reduceDIte]
      have hwS : w ∈ S := (M.G.mem_inducedEdges_iff S e₂).mp h2 w hw2
      have h1_inc : e₁ ∈ incV := by by_contra h; exact h1 ((hmem_ind_iff e₁).mpr h)
      have hv_e1 : v ∈ M.G.ends e₁ := (hinc_mem e₁).mp h1_inc
      have hw_ne_v : w ≠ v := (Finset.mem_erase.mp hwS).1
      have he1_ends : M.G.ends e₁ = s(v, w) := by
        have hz := M.G.ends_eq_otherEnd hv_e1
        rw [hz, Sym2.mem_iff] at hw1
        rcases hw1 with rfl | hw1_eq; exact absurd rfl hw_ne_v; exact hw1_eq ▸ hz
      have hnot := hfInc_av e₁ h1_inc w hwS he1_ends
      have hw2' : ⟨w, hwS⟩ ∈ (M.G.induce S).ends ⟨e₂, h2⟩ := by
        have hmap := M.G.induce_ends_map S ⟨e₂, h2⟩
        rw [← hmap, Sym2.mem_map] at hw2
        rcases hw2 with ⟨z, hz, hzw⟩; exact (Subtype.ext hzw : z = ⟨w, hwS⟩) ▸ hz
      exact fun heq => hnot (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨⟨e₂, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2'⟩, heq.symm⟩))
    · simp only [fe, h1, h2, ↓reduceDIte]
      have h1_inc : e₁ ∈ incV := by by_contra h; exact h1 ((hmem_ind_iff e₁).mpr h)
      have h2_inc : e₂ ∈ incV := by by_contra h; exact h2 ((hmem_ind_iff e₂).mpr h)
      exact hfInc_inj e₁ h1_inc e₂ h2_inc hne
  · -- Vertex and incident edge have distinct colors
    intro u e hue
    by_cases heS : e ∈ M.G.inducedEdges S
    · have huS : u ∈ S := (M.G.mem_inducedEdges_iff S e).mp heS u hue
      simp only [fv, fe, huS, heS, ↓reduceDIte]
      have hue' : ⟨u, huS⟩ ∈ (M.G.induce S).ends ⟨e, heS⟩ := by
        have hmap := M.G.induce_ends_map S ⟨e, heS⟩
        rw [← hmap, Sym2.mem_map] at hue
        rcases hue with ⟨z, hz, hzu⟩; exact (Subtype.ext hzu : z = ⟨u, huS⟩) ▸ hz
      exact hS3 ⟨u, huS⟩ ⟨e, heS⟩ hue'
    · have he_inc : e ∈ incV := by by_contra h; exact heS ((hmem_ind_iff e).mpr h)
      have hv_e : v ∈ M.G.ends e := (hinc_mem e).mp he_inc
      by_cases huv : u = v
      · subst huv
        have hv_nS : u ∉ S := fun h => (Finset.mem_erase.mp h).1 rfl
        simp only [fv, fe, hv_nS, heS, ↓reduceDIte]
        have hw := M.G.ends_eq_otherEnd hv_e
        let w := M.G.otherEnd e u hv_e
        have hwS : w ∈ S := Finset.mem_erase.mpr ⟨(M.hloop.ne_of_ends hw).symm, Finset.mem_univ _⟩
        exact (hcv_av e he_inc w hwS hw).1
      · have huS : u ∈ S := Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩
        simp only [fv, fe, huS, heS, ↓reduceDIte]
        have he_ends : M.G.ends e = s(v, u) := by
          have hz := M.G.ends_eq_otherEnd hv_e
          rw [hz, Sym2.mem_iff] at hue
          rcases hue with rfl | hue_eq; exact absurd rfl huv; exact hue_eq ▸ hz
        exact fun heq => hfInc_av e he_inc u huS he_ends (heq ▸ Finset.mem_insert_self _ _)

/-- **Kostochka (1996), Lemma 6:** A minimal counterexample has no cut-vertex (no decomposition
into two proper subgraphs overlapping at a single vertex `w` with all edges contained in one side). -/
private lemma MinCounterexample.no_cut_vertex {n m : ℕ} (M : MinCounterexample n m)
    (A B : Finset (Fin n)) (w : Fin n)
    (hcov : A ∪ B = Finset.univ) (hinter : A ∩ B = {w})
    (hA : A.card < n) (hB : B.card < n)
    (hno_cross : ∀ e : Fin m, (∀ x ∈ M.G.ends e, x ∈ A) ∨ (∀ x ∈ M.G.ends e, x ∈ B)) :
    False := by
  have hcolA : (M.G.induce A).TotalColorable 7 :=
    M.hminV (M.G.induce A) (M.G.induce_isLoopless M.hloop A)
      (fun u => (M.G.induce_degree_le A u).trans (M.hdeg u.1)) (by simp [hA])
  have hcolB : (M.G.induce B).TotalColorable 7 :=
    M.hminV (M.G.induce B) (M.G.induce_isLoopless M.hloop B)
      (fun u => (M.G.induce_degree_le B u).trans (M.hdeg u.1)) (by simp [hB])
  obtain ⟨fvA, feA, hA1, hA2, hA3⟩ := hcolA
  obtain ⟨fvB, feB, hB1, hB2, hB3⟩ := hcolB
  have hwA : w ∈ A := (Finset.mem_inter.mp (hinter ▸ Finset.mem_singleton_self w)).1
  have hwB : w ∈ B := (Finset.mem_inter.mp (hinter ▸ Finset.mem_singleton_self w)).2
  -- Edge sets `M.G.inducedEdges A` and `M.G.inducedEdges B` are DISJOINT!
  -- Why? Because any edge in both would have both endpoints in `A ∩ B = {w}`, a loop!
  have hdisj_AB : Disjoint (M.G.inducedEdges A) (M.G.inducedEdges B) := by
    rw [Finset.disjoint_left]; intro e heA heB
    induction hg : M.G.ends e using Sym2.ind with
    | _ x y =>
      have hx : x = w := Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr
        ⟨(M.G.mem_inducedEdges_iff A e).mp heA x (hg ▸ Sym2.mem_mk_left _ _),
         (M.G.mem_inducedEdges_iff B e).mp heB x (hg ▸ Sym2.mem_mk_left _ _)⟩)
      have hy : y = w := Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr
        ⟨(M.G.mem_inducedEdges_iff A e).mp heA y (hg ▸ Sym2.mem_mk_right _ _),
         (M.G.mem_inducedEdges_iff B e).mp heB y (hg ▸ Sym2.mem_mk_right _ _)⟩)
      exact M.hloop.ne_of_ends hg (hx.trans hy.symm)
  -- Colors of edges incident to `w` in `A` and in `B`
  let EA := Finset.univ.filter fun e : M.G.inducedEdges A => ⟨w, hwA⟩ ∈ (M.G.induce A).ends e
  let EB := Finset.univ.filter fun e : M.G.inducedEdges B => ⟨w, hwB⟩ ∈ (M.G.induce B).ends e
  let SA := EA.image feA
  let SB := EB.image feB
  have hwa : fvA ⟨w, hwA⟩ ∉ SA := by
    intro hmem; obtain ⟨e, he, hfe⟩ := Finset.mem_image.mp hmem
    exact hA3 ⟨w, hwA⟩ e (Finset.mem_filter.mp he).2 hfe.symm
  have hwb : fvB ⟨w, hwB⟩ ∉ SB := by
    intro hmem; obtain ⟨e, he, hfe⟩ := Finset.mem_image.mp hmem
    exact hB3 ⟨w, hwB⟩ e (Finset.mem_filter.mp he).2 hfe.symm
  have hsum_card : SA.card + SB.card ≤ 6 := by
    have hSA : SA.card ≤ EA.card := Finset.card_image_le
    have hSB : SB.card ≤ EB.card := Finset.card_image_le
    have hEA_eq : EA.card = ((M.G.inducedEdges A).filter fun e => w ∈ M.G.ends e).card := by
      refine Finset.card_bij (fun e _ => e.1)
        (fun e he => Finset.mem_filter.mpr ⟨e.2, by
          have hm := (Finset.mem_filter.mp he).2
          rw [← M.G.induce_ends_map A e, Sym2.mem_map]; exact ⟨⟨w, hwA⟩, hm, rfl⟩⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hm := (Finset.mem_filter.mp he).2
          rw [← M.G.induce_ends_map A ⟨e, (Finset.mem_filter.mp he).1⟩, Sym2.mem_map] at hm
          rcases hm with ⟨z, hz, hzw⟩; exact (Subtype.ext hzw : z = ⟨_, _⟩) ▸ hz⟩, rfl⟩)
    have hEB_eq : EB.card = ((M.G.inducedEdges B).filter fun e => w ∈ M.G.ends e).card := by
      refine Finset.card_bij (fun e _ => e.1)
        (fun e he => Finset.mem_filter.mpr ⟨e.2, by
          have hm := (Finset.mem_filter.mp he).2
          rw [← M.G.induce_ends_map B e, Sym2.mem_map]; exact ⟨⟨w, hwB⟩, hm, rfl⟩⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hm := (Finset.mem_filter.mp he).2
          rw [← M.G.induce_ends_map B ⟨e, (Finset.mem_filter.mp he).1⟩, Sym2.mem_map] at hm
          rcases hm with ⟨z, hz, hzw⟩; exact (Subtype.ext hzw : z = ⟨_, _⟩) ▸ hz⟩, rfl⟩)
    have hdisj_f : Disjoint ((M.G.inducedEdges A).filter fun e => w ∈ M.G.ends e)
        ((M.G.inducedEdges B).filter fun e => w ∈ M.G.ends e) :=
      Finset.disjoint_filter_filter hdisj_AB
    have hsub_deg : ((M.G.inducedEdges A).filter fun e => w ∈ M.G.ends e) ∪
        ((M.G.inducedEdges B).filter fun e => w ∈ M.G.ends e) ⊆
        Finset.univ.filter fun e : Fin m => w ∈ M.G.ends e := by
      intro e he; rcases Finset.mem_union.mp he with h | h <;>
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩
    have h5 := M.hdeg w; rw [M.G.degree_eq_card_filter] at h5
    have hle := Finset.card_le_card hsub_deg
    rw [Finset.card_union_of_disjoint hdisj_f] at hle
    omega
  obtain ⟨σ, hσ_w, hσ_disj⟩ := exists_perm_avoid_sets (fvA ⟨w, hwA⟩) (fvB ⟨w, hwB⟩) SA SB hwa hwb hsum_card
  -- Glue `(fvA, feA)` on `A` and `(σ ∘ fvB, σ ∘ feB)` on `B`!
  have hmemB_of_nA : ∀ u : Fin n, u ∉ A → u ∈ B := fun u hu => by
    have hmem : u ∈ A ∪ B := hcov ▸ Finset.mem_univ u
    exact (Finset.mem_union.mp hmem).resolve_left hu
  have he_in_B_of_nA : ∀ e : Fin m, e ∉ M.G.inducedEdges A → e ∈ M.G.inducedEdges B := fun e he => by
    rcases hno_cross e with h1 | h2
    · exact absurd ((M.G.mem_inducedEdges_iff A e).mpr h1) he
    · exact (M.G.mem_inducedEdges_iff B e).mpr h2
  let fv : Fin n → Fin 7 := fun u => if hu : u ∈ A then fvA ⟨u, hu⟩ else σ (fvB ⟨u, hmemB_of_nA u hu⟩)
  let fe : Fin m → Fin 7 := fun e => if he : e ∈ M.G.inducedEdges A then feA ⟨e, he⟩ else σ (feB ⟨e, he_in_B_of_nA e he⟩)
  have hfv_B : ∀ (u : Fin n) (huB : u ∈ B), fv u = σ (fvB ⟨u, huB⟩) := by
    intro u huB
    by_cases huA : u ∈ A
    · have huw : u = w := Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨huA, huB⟩)
      subst huw; simp only [fv, huA, ↓reduceDIte]; exact hσ_w.symm
    · simp only [fv, huA, ↓reduceDIte]
  refine M.hnot ⟨fv, fe, ?_, ?_, ?_⟩
  · intro e u v he
    by_cases heA : e ∈ M.G.inducedEdges A
    · have huA : u ∈ A := (M.G.mem_inducedEdges_iff A e).mp heA u (he ▸ Sym2.mem_mk_left _ _)
      have hvA : v ∈ A := (M.G.mem_inducedEdges_iff A e).mp heA v (he ▸ Sym2.mem_mk_right _ _)
      simp only [fv, huA, hvA, ↓reduceDIte]
      have he' : (M.G.induce A).ends ⟨e, heA⟩ = s(⟨u, huA⟩, ⟨v, hvA⟩) := by
        apply Sym2.map.injective Subtype.val_injective
        rw [M.G.induce_ends_map A ⟨e, heA⟩, Sym2.map_mk]; exact he
      exact hA1 ⟨e, heA⟩ ⟨u, huA⟩ ⟨v, hvA⟩ he'
    · have heB : e ∈ M.G.inducedEdges B := he_in_B_of_nA e heA
      have huB : u ∈ B := (M.G.mem_inducedEdges_iff B e).mp heB u (he ▸ Sym2.mem_mk_left _ _)
      have hvB : v ∈ B := (M.G.mem_inducedEdges_iff B e).mp heB v (he ▸ Sym2.mem_mk_right _ _)
      rw [hfv_B u huB, hfv_B v hvB]
      have he' : (M.G.induce B).ends ⟨e, heB⟩ = s(⟨u, huB⟩, ⟨v, hvB⟩) := by
        apply Sym2.map.injective Subtype.val_injective
        rw [M.G.induce_ends_map B ⟨e, heB⟩, Sym2.map_mk]; exact he
      exact fun h => hB1 ⟨e, heB⟩ ⟨u, huB⟩ ⟨v, hvB⟩ he' (σ.injective h)
  · intro e₁ e₂ hne ⟨u, hu1, hu2⟩
    by_cases h1 : e₁ ∈ M.G.inducedEdges A <;> by_cases h2 : e₂ ∈ M.G.inducedEdges A
    · simp only [fe, h1, h2, ↓reduceDIte]
      have huA : u ∈ A := (M.G.mem_inducedEdges_iff A e₁).mp h1 u hu1
      have hu1' : ⟨u, huA⟩ ∈ (M.G.induce A).ends ⟨e₁, h1⟩ := by
        rw [← M.G.induce_ends_map A ⟨e₁, h1⟩, Sym2.mem_map] at hu1
        rcases hu1 with ⟨z, hz, hzu⟩; exact (Subtype.ext hzu : z = ⟨_, _⟩) ▸ hz
      have hu2' : ⟨u, huA⟩ ∈ (M.G.induce A).ends ⟨e₂, h2⟩ := by
        rw [← M.G.induce_ends_map A ⟨e₂, h2⟩, Sym2.mem_map] at hu2
        rcases hu2 with ⟨z, hz, hzu⟩; exact (Subtype.ext hzu : z = ⟨_, _⟩) ▸ hz
      exact hA2 ⟨e₁, h1⟩ ⟨e₂, h2⟩ (fun h => hne (congrArg Subtype.val h)) ⟨⟨u, huA⟩, hu1', hu2'⟩
    · simp only [fe, h1, h2, ↓reduceDIte]
      have h2B := he_in_B_of_nA e₂ h2
      have huA : u ∈ A := (M.G.mem_inducedEdges_iff A e₁).mp h1 u hu1
      have huB : u ∈ B := (M.G.mem_inducedEdges_iff B e₂).mp h2B u hu2
      have huw : u = w := Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨huA, huB⟩)
      subst huw
      have hw1' : ⟨u, hwA⟩ ∈ (M.G.induce A).ends ⟨e₁, h1⟩ := by
        rw [← M.G.induce_ends_map A ⟨e₁, h1⟩, Sym2.mem_map] at hu1
        rcases hu1 with ⟨z, hz, hzu⟩; exact (Subtype.ext hzu : z = ⟨_, _⟩) ▸ hz
      have hw2' : ⟨u, hwB⟩ ∈ (M.G.induce B).ends ⟨e₂, h2B⟩ := by
        rw [← M.G.induce_ends_map B ⟨e₂, h2B⟩, Sym2.mem_map] at hu2
        rcases hu2 with ⟨z, hz, hzu⟩; exact (Subtype.ext hzu : z = ⟨_, _⟩) ▸ hz
      have hA_in : feA ⟨e₁, h1⟩ ∈ SA := Finset.mem_image.mpr ⟨⟨e₁, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1'⟩, rfl⟩
      have hB_in : feB ⟨e₂, h2B⟩ ∈ SB := Finset.mem_image.mpr ⟨⟨e₂, h2B⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2'⟩, rfl⟩
      exact fun h => hσ_disj _ hB_in (h ▸ hA_in)
    · simp only [fe, h1, h2, ↓reduceDIte]
      have h1B := he_in_B_of_nA e₁ h1
      have huB : u ∈ B := (M.G.mem_inducedEdges_iff B e₁).mp h1B u hu1
      have huA : u ∈ A := (M.G.mem_inducedEdges_iff A e₂).mp h2 u hu2
      have huw : u = w := Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨huA, huB⟩)
      subst huw
      have hw1' : ⟨u, hwB⟩ ∈ (M.G.induce B).ends ⟨e₁, h1B⟩ := by
        rw [← M.G.induce_ends_map B ⟨e₁, h1B⟩, Sym2.mem_map] at hu1
        rcases hu1 with ⟨z, hz, hzu⟩; exact (Subtype.ext hzu : z = ⟨_, _⟩) ▸ hz
      have hw2' : ⟨u, hwA⟩ ∈ (M.G.induce A).ends ⟨e₂, h2⟩ := by
        rw [← M.G.induce_ends_map A ⟨e₂, h2⟩, Sym2.mem_map] at hu2
        rcases hu2 with ⟨z, hz, hzu⟩; exact (Subtype.ext hzu : z = ⟨_, _⟩) ▸ hz
      have hA_in : feA ⟨e₂, h2⟩ ∈ SA := Finset.mem_image.mpr ⟨⟨e₂, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2'⟩, rfl⟩
      have hB_in : feB ⟨e₁, h1B⟩ ∈ SB := Finset.mem_image.mpr ⟨⟨e₁, h1B⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1'⟩, rfl⟩
      exact fun h => hσ_disj _ hB_in (h.symm ▸ hA_in)
    · simp only [fe, h1, h2, ↓reduceDIte]
      have h1B := he_in_B_of_nA e₁ h1
      have h2B := he_in_B_of_nA e₂ h2
      have huB : u ∈ B := (M.G.mem_inducedEdges_iff B e₁).mp h1B u hu1
      have hu1' : ⟨u, huB⟩ ∈ (M.G.induce B).ends ⟨e₁, h1B⟩ := by
        rw [← M.G.induce_ends_map B ⟨e₁, h1B⟩, Sym2.mem_map] at hu1
        rcases hu1 with ⟨z, hz, hzu⟩; exact (Subtype.ext hzu : z = ⟨_, _⟩) ▸ hz
      have hu2' : ⟨u, huB⟩ ∈ (M.G.induce B).ends ⟨e₂, h2B⟩ := by
        rw [← M.G.induce_ends_map B ⟨e₂, h2B⟩, Sym2.mem_map] at hu2
        rcases hu2 with ⟨z, hz, hzu⟩; exact (Subtype.ext hzu : z = ⟨_, _⟩) ▸ hz
      exact fun h => hB2 ⟨e₁, h1B⟩ ⟨e₂, h2B⟩ (fun heq => hne (congrArg Subtype.val heq)) ⟨⟨u, huB⟩, hu1', hu2'⟩ (σ.injective h)
  · intro u e hue
    by_cases heA : e ∈ M.G.inducedEdges A
    · have huA : u ∈ A := (M.G.mem_inducedEdges_iff A e).mp heA u hue
      simp only [fv, fe, huA, heA, ↓reduceDIte]
      have hue' : ⟨u, huA⟩ ∈ (M.G.induce A).ends ⟨e, heA⟩ := by
        rw [← M.G.induce_ends_map A ⟨e, heA⟩, Sym2.mem_map] at hue
        rcases hue with ⟨z, hz, hzu⟩; exact (Subtype.ext hzu : z = ⟨_, _⟩) ▸ hz
      exact hA3 ⟨u, huA⟩ ⟨e, heA⟩ hue'
    · have heB := he_in_B_of_nA e heA
      have huB : u ∈ B := (M.G.mem_inducedEdges_iff B e).mp heB u hue
      rw [hfv_B u huB]; simp only [fe, heA, ↓reduceDIte]
      have hue' : ⟨u, huB⟩ ∈ (M.G.induce B).ends ⟨e, heB⟩ := by
        rw [← M.G.induce_ends_map B ⟨e, heB⟩, Sym2.mem_map] at hue
        rcases hue with ⟨z, hz, hzu⟩; exact (Subtype.ext hzu : z = ⟨_, _⟩) ▸ hz
      exact fun h => hB3 ⟨u, huB⟩ ⟨e, heB⟩ hue' (σ.injective h)

/-- Corollary of Lemma 6: a minimal counterexample is connected (no proper nonempty `0`-edge cut). -/
private lemma MinCounterexample.no_zero_cut {n m : ℕ} (M : MinCounterexample n m)
    (A : Finset (Fin n)) (hA1 : A.Nonempty) (hA2 : (Finset.univ \ A).Nonempty)
    (hcut : M.G.cutEdges A = ∅) : False := by
  let B := Finset.univ \ A
  have hAltn : A.card < n := by
    obtain ⟨b, hb⟩ := hA2
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ A,
      fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ Finset.mem_univ b)⟩)
    simpa using hlt
  have hBltn : B.card < n := by
    obtain ⟨a, ha⟩ := hA1
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ B,
      fun h => (Finset.mem_sdiff.mp (h ▸ Finset.mem_univ a)).2 ha⟩)
    simpa using hlt
  obtain ⟨fvA, feA, hA_1, hA_2, hA_3⟩ :=
    M.hminV (M.G.induce A) (M.G.induce_isLoopless M.hloop A)
      (fun u => (M.G.induce_degree_le A u).trans (M.hdeg u.1)) (by simp [hAltn])
  obtain ⟨fvB, feB, hB_1, hB_2, hB_3⟩ :=
    M.hminV (M.G.induce B) (M.G.induce_isLoopless M.hloop B)
      (fun u => (M.G.induce_degree_le B u).trans (M.hdeg u.1)) (by simp [hBltn])
  have he_or : ∀ e : Fin m, e ∈ M.G.inducedEdges A ∨ e ∈ M.G.inducedEdges B := by
    intro e
    induction hg : M.G.ends e using Sym2.ind with
    | _ x y =>
      by_cases hx : x ∈ A
      · by_cases hy : y ∈ A
        · left; exact (M.G.mem_inducedEdges_iff A e).mpr fun z hz => by
            rw [hg, Sym2.mem_iff] at hz; rcases hz with rfl | rfl; exact hx; exact hy
        · exfalso
          have hmem : e ∈ M.G.cutEdges A := (M.G.mem_cutEdges A e).mpr ⟨x, y, hg, hx, hy⟩
          rw [hcut] at hmem; exact Finset.notMem_empty _ hmem
      · by_cases hy : y ∈ A
        · exfalso
          have hmem : e ∈ M.G.cutEdges A := (M.G.mem_cutEdges A e).mpr ⟨y, x, hg.trans Sym2.eq_swap, hy, hx⟩
          rw [hcut] at hmem; exact Finset.notMem_empty _ hmem
        · right; exact (M.G.mem_inducedEdges_iff B e).mpr fun z hz => by
            rw [hg, Sym2.mem_iff] at hz
            rcases hz with rfl | rfl <;> exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by assumption⟩
  let fv : Fin n → Fin 7 := fun u => if hu : u ∈ A then fvA ⟨u, hu⟩ else fvB ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩⟩
  let fe : Fin m → Fin 7 := fun e => if he : e ∈ M.G.inducedEdges A then feA ⟨e, he⟩ else feB ⟨e, (he_or e).resolve_left he⟩
  refine M.hnot ⟨fv, fe, ?_, ?_, ?_⟩
  · intro e u v he
    by_cases heA : e ∈ M.G.inducedEdges A
    · have huA := (M.G.mem_inducedEdges_iff A e).mp heA u (he ▸ Sym2.mem_mk_left _ _)
      have hvA := (M.G.mem_inducedEdges_iff A e).mp heA v (he ▸ Sym2.mem_mk_right _ _)
      simp only [fv, huA, hvA, ↓reduceDIte]
      exact hA_1 ⟨e, heA⟩ ⟨u, huA⟩ ⟨v, hvA⟩ (by
        apply Sym2.map.injective Subtype.val_injective; rw [M.G.induce_ends_map A ⟨e, heA⟩, Sym2.map_mk]; exact he)
    · have heB := (he_or e).resolve_left heA
      have huB := (M.G.mem_inducedEdges_iff B e).mp heB u (he ▸ Sym2.mem_mk_left _ _)
      have hvB := (M.G.mem_inducedEdges_iff B e).mp heB v (he ▸ Sym2.mem_mk_right _ _)
      have huA : u ∉ A := (Finset.mem_sdiff.mp huB).2
      have hvA : v ∉ A := (Finset.mem_sdiff.mp hvB).2
      simp only [fv, huA, hvA, ↓reduceDIte]
      exact hB_1 ⟨e, heB⟩ ⟨u, huB⟩ ⟨v, hvB⟩ (by
        apply Sym2.map.injective Subtype.val_injective; rw [M.G.induce_ends_map B ⟨e, heB⟩, Sym2.map_mk]; exact he)
  · intro e₁ e₂ hne ⟨u, hu1, hu2⟩
    by_cases h1 : e₁ ∈ M.G.inducedEdges A
    · have huA := (M.G.mem_inducedEdges_iff A e₁).mp h1 u hu1
      have h2 : e₂ ∈ M.G.inducedEdges A := by
        by_contra h2n; exact (Finset.mem_sdiff.mp ((M.G.mem_inducedEdges_iff B e₂).mp ((he_or e₂).resolve_left h2n) u hu2)).2 huA
      simp only [fe, h1, h2, ↓reduceDIte]
      have hu1' : ⟨u, huA⟩ ∈ (M.G.induce A).ends ⟨e₁, h1⟩ := by
        rw [← M.G.induce_ends_map A ⟨e₁, h1⟩, Sym2.mem_map] at hu1; rcases hu1 with ⟨z, hz, hzu⟩; exact (Subtype.ext hzu : z = ⟨_, _⟩) ▸ hz
      have hu2' : ⟨u, huA⟩ ∈ (M.G.induce A).ends ⟨e₂, h2⟩ := by
        rw [← M.G.induce_ends_map A ⟨e₂, h2⟩, Sym2.mem_map] at hu2; rcases hu2 with ⟨z, hz, hzu⟩; exact (Subtype.ext hzu : z = ⟨_, _⟩) ▸ hz
      exact hA_2 ⟨e₁, h1⟩ ⟨e₂, h2⟩ (fun h => hne (congrArg Subtype.val h)) ⟨⟨u, huA⟩, hu1', hu2'⟩
    · have h1B := (he_or e₁).resolve_left h1
      have huB := (M.G.mem_inducedEdges_iff B e₁).mp h1B u hu1
      have h2 : e₂ ∉ M.G.inducedEdges A := fun h2A =>
        (Finset.mem_sdiff.mp huB).2 ((M.G.mem_inducedEdges_iff A e₂).mp h2A u hu2)
      have h2B := (he_or e₂).resolve_left h2
      simp only [fe, h1, h2, ↓reduceDIte]
      have hu1' : ⟨u, huB⟩ ∈ (M.G.induce B).ends ⟨e₁, h1B⟩ := by
        rw [← M.G.induce_ends_map B ⟨e₁, h1B⟩, Sym2.mem_map] at hu1; rcases hu1 with ⟨z, hz, hzu⟩; exact (Subtype.ext hzu : z = ⟨_, _⟩) ▸ hz
      have hu2' : ⟨u, huB⟩ ∈ (M.G.induce B).ends ⟨e₂, h2B⟩ := by
        rw [← M.G.induce_ends_map B ⟨e₂, h2B⟩, Sym2.mem_map] at hu2; rcases hu2 with ⟨z, hz, hzu⟩; exact (Subtype.ext hzu : z = ⟨_, _⟩) ▸ hz
      exact hB_2 ⟨e₁, h1B⟩ ⟨e₂, h2B⟩ (fun h => hne (congrArg Subtype.val h)) ⟨⟨u, huB⟩, hu1', hu2'⟩
  · intro u e hue
    by_cases heA : e ∈ M.G.inducedEdges A
    · have huA := (M.G.mem_inducedEdges_iff A e).mp heA u hue
      simp only [fv, fe, huA, heA, ↓reduceDIte]
      have hue' : ⟨u, huA⟩ ∈ (M.G.induce A).ends ⟨e, heA⟩ := by
        rw [← M.G.induce_ends_map A ⟨e, heA⟩, Sym2.mem_map] at hue; rcases hue with ⟨z, hz, hzu⟩; exact (Subtype.ext hzu : z = ⟨_, _⟩) ▸ hz
      exact hA_3 ⟨u, huA⟩ ⟨e, heA⟩ hue'
    · have heB := (he_or e).resolve_left heA
      have huB := (M.G.mem_inducedEdges_iff B e).mp heB u hue
      have huA : u ∉ A := (Finset.mem_sdiff.mp huB).2
      simp only [fv, fe, huA, heA, ↓reduceDIte]
      have hue' : ⟨u, huB⟩ ∈ (M.G.induce B).ends ⟨e, heB⟩ := by
        rw [← M.G.induce_ends_map B ⟨e, heB⟩, Sym2.mem_map] at hue; rcases hue with ⟨z, hz, hzu⟩; exact (Subtype.ext hzu : z = ⟨_, _⟩) ▸ hz
      exact hB_3 ⟨u, huB⟩ ⟨e, heB⟩ hue'

/-- Corollary of Lemma 6 and `degree ≥ 3`: a minimal counterexample has NO `1`-edge cut! -/
private lemma MinCounterexample.no_one_cut {n m : ℕ} (M : MinCounterexample n m)
    (A : Finset (Fin n)) (hcut : (M.G.cutEdges A).card = 1) : False := by
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hcut
  have he₀_mem : e₀ ∈ M.G.cutEdges A := by rw [he₀]; simp
  obtain ⟨x, y, hxy, hx, hy⟩ := (M.G.mem_cutEdges A e₀).mp he₀_mem
  by_cases hA1 : A.card = 1
  · have hAx : A = {x} := by
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hA1
      have : x = z := Finset.mem_singleton.mp (hz ▸ hx)
      rw [hz, this]
    have hdegx : M.G.degree x = 1 := by
      rw [M.G.degree_eq_card_filter]
      have heq : (Finset.univ.filter fun e : Fin m => x ∈ M.G.ends e) = M.G.cutEdges A := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, M.G.mem_cutEdges, hAx, Finset.mem_singleton]
        constructor
        · intro hxe; have hz := M.G.ends_eq_otherEnd hxe
          exact ⟨x, M.G.otherEnd e x hxe, hz, rfl, (M.hloop.ne_of_ends hz).symm⟩
        · rintro ⟨a, b, hab, rfl, _⟩; exact hab ▸ Sym2.mem_mk_left _ _
      rw [heq, hcut]
    have := M.degree_ge_three x; omega
  · have hA_ge2 : 2 ≤ A.card := by
      have hpos : 0 < A.card := Finset.card_pos.mpr ⟨x, hx⟩; omega
    let B := insert x (Finset.univ \ A)
    have hcov : A ∪ B = Finset.univ := by
      ext u; simp only [B, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
      by_cases hu : u ∈ A; exact Or.inl hu; exact Or.inr (Or.inr hu)
    have hinter : A ∩ B = {x} := by
      ext u; simp only [B, Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨huA, rfl | huA'⟩; rfl; exact absurd huA huA'
      · rintro rfl; exact ⟨hx, Or.inl rfl⟩
    have hAltn : A.card < n := by
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ A,
        fun h => hy (h ▸ Finset.mem_univ y)⟩)
      simpa using hlt
    have hBltn : B.card < n := by
      have h1 : B.card = (Finset.univ \ A).card + 1 := Finset.card_insert_of_notMem (by simp [hx])
      have h2 : (Finset.univ \ A).card = n - A.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
      omega
    refine M.no_cut_vertex A B x hcov hinter hAltn hBltn ?_
    intro e
    by_cases he : e = e₀
    · subst he; right; intro z hz
      rw [hxy, Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩)
    · have hncut : e ∉ M.G.cutEdges A := by rw [he₀, Finset.mem_singleton]; exact he
      induction hg : M.G.ends e using Sym2.ind with
      | _ a b =>
        by_cases ha : a ∈ A
        · have hb : b ∈ A := by
            by_contra hb; exact hncut ((M.G.mem_cutEdges A e).mpr ⟨a, b, hg, ha, hb⟩)
          left; intro z hz; rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl; exact ha; exact hb
        · have hb : b ∉ A := fun hb => hncut ((M.G.mem_cutEdges A e).mpr ⟨b, a, hg.trans Sym2.eq_swap, hb, ha⟩)
          right; intro z hz; rw [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by assumption⟩)

/-- **Kostochka (1996), Lemma 8:** No cut `[V₁, V₁ᶜ]` of a minimal counterexample with
`|V₁| ≥ 2` and `|V₁ᶜ| ≥ 2` contains exactly `3` edges. -/
private lemma MinCounterexample.no_three_cut {n m : ℕ} (M : MinCounterexample n m)
    (V₁ : Finset (Fin n)) (hV1 : 2 ≤ V₁.card) (hV2 : 2 ≤ (Finset.univ \ V₁).card)
    (hcut3 : (M.G.cutEdges V₁).card = 3) : False := by
  let V₂ := Finset.univ \ V₁
  have hV2' : 2 ≤ V₂.card := hV2
  have hV12_sum : V₁.card + V₂.card = n := by
    have h : V₂.card = (Finset.univ : Finset (Fin n)).card - V₁.card :=
      Finset.card_sdiff_of_subset (Finset.subset_univ V₁)
    have hle : V₁.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ V₁)
    simp only [Finset.card_univ, Fintype.card_fin] at h hle; omega
  have hV1_lt : V₁.card < n := by omega
  have hV2_lt : V₂.card < n := by omega
  -- Enumerate the 3 cut edges as `e₀, e₁, e₂` with endpoints `xᵢ ∈ V₁, yᵢ ∉ V₁`
  obtain ⟨e₀, he₀, e₁, he₁, e₂, he₂, h01, h02, h12, hcut_eq⟩ :
      ∃ e₀ ∈ M.G.cutEdges V₁, ∃ e₁ ∈ M.G.cutEdges V₁, ∃ e₂ ∈ M.G.cutEdges V₁,
        e₀ ≠ e₁ ∧ e₀ ≠ e₂ ∧ e₁ ≠ e₂ ∧ M.G.cutEdges V₁ = {e₀, e₁, e₂} := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (M.G.cutEdges V₁).card)
    have h2 : ((M.G.cutEdges V₁).erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, hcut3]
    obtain ⟨b, hb'⟩ := Finset.card_pos.mp (by omega : 0 < ((M.G.cutEdges V₁).erase a).card)
    have hb : b ∈ M.G.cutEdges V₁ := Finset.mem_of_mem_erase hb'
    have hba : b ≠ a := (Finset.mem_erase.mp hb').1
    have h1 : (((M.G.cutEdges V₁).erase a).erase b).card = 1 := by rw [Finset.card_erase_of_mem hb', h2]
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp h1
    have hc'' : c ∈ ((M.G.cutEdges V₁).erase a).erase b := by rw [hc_eq]; simp
    have hcb : c ≠ b := (Finset.mem_erase.mp hc'').1
    have hc' : c ∈ (M.G.cutEdges V₁).erase a := Finset.mem_of_mem_erase hc''
    have hca : c ≠ a := (Finset.mem_erase.mp hc').1
    have hc : c ∈ M.G.cutEdges V₁ := Finset.mem_of_mem_erase hc'
    refine ⟨a, ha, b, hb, c, hc, hba.symm, hca.symm, hcb.symm, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      by_cases hxa : x = a; simp [hxa]
      by_cases hxb : x = b; simp [hxb]
      have hx1 : x ∈ ((M.G.cutEdges V₁).erase a).erase b :=
        Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
      rw [hc_eq, Finset.mem_singleton] at hx1; simp [hx1]
    · rw [Finset.card_insert_of_notMem (by simp [hba.symm, hca.symm]), Finset.card_pair hcb.symm, hcut3]
  -- Extract ordered endpoints `xᵢ ∈ V₁, yᵢ ∉ V₁` for each cut edge
  have get_xy : ∀ e ∈ M.G.cutEdges V₁, ∃ x y, M.G.ends e = s(x, y) ∧ x ∈ V₁ ∧ y ∉ V₁ :=
    fun e he => (M.G.mem_cutEdges V₁ e).mp he
  obtain ⟨xa, ya, hea, hxa, hya⟩ := get_xy e₀ he₀
  obtain ⟨xb, yb, heb, hxb, hyb⟩ := get_xy e₁ he₁
  obtain ⟨xc, yc, hec, hxc, hyc⟩ := get_xy e₂ he₂
  -- By Lemma 6, not all `x` coincide and not all `y` coincide!
  have hnot_all_x : ¬ (xa = xb ∧ xa = xc) := by
    rintro ⟨h1, h2⟩
    let B := insert xa V₂
    have hcov : V₁ ∪ B = Finset.univ := by
      ext u; simp only [B, V₂, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
      by_cases hu : u ∈ V₁; exact Or.inl hu; exact Or.inr (Or.inr hu)
    have hinter : V₁ ∩ B = {xa} := by
      ext u; simp only [B, V₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hu1, rfl | hu2⟩; rfl; exact absurd hu1 hu2
      · rintro rfl; exact ⟨hxa, Or.inl rfl⟩
    have hBlt : B.card < n := by
      have h1' : B.card = V₂.card + 1 := Finset.card_insert_of_notMem (by simp [V₂, hxa])
      omega
    refine M.no_cut_vertex V₁ B xa hcov hinter hV1_lt hBlt ?_
    intro e
    by_cases hce : e ∈ M.G.cutEdges V₁
    · right; rw [hcut_eq] at hce; simp only [Finset.mem_insert, Finset.mem_singleton] at hce
      intro z hz
      rcases hce with rfl | rfl | rfl
      · rw [hea, Sym2.mem_iff] at hz; rcases hz with rfl | rfl
        exact Finset.mem_insert_self _ _; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hya⟩)
      · rw [heb, ← h1, Sym2.mem_iff] at hz; rcases hz with rfl | rfl
        exact Finset.mem_insert_self _ _; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyb⟩)
      · rw [hec, ← h2, Sym2.mem_iff] at hz; rcases hz with rfl | rfl
        exact Finset.mem_insert_self _ _; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyc⟩)
    · induction hg : M.G.ends e using Sym2.ind with
      | _ u v =>
        by_cases hu : u ∈ V₁
        · have hv : v ∈ V₁ := by by_contra hv; exact hce ((M.G.mem_cutEdges V₁ e).mpr ⟨u, v, hg, hu, hv⟩)
          left; intro z hz; rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl; exact hu; exact hv
        · have hv : v ∉ V₁ := fun hv => hce ((M.G.mem_cutEdges V₁ e).mpr ⟨v, u, hg.trans Sym2.eq_swap, hv, hu⟩)
          right; intro z hz; rw [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by assumption⟩)
  have hnot_all_y : ¬ (ya = yb ∧ ya = yc) := by
    rintro ⟨h1, h2⟩
    let A := insert ya V₁
    have hcov : A ∪ V₂ = Finset.univ := by
      ext u; simp only [A, V₂, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
      by_cases hu : u ∈ V₁; exact Or.inl (Or.inr hu); exact Or.inr hu
    have hinter : A ∩ V₂ = {ya} := by
      ext u; simp only [A, V₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hu1, hu2⟩; rfl; exact absurd hu1 hu2
      · rintro rfl; exact ⟨Or.inl rfl, hya⟩
    have hAlt : A.card < n := by
      have h1' : A.card = V₁.card + 1 := Finset.card_insert_of_notMem hya
      omega
    refine M.no_cut_vertex A V₂ ya hcov hinter hAlt hV2_lt ?_
    intro e
    by_cases hce : e ∈ M.G.cutEdges V₁
    · left; rw [hcut_eq] at hce; simp only [Finset.mem_insert, Finset.mem_singleton] at hce
      intro z hz
      rcases hce with rfl | rfl | rfl
      · rw [hea, Sym2.mem_iff] at hz; rcases hz with rfl | rfl
        exact Finset.mem_insert_of_mem hxa; exact Finset.mem_insert_self _ _
      · rw [heb, ← h1, Sym2.mem_iff] at hz; rcases hz with rfl | rfl
        exact Finset.mem_insert_of_mem hxb; exact Finset.mem_insert_self _ _
      · rw [hec, ← h2, Sym2.mem_iff] at hz; rcases hz with rfl | rfl
        exact Finset.mem_insert_of_mem hxc; exact Finset.mem_insert_self _ _
    · induction hg : M.G.ends e using Sym2.ind with
      | _ u v =>
        by_cases hu : u ∈ V₁
        · have hv : v ∈ V₁ := by by_contra hv; exact hce ((M.G.mem_cutEdges V₁ e).mpr ⟨u, v, hg, hu, hv⟩)
          left; intro z hz; rw [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_insert_of_mem (by assumption)
        · have hv : v ∉ V₁ := fun hv => hce ((M.G.mem_cutEdges V₁ e).mpr ⟨v, u, hg.trans Sym2.eq_swap, hv, hu⟩)
          right; intro z hz; rw [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by assumption⟩
  -- Permute `{e₀, e₁, e₂}` into `es : Fin 3 → Fin m` with `xs 1 ≠ xs 2` and `ys 1 ≠ ys 2`!
  have hex_ord : ∃ (es : Fin 3 → Fin m) (xs ys : Fin 3 → Fin n),
      Function.Injective es ∧ M.G.cutEdges V₁ = {es 0, es 1, es 2} ∧
      (∀ i, M.G.ends (es i) = s(xs i, ys i)) ∧
      (∀ i, xs i ∈ V₁) ∧ (∀ i, ys i ∉ V₁) ∧ xs 1 ≠ xs 2 ∧ ys 1 ≠ ys 2 := by
    have mk_ord : ∀ {f0 f1 f2 : Fin m} {u0 u1 u2 w0 w1 w2 : Fin n},
        f0 ≠ f1 → f0 ≠ f2 → f1 ≠ f2 → M.G.cutEdges V₁ = {f0, f1, f2} →
        M.G.ends f0 = s(u0, w0) → M.G.ends f1 = s(u1, w1) → M.G.ends f2 = s(u2, w2) →
        u0 ∈ V₁ → u1 ∈ V₁ → u2 ∈ V₁ → w0 ∉ V₁ → w1 ∉ V₁ → w2 ∉ V₁ →
        u1 ≠ u2 → w1 ≠ w2 →
        ∃ (es : Fin 3 → Fin m) (xs ys : Fin 3 → Fin n),
          Function.Injective es ∧ M.G.cutEdges V₁ = {es 0, es 1, es 2} ∧
          (∀ i, M.G.ends (es i) = s(xs i, ys i)) ∧
          (∀ i, xs i ∈ V₁) ∧ (∀ i, ys i ∉ V₁) ∧ xs 1 ≠ xs 2 ∧ ys 1 ≠ ys 2 := by
      intro f0 f1 f2 u0 u1 u2 w0 w1 w2 hf01 hf02 hf12 hc h0 h1 h2 hu0 hu1 hu2 hw0 hw1 hw2 hxu hyw
      refine ⟨![f0, f1, f2], ![u0, u1, u2], ![w0, w1, w2], ?_, hc, ?_, ?_, ?_, hxu, hyw⟩
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
        all_goals first | exact absurd hij hf01 | exact absurd hij hf02 | exact absurd hij hf12 |
          exact absurd hij.symm hf01 | exact absurd hij.symm hf02 | exact absurd hij.symm hf12
      · intro i; fin_cases i <;> assumption
      · intro i; fin_cases i <;> assumption
      · intro i; fin_cases i <;> assumption
    by_cases h12x : xb ≠ xc
    · by_cases h12y : yb ≠ yc
      · exact mk_ord h01 h02 h12 hcut_eq hea heb hec hxa hxb hxc hya hyb hyc h12x h12y
      · push Not at h12y
        have hya_ne : ya ≠ yb := fun h => hnot_all_y ⟨h, h.trans h12y⟩
        by_cases hxa_b : xa ≠ xb
        · exact mk_ord h02.symm h12.symm h01 (by rw [hcut_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl) <;> simp)
            hec hea heb hxc hxa hxb hyc hya hyb hxa_b hya_ne
        · push Not at hxa_b
          have hxa_c : xa ≠ xc := hxa_b ▸ h12x
          exact mk_ord h01.symm h12 h02 (by rw [hcut_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl) <;> simp)
            heb hea hec hxb hxa hxc hyb hya hyc hxa_c (h12y ▸ hya_ne)
    · push Not at h12x
      have hxa_ne : xa ≠ xb := fun h => hnot_all_x ⟨h, h.trans h12x⟩
      by_cases hya_b : ya ≠ yb
      · exact mk_ord h02.symm h12.symm h01 (by rw [hcut_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl) <;> simp)
          hec hea heb hxc hxa hxb hyc hya hyb hxa_ne hya_b
      · push Not at hya_b
        have hya_c : ya ≠ yc := fun h => hnot_all_y ⟨hya_b, h⟩
        exact mk_ord h01.symm h12 h02 (by rw [hcut_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl) <;> simp)
          heb hea hec hxb hxa hxc hyb hya hyc (h12x ▸ hxa_ne) hya_c
  obtain ⟨es, xs, ys, hes_inj, hcut_es, hends_es, hxs, hys, hxs12, hys12⟩ := hex_ord
  -- Form `G₁ := G(V₁) + edge(xs 1, xs 2)` and `G₂ := G(V₂) + edge(ys 1, ys 2)`!
  let G₁ : Multigraph V₁ (Option (M.G.inducedEdges V₁)) :=
    { ends := fun
      | some e => (M.G.induce V₁).ends e
      | none => s(⟨xs 1, hxs 1⟩, ⟨xs 2, hxs 2⟩) }
  let G₂ : Multigraph V₂ (Option (M.G.inducedEdges V₂)) :=
    { ends := fun
      | some e => (M.G.induce V₂).ends e
      | none => s(⟨ys 1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hys 1⟩⟩,
                  ⟨ys 2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hys 2⟩⟩) }
  have hG1_loop : G₁.IsLoopless := by
    rintro (_ | e)
    · simp [G₁, hxs12]
    · exact M.G.induce_isLoopless M.hloop V₁ e
  have hG2_loop : G₂.IsLoopless := by
    rintro (_ | e)
    · simp [G₂, hys12]
    · exact M.G.induce_isLoopless M.hloop V₂ e
  -- Helper: `deg_{G[S]}(u) + #{cut edges at u} = deg_G(u) ≤ 5`
  have hdeg_split : ∀ (S : Finset (Fin n)) (u : Fin n) (hu : u ∈ S),
      (M.G.induce S).degree ⟨u, hu⟩ + ((M.G.cutEdges S).filter fun e => u ∈ M.G.ends e).card = M.G.degree u := by
    intro S u hu
    have hdisj : Disjoint ((M.G.inducedEdges S).filter fun e => u ∈ M.G.ends e)
        ((M.G.cutEdges S).filter fun e => u ∈ M.G.ends e) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      obtain ⟨a, b, hab, _, hb⟩ := (M.G.mem_cutEdges S e).mp (Finset.mem_filter.mp h2).1
      exact hb ((M.G.mem_inducedEdges_iff S e).mp (Finset.mem_filter.mp h1).1 b (hab ▸ Sym2.mem_mk_right _ _))
    have hunion : ((M.G.inducedEdges S).filter fun e => u ∈ M.G.ends e) ∪
        ((M.G.cutEdges S).filter fun e => u ∈ M.G.ends e) = Finset.univ.filter fun e : Fin m => u ∈ M.G.ends e := by
      ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro hue
        have hz := M.G.ends_eq_otherEnd hue
        let z := M.G.otherEnd e u hue
        by_cases hzS : z ∈ S
        · left; refine ⟨(M.G.mem_inducedEdges_iff S e).mpr fun x hx => ?_, hue⟩
          rw [hz, Sym2.mem_iff] at hx; rcases hx with rfl | rfl; exact hu; exact hzS
        · right; exact ⟨(M.G.mem_cutEdges S e).mpr ⟨u, z, hz, hu, hzS⟩, hue⟩
    have hcard_ind : (M.G.induce S).degree ⟨u, hu⟩ = ((M.G.inducedEdges S).filter fun e => u ∈ M.G.ends e).card := by
      rw [(M.G.induce S).degree_eq_card_filter]
      refine Finset.card_bij (fun e _ => e.1)
        (fun e he => Finset.mem_filter.mpr ⟨e.2, by
          rw [← M.G.induce_ends_map S e, Sym2.mem_map]; exact ⟨⟨u, hu⟩, (Finset.mem_filter.mp he).2, rfl⟩⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hm := (Finset.mem_filter.mp he).2
          rw [← M.G.induce_ends_map S ⟨e, (Finset.mem_filter.mp he).1⟩, Sym2.mem_map] at hm
          rcases hm with ⟨z, hz, hzu⟩; exact (Subtype.ext hzu : z = ⟨_, _⟩) ▸ hz⟩, rfl⟩)
    rw [hcard_ind, ← Finset.card_union_of_disjoint hdisj, hunion, M.G.degree_eq_card_filter]
  have hcut_compl : M.G.cutEdges V₂ = M.G.cutEdges V₁ := by
    ext e; simp only [M.G.mem_cutEdges, V₂, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩; exact ⟨b, a, hab.trans Sym2.eq_swap, Classical.not_not.mp hb, ha⟩
    · rintro ⟨a, b, hab, ha, hb⟩; exact ⟨b, a, hab.trans Sym2.eq_swap, hb, fun h => h ha⟩
  have hG1_deg : G₁.MaxDegreeLE 5 := by
    intro u
    rw [G₁.degree_eq_card_filter]
    have hsub : (Finset.univ.filter fun e : Option (M.G.inducedEdges V₁) => u ∈ G₁.ends e) ⊆
        ((Finset.univ.filter fun e : M.G.inducedEdges V₁ => u ∈ (M.G.induce V₁).ends e).image some) ∪
        (if u.1 = xs 1 ∨ u.1 = xs 2 then {none} else ∅) := by
      rintro (_ | e) he
      · have hu := (Finset.mem_filter.mp he).2
        simp only [G₁, Sym2.mem_iff, Subtype.ext_iff] at hu
        exact Finset.mem_union_right _ (by simp [hu])
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, rfl⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_image_of_injective _ (Option.some_injective _), ← (M.G.induce V₁).degree_eq_card_filter] at hle
    have hsp := hdeg_split V₁ u.1 u.2
    rw [Subtype.eta] at hsp
    have h5 := M.hdeg u.1
    by_cases hu : u.1 = xs 1 ∨ u.1 = xs 2
    · simp only [hu, ↓reduceIte, Finset.card_singleton] at hle
      have hpos : 1 ≤ ((M.G.cutEdges V₁).filter fun e => u.1 ∈ M.G.ends e).card := by
        rcases hu with h1 | h2
        · exact Finset.card_pos.mpr ⟨es 1, Finset.mem_filter.mpr ⟨by rw [hcut_es]; simp, h1 ▸ hends_es 1 ▸ Sym2.mem_mk_left _ _⟩⟩
        · exact Finset.card_pos.mpr ⟨es 2, Finset.mem_filter.mpr ⟨by rw [hcut_es]; simp, h2 ▸ hends_es 2 ▸ Sym2.mem_mk_left _ _⟩⟩
      omega
    · simp only [hu, ↓reduceIte, Finset.card_empty, add_zero] at hle; omega
  have hG2_deg : G₂.MaxDegreeLE 5 := by
    intro u
    rw [G₂.degree_eq_card_filter]
    have hsub : (Finset.univ.filter fun e : Option (M.G.inducedEdges V₂) => u ∈ G₂.ends e) ⊆
        ((Finset.univ.filter fun e : M.G.inducedEdges V₂ => u ∈ (M.G.induce V₂).ends e).image some) ∪
        (if u.1 = ys 1 ∨ u.1 = ys 2 then {none} else ∅) := by
      rintro (_ | e) he
      · have hu := (Finset.mem_filter.mp he).2
        simp only [G₂, Sym2.mem_iff, Subtype.ext_iff] at hu
        exact Finset.mem_union_right _ (by simp [hu])
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, rfl⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_image_of_injective _ (Option.some_injective _), ← (M.G.induce V₂).degree_eq_card_filter] at hle
    have hsp := hdeg_split V₂ u.1 u.2
    rw [Subtype.eta] at hsp
    have h5 := M.hdeg u.1
    by_cases hu : u.1 = ys 1 ∨ u.1 = ys 2
    · simp only [hu, ↓reduceIte, Finset.card_singleton] at hle
      have hpos : 1 ≤ ((M.G.cutEdges V₂).filter fun e => u.1 ∈ M.G.ends e).card := by
        rw [hcut_compl]
        rcases hu with h1 | h2
        · exact Finset.card_pos.mpr ⟨es 1, Finset.mem_filter.mpr ⟨by rw [hcut_es]; simp, h1 ▸ hends_es 1 ▸ Sym2.mem_mk_right _ _⟩⟩
        · exact Finset.card_pos.mpr ⟨es 2, Finset.mem_filter.mpr ⟨by rw [hcut_es]; simp, h2 ▸ hends_es 2 ▸ Sym2.mem_mk_right _ _⟩⟩
      omega
    · simp only [hu, ↓reduceIte, Finset.card_empty, add_zero] at hle; omega
  -- By minimality of `n`, `G₁` and `G₂` are 7-total-colorable!
  obtain ⟨fv1, fe1, h1_1, h1_2, h1_3⟩ := M.hminV G₁ hG1_loop hG1_deg (by simp [hV1_lt])
  obtain ⟨fv2, fe2, h2_1, h2_2, h2_3⟩ := M.hminV G₂ hG2_loop hG2_deg (by simp [hV2_lt])
  -- Define free color sets `O₁(u)` on `V₁` and `O₂(v)` on `V₂`!
  let O1 (u : V₁) : Finset (Fin 7) := Finset.univ.filter fun c =>
    c ≠ fv1 u ∧ ∀ e : M.G.inducedEdges V₁, u ∈ (M.G.induce V₁).ends e → fe1 (some e) ≠ c
  let O2 (v : V₂) : Finset (Fin 7) := Finset.univ.filter fun c =>
    c ≠ fv2 v ∧ ∀ e : M.G.inducedEdges V₂, v ∈ (M.G.induce V₂).ends e → fe2 (some e) ≠ c
  have hO1_card : ∀ u : V₁, 1 + ((M.G.cutEdges V₁).filter fun e => u.1 ∈ M.G.ends e).card ≤ (O1 u).card := by
    intro u
    let used : Finset (Fin 7) := insert (fv1 u)
      ((Finset.univ.filter fun e : M.G.inducedEdges V₁ => u ∈ (M.G.induce V₁).ends e).image fun e => fe1 (some e))
    have hcomp : O1 u = Finset.univ \ used := by
      ext c; simp only [O1, used, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
    have hucard : used.card ≤ 1 + (M.G.induce V₁).degree u := by
      have h1 := Finset.card_insert_le (fv1 u)
        ((Finset.univ.filter fun e : M.G.inducedEdges V₁ => u ∈ (M.G.induce V₁).ends e).image fun e => fe1 (some e))
      have h2 : ((Finset.univ.filter fun e : M.G.inducedEdges V₁ => u ∈ (M.G.induce V₁).ends e).image fun e => fe1 (some e)).card ≤
          (M.G.induce V₁).degree u := by rw [(M.G.induce V₁).degree_eq_card_filter]; exact Finset.card_image_le
      dsimp only [used]; omega
    have hsp := hdeg_split V₁ u.1 u.2; rw [Subtype.eta] at hsp; have h5 := M.hdeg u.1
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ, Fintype.card_fin]
    omega
  have hO2_card : ∀ v : V₂, 1 + ((M.G.cutEdges V₁).filter fun e => v.1 ∈ M.G.ends e).card ≤ (O2 v).card := by
    intro v
    let used : Finset (Fin 7) := insert (fv2 v)
      ((Finset.univ.filter fun e : M.G.inducedEdges V₂ => v ∈ (M.G.induce V₂).ends e).image fun e => fe2 (some e))
    have hcomp : O2 v = Finset.univ \ used := by
      ext c; simp only [O2, used, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
    have hucard : used.card ≤ 1 + (M.G.induce V₂).degree v := by
      have h1 := Finset.card_insert_le (fv2 v)
        ((Finset.univ.filter fun e : M.G.inducedEdges V₂ => v ∈ (M.G.induce V₂).ends e).image fun e => fe2 (some e))
      have h2 : ((Finset.univ.filter fun e : M.G.inducedEdges V₂ => v ∈ (M.G.induce V₂).ends e).image fun e => fe2 (some e)).card ≤
          (M.G.induce V₂).degree v := by rw [(M.G.induce V₂).degree_eq_card_filter]; exact Finset.card_image_le
      dsimp only [used]; omega
    have hsp := hdeg_split V₂ v.1 v.2; rw [Subtype.eta, hcut_compl] at hsp; have h5 := M.hdeg v.1
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ, Fintype.card_fin]
    omega
  -- Instantiate `lemma8_comb`!
  let xsub : Fin 3 → V₁ := fun i => ⟨xs i, hxs i⟩
  let ysub : Fin 3 → V₂ := fun i => ⟨ys i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hys i⟩⟩
  have hα₁ : fe1 none ∈ O1 (xsub 1) ∧ fe1 none ∈ O1 (xsub 2) := by
    constructor <;> refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · exact (h1_3 (xsub 1) none (Sym2.mem_mk_left _ _)).symm
    · intro e he; exact h1_2 (some e) none (Option.some_ne_none e) ⟨xsub 1, he, Sym2.mem_mk_left _ _⟩
    · exact (h1_3 (xsub 2) none (Sym2.mem_mk_right _ _)).symm
    · intro e he; exact h1_2 (some e) none (Option.some_ne_none e) ⟨xsub 2, he, Sym2.mem_mk_right _ _⟩
  have hβ₁ : fe2 none ∈ O2 (ysub 1) ∧ fe2 none ∈ O2 (ysub 2) := by
    constructor <;> refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · exact (h2_3 (ysub 1) none (Sym2.mem_mk_left _ _)).symm
    · intro e he; exact h2_2 (some e) none (Option.some_ne_none e) ⟨ysub 1, he, Sym2.mem_mk_left _ _⟩
    · exact (h2_3 (ysub 2) none (Sym2.mem_mk_right _ _)).symm
    · intro e he; exact h2_2 (some e) none (Option.some_ne_none e) ⟨ysub 2, he, Sym2.mem_mk_right _ _⟩
  have hOx_ge2 : ∀ i : Fin 3, 2 ≤ (O1 (xsub i)).card := fun i => by
    have h1 := hO1_card (xsub i)
    have hpos : 1 ≤ ((M.G.cutEdges V₁).filter fun e => xs i ∈ M.G.ends e).card :=
      Finset.card_pos.mpr ⟨es i, Finset.mem_filter.mpr ⟨by rw [hcut_es]; fin_cases i <;> simp, hends_es i ▸ Sym2.mem_mk_left _ _⟩⟩
    change 1 + ((M.G.cutEdges V₁).filter fun e => xs i ∈ M.G.ends e).card ≤ (O1 (xsub i)).card at h1
    omega
  have hOy_ge2 : ∀ i : Fin 3, 2 ≤ (O2 (ysub i)).card := fun i => by
    have h1 := hO2_card (ysub i)
    have hpos : 1 ≤ ((M.G.cutEdges V₁).filter fun e => ys i ∈ M.G.ends e).card :=
      Finset.card_pos.mpr ⟨es i, Finset.mem_filter.mpr ⟨by rw [hcut_es]; fin_cases i <;> simp, hends_es i ▸ Sym2.mem_mk_right _ _⟩⟩
    change 1 + ((M.G.cutEdges V₁).filter fun e => ys i ∈ M.G.ends e).card ≤ (O2 (ysub i)).card at h1
    omega
  have hX_same : ∀ (i : Fin 3), i ≠ 0 → xs 0 = xs i → fv1 (xsub 0) = fv1 (xsub i) ∧ 3 ≤ (O1 (xsub 0)).card := by
    intro i hi hEq
    refine ⟨congrArg fv1 (Subtype.ext hEq), ?_⟩
    have h1 := hO1_card (xsub 0)
    have hsub : ({es 0, es i} : Finset (Fin m)) ⊆ (M.G.cutEdges V₁).filter fun e => xs 0 ∈ M.G.ends e := by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨by rw [hcut_es]; simp, hends_es 0 ▸ Sym2.mem_mk_left _ _⟩
      · exact Finset.mem_filter.mpr ⟨by rw [hcut_es]; fin_cases i <;> simp, hEq ▸ hends_es i ▸ Sym2.mem_mk_left _ _⟩
    have h2 : 2 ≤ ((M.G.cutEdges V₁).filter fun e => xs 0 ∈ M.G.ends e).card := by
      have := Finset.card_le_card hsub; rw [Finset.card_pair (fun h => hi (hes_inj h).symm)] at this; exact this
    change 1 + ((M.G.cutEdges V₁).filter fun e => xs 0 ∈ M.G.ends e).card ≤ (O1 (xsub 0)).card at h1
    omega
  have hY_same : ∀ (i : Fin 3), i ≠ 0 → ys 0 = ys i → fv2 (ysub 0) = fv2 (ysub i) ∧ 3 ≤ (O2 (ysub 0)).card := by
    intro i hi hEq
    refine ⟨congrArg fv2 (Subtype.ext hEq), ?_⟩
    have h1 := hO2_card (ysub 0)
    have hsub : ({es 0, es i} : Finset (Fin m)) ⊆ (M.G.cutEdges V₁).filter fun e => ys 0 ∈ M.G.ends e := by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨by rw [hcut_es]; simp, hends_es 0 ▸ Sym2.mem_mk_right _ _⟩
      · exact Finset.mem_filter.mpr ⟨by rw [hcut_es]; fin_cases i <;> simp, hEq ▸ hends_es i ▸ Sym2.mem_mk_right _ _⟩
    have h2 : 2 ≤ ((M.G.cutEdges V₁).filter fun e => ys 0 ∈ M.G.ends e).card := by
      have := Finset.card_le_card hsub; rw [Finset.card_pair (fun h => hi (hes_inj h).symm)] at this; exact this
    change 1 + ((M.G.cutEdges V₁).filter fun e => ys 0 ∈ M.G.ends e).card ≤ (O2 (ysub 0)).card at h1
    omega
  obtain ⟨σ, c, hc_mem, hX12, hX13, hY12, hY13, h12_cond⟩ := lemma8_comb
    (fx := fun i => fv1 (xsub i)) (fy := fun i => fv2 (ysub i))
    (Ox := fun i => O1 (xsub i)) (Oy := fun i => O2 (ysub i))
    (α₁ := fe1 none) (β₁ := fe2 none)
    (sameX12 := xs 0 = xs 1) (sameX13 := xs 0 = xs 2)
    (sameY12 := ys 0 = ys 1) (sameY13 := ys 0 = ys 2)
    (fun i h => (Finset.mem_filter.mp h).2.1 rfl)
    (fun i h => (Finset.mem_filter.mp h).2.1 rfl)
    (h1_1 none (xsub 1) (xsub 2) rfl) (h2_1 none (ysub 1) (ysub 2) rfl)
    hα₁ hβ₁ hOx_ge2 hOy_ge2
    (hX_same 1 (by decide)) (hX_same 2 (by decide))
    (hY_same 1 (by decide)) (hY_same 2 (by decide))
  -- Assemble the combined 7-coloring `(fv, fe)` on `M.G` and invoke Lemma 7!
  have he_part : ∀ e : Fin m, e ∈ M.G.inducedEdges V₁ ∨ e ∈ M.G.inducedEdges V₂ ∨ e ∈ M.G.cutEdges V₁ := by
    intro e; induction hg : M.G.ends e using Sym2.ind with
    | _ u v =>
      by_cases hu : u ∈ V₁ <;> by_cases hv : v ∈ V₁
      · left; exact (M.G.mem_inducedEdges_iff V₁ e).mpr fun z hz => by rw [hg, Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
      · right; right; exact (M.G.mem_cutEdges V₁ e).mpr ⟨u, v, hg, hu, hv⟩
      · right; right; exact (M.G.mem_cutEdges V₁ e).mpr ⟨v, u, hg.trans Sym2.eq_swap, hv, hu⟩
      · right; left; exact (M.G.mem_inducedEdges_iff V₂ e).mpr fun z hz => by
          rw [hg, Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by assumption⟩
  let fv : Fin n → Fin 7 := fun u =>
    if hu : u ∈ V₁ then fv1 ⟨u, hu⟩ else σ (fv2 ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩⟩)
  let fe : Fin m → Fin 7 := fun e =>
    if h1 : e ∈ M.G.inducedEdges V₁ then fe1 (some ⟨e, h1⟩)
    else if h2 : e ∈ M.G.inducedEdges V₂ then σ (fe2 (some ⟨e, h2⟩))
    else if e = es 0 then c 0 else if e = es 1 then c 1 else c 2
  have hfe_es : ∀ i : Fin 3, fe (es i) = c i := by
    intro i
    have hcut_i : es i ∈ M.G.cutEdges V₁ := by rw [hcut_es]; fin_cases i <;> simp
    have hn1 : es i ∉ M.G.inducedEdges V₁ := fun h => hys i ((M.G.mem_inducedEdges_iff V₁ _).mp h (ys i) (hends_es i ▸ Sym2.mem_mk_right _ _))
    have hn2 : es i ∉ M.G.inducedEdges V₂ := fun h => (Finset.mem_sdiff.mp ((M.G.mem_inducedEdges_iff V₂ _).mp h (xs i) (hends_es i ▸ Sym2.mem_mk_left _ _))).2 (hxs i)
    simp only [fe, hn1, hn2, ↓reduceDIte]
    fin_cases i
    · simp
    · simp [show es 1 ≠ es 0 from fun h => by have := hes_inj h; omega]
    · simp [show es 2 ≠ es 0 from fun h => by have := hes_inj h; omega,
            show es 2 ≠ es 1 from fun h => by have := hes_inj h; omega]
  have hcut_idx : ∀ e ∈ M.G.cutEdges V₁, ∃ i : Fin 3, e = es i := fun e he => by
    rw [hcut_es] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
  refine M.hnot (lemma7_three_edge_cut M.G M.hloop V₁ es xs ys hcut_es hends_es hxs hys fv fe ?_ ?_ ?_ ?_)
  · -- Non-cut edges have distinct vertex colors
    intro e hnc u v he
    rcases he_part e with h1 | h2 | h3
    · have hu := (M.G.mem_inducedEdges_iff V₁ e).mp h1 u (he ▸ Sym2.mem_mk_left _ _)
      have hv := (M.G.mem_inducedEdges_iff V₁ e).mp h1 v (he ▸ Sym2.mem_mk_right _ _)
      simp only [fv, hu, hv, ↓reduceDIte]
      exact h1_1 (some ⟨e, h1⟩) ⟨u, hu⟩ ⟨v, hv⟩ (by
        apply Sym2.map.injective Subtype.val_injective; rw [M.G.induce_ends_map V₁ ⟨e, h1⟩, Sym2.map_mk]; exact he)
    · have hu := (M.G.mem_inducedEdges_iff V₂ e).mp h2 u (he ▸ Sym2.mem_mk_left _ _)
      have hv := (M.G.mem_inducedEdges_iff V₂ e).mp h2 v (he ▸ Sym2.mem_mk_right _ _)
      have hu1 : u ∉ V₁ := (Finset.mem_sdiff.mp hu).2
      have hv1 : v ∉ V₁ := (Finset.mem_sdiff.mp hv).2
      simp only [fv, hu1, hv1, ↓reduceDIte]
      exact fun h => h2_1 (some ⟨e, h2⟩) ⟨u, hu⟩ ⟨v, hv⟩ (by
        apply Sym2.map.injective Subtype.val_injective; rw [M.G.induce_ends_map V₂ ⟨e, h2⟩, Sym2.map_mk]; exact he) (σ.injective h)
    · exact absurd h3 hnc
  · -- Distinct incident edges have distinct colors
    intro f₁ f₂ hne ⟨u, hu1, hu2⟩
    have haux_V1_cut : ∀ (f : Fin m) (hf : f ∈ M.G.inducedEdges V₁) (i : Fin 3),
        u ∈ M.G.ends f → u ∈ M.G.ends (es i) → fe f ≠ fe (es i) := by
      intro f hf i huf hui
      have hu1' : u ∈ V₁ := (M.G.mem_inducedEdges_iff V₁ f).mp hf u huf
      rw [hends_es i, Sym2.mem_iff] at hui
      have hux : u = xs i := by rcases hui with rfl | rfl; rfl; exact absurd hu1' (hys i)
      subst hux
      rw [hfe_es i]; simp only [fe, hf, ↓reduceDIte]
      have hmem1 : xsub i ∈ (M.G.induce V₁).ends ⟨f, hf⟩ := by
        rw [← M.G.induce_ends_map V₁ ⟨f, hf⟩, Sym2.mem_map] at huf
        rcases huf with ⟨z, hz, hzu⟩; exact (Subtype.ext hzu : z = xsub i) ▸ hz
      exact (Finset.mem_filter.mp (hc_mem i).1).2.2 ⟨f, hf⟩ hmem1
    have haux_V2_cut : ∀ (f : Fin m) (hf : f ∈ M.G.inducedEdges V₂) (i : Fin 3),
        u ∈ M.G.ends f → u ∈ M.G.ends (es i) → fe f ≠ fe (es i) := by
      intro f hf i huf hui
      have hu2' : u ∈ V₂ := (M.G.mem_inducedEdges_iff V₂ f).mp hf u huf
      have hu1' : u ∉ V₁ := (Finset.mem_sdiff.mp hu2').2
      rw [hends_es i, Sym2.mem_iff] at hui
      have huy : u = ys i := by rcases hui with rfl | rfl; exact absurd (hxs i) hu1'; rfl
      subst huy
      have hn1 : f ∉ M.G.inducedEdges V₁ := fun h => hu1' ((M.G.mem_inducedEdges_iff V₁ f).mp h _ huf)
      rw [hfe_es i]; simp only [fe, hn1, hf, ↓reduceDIte]
      have hmem2 : ysub i ∈ (M.G.induce V₂).ends ⟨f, hf⟩ := by
        rw [← M.G.induce_ends_map V₂ ⟨f, hf⟩, Sym2.mem_map] at huf
        rcases huf with ⟨z, hz, hzu⟩; exact (Subtype.ext hzu : z = ysub i) ▸ hz
      have hne_inv := (Finset.mem_filter.mp (hc_mem i).2).2.2 ⟨f, hf⟩ hmem2
      exact fun h => hne_inv (by rw [← h, perm_inv_apply_self])
    rcases he_part f₁ with h1 | h1 | h1 <;> rcases he_part f₂ with h2 | h2 | h2
    · simp only [fe, h1, h2, ↓reduceDIte]
      have huV : u ∈ V₁ := (M.G.mem_inducedEdges_iff V₁ f₁).mp h1 u hu1
      have h1' : ⟨u, huV⟩ ∈ (M.G.induce V₁).ends ⟨f₁, h1⟩ := by
        rw [← M.G.induce_ends_map V₁ ⟨f₁, h1⟩, Sym2.mem_map] at hu1; rcases hu1 with ⟨z, hz, hzu⟩; exact (Subtype.ext hzu : z = ⟨_, _⟩) ▸ hz
      have h2' : ⟨u, huV⟩ ∈ (M.G.induce V₁).ends ⟨f₂, h2⟩ := by
        rw [← M.G.induce_ends_map V₁ ⟨f₂, h2⟩, Sym2.mem_map] at hu2; rcases hu2 with ⟨z, hz, hzu⟩; exact (Subtype.ext hzu : z = ⟨_, _⟩) ▸ hz
      exact h1_2 (some ⟨f₁, h1⟩) (some ⟨f₂, h2⟩) (fun h => hne (congrArg Subtype.val (Option.some.inj h))) ⟨⟨u, huV⟩, h1', h2'⟩
    · exfalso; exact (Finset.mem_sdiff.mp ((M.G.mem_inducedEdges_iff V₂ f₂).mp h2 u hu2)).2 ((M.G.mem_inducedEdges_iff V₁ f₁).mp h1 u hu1)
    · obtain ⟨i, rfl⟩ := hcut_idx f₂ h2; exact haux_V1_cut f₁ h1 i hu1 hu2
    · exfalso; exact (Finset.mem_sdiff.mp ((M.G.mem_inducedEdges_iff V₂ f₁).mp h1 u hu1)).2 ((M.G.mem_inducedEdges_iff V₁ f₂).mp h2 u hu2)
    · have huV : u ∈ V₂ := (M.G.mem_inducedEdges_iff V₂ f₁).mp h1 u hu1
      have hn1 : f₁ ∉ M.G.inducedEdges V₁ := fun h => (Finset.mem_sdiff.mp huV).2 ((M.G.mem_inducedEdges_iff V₁ f₁).mp h u hu1)
      have hn2 : f₂ ∉ M.G.inducedEdges V₁ := fun h => (Finset.mem_sdiff.mp huV).2 ((M.G.mem_inducedEdges_iff V₁ f₂).mp h u hu2)
      simp only [fe, hn1, hn2, h1, h2, ↓reduceDIte]
      have h1' : ⟨u, huV⟩ ∈ (M.G.induce V₂).ends ⟨f₁, h1⟩ := by
        rw [← M.G.induce_ends_map V₂ ⟨f₁, h1⟩, Sym2.mem_map] at hu1; rcases hu1 with ⟨z, hz, hzu⟩; exact (Subtype.ext hzu : z = ⟨_, _⟩) ▸ hz
      have h2' : ⟨u, huV⟩ ∈ (M.G.induce V₂).ends ⟨f₂, h2⟩ := by
        rw [← M.G.induce_ends_map V₂ ⟨f₂, h2⟩, Sym2.mem_map] at hu2; rcases hu2 with ⟨z, hz, hzu⟩; exact (Subtype.ext hzu : z = ⟨_, _⟩) ▸ hz
      exact fun h => h2_2 (some ⟨f₁, h1⟩) (some ⟨f₂, h2⟩) (fun heq => hne (congrArg Subtype.val (Option.some.inj heq))) ⟨⟨u, huV⟩, h1', h2'⟩ (σ.injective h)
    · obtain ⟨i, rfl⟩ := hcut_idx f₂ h2; exact haux_V2_cut f₁ h1 i hu1 hu2
    · obtain ⟨i, rfl⟩ := hcut_idx f₁ h1; exact (haux_V1_cut f₂ h2 i hu2 hu1).symm
    · obtain ⟨i, rfl⟩ := hcut_idx f₁ h1; exact (haux_V2_cut f₂ h2 i hu2 hu1).symm
    · obtain ⟨i, rfl⟩ := hcut_idx f₁ h1; obtain ⟨j, rfl⟩ := hcut_idx f₂ h2
      have hij : i ≠ j := fun h => hne (congrArg es h)
      rw [hfe_es i, hfe_es j]
      rw [hends_es i, Sym2.mem_iff] at hu1; rw [hends_es j, Sym2.mem_iff] at hu2
      have hsame : xs i = xs j ∨ ys i = ys j := by
        rcases hu1 with rfl | rfl <;> rcases hu2 with h | h
        · exact Or.inl h
        · exact absurd (h ▸ hxs i) (hys j)
        · exact absurd (h.symm ▸ hxs j) (hys i)
        · exact Or.inr h
      rcases hsame with hx | hy
      · fin_cases i <;> fin_cases j <;> simp at hij ⊢
        · exact hX12 hx
        · exact hX13 hx
        · exact (hX12 hx.symm).symm
        · exact absurd hx hxs12
        · exact (hX13 hx.symm).symm
        · exact absurd hx.symm hxs12
      · fin_cases i <;> fin_cases j <;> simp at hij ⊢
        · exact hY12 hy
        · exact hY13 hy
        · exact (hY12 hy.symm).symm
        · exact absurd hy hys12
        · exact (hY13 hy.symm).symm
        · exact absurd hy.symm hys12
  · -- Vertex and incident edge have distinct colors
    intro u e hue
    rcases he_part e with h1 | h2 | h3
    · have huV := (M.G.mem_inducedEdges_iff V₁ e).mp h1 u hue
      simp only [fv, fe, huV, h1, ↓reduceDIte]
      have hue' : ⟨u, huV⟩ ∈ (M.G.induce V₁).ends ⟨e, h1⟩ := by
        rw [← M.G.induce_ends_map V₁ ⟨e, h1⟩, Sym2.mem_map] at hue; rcases hue with ⟨z, hz, hzu⟩; exact (Subtype.ext hzu : z = ⟨_, _⟩) ▸ hz
      exact h1_3 ⟨u, huV⟩ (some ⟨e, h1⟩) hue'
    · have huV := (M.G.mem_inducedEdges_iff V₂ e).mp h2 u hue
      have hu1 : u ∉ V₁ := (Finset.mem_sdiff.mp huV).2
      have hn1 : e ∉ M.G.inducedEdges V₁ := fun h => hu1 ((M.G.mem_inducedEdges_iff V₁ e).mp h u hue)
      simp only [fv, fe, hu1, hn1, h2, ↓reduceDIte]
      have hue' : ⟨u, huV⟩ ∈ (M.G.induce V₂).ends ⟨e, h2⟩ := by
        rw [← M.G.induce_ends_map V₂ ⟨e, h2⟩, Sym2.mem_map] at hue; rcases hue with ⟨z, hz, hzu⟩; exact (Subtype.ext hzu : z = ⟨_, _⟩) ▸ hz
      exact fun h => h2_3 ⟨u, huV⟩ (some ⟨e, h2⟩) hue' (σ.injective h)
    · obtain ⟨i, rfl⟩ := hcut_idx e h3
      rw [hends_es i, Sym2.mem_iff] at hue
      rw [hfe_es i]
      rcases hue with rfl | rfl
      · simp only [fv, hxs i, ↓reduceDIte]; exact (Finset.mem_filter.mp (hc_mem i).1).2.1.symm
      · simp only [fv, hys i, ↓reduceDIte]
        have hne_inv := (Finset.mem_filter.mp (hc_mem i).2).2.1
        exact fun h => hne_inv (by rw [← h, perm_inv_apply_self])
  · -- Condition (12) of Lemma 7
    intro j hj k
    simp only [fv, hxs j, hys j, ↓reduceDIte] at hj ⊢
    rw [hfe_es k]
    exact h12_cond j hj k

/-- **Kostochka (1996), Theorem 3:** Every finite loopless multigraph with maximum degree at most
`5` is totally `7`-colorable. -/
theorem kostochka_multigraph_maxDegree_le_five {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : Multigraph V E) (hloop : G.IsLoopless)
    (hdeg : G.MaxDegreeLE 5) : G.TotalColorable 7 := by
  by_contra hnot_G
  -- Existence of a counterexample on `(Fin n, Fin m)`
  have hex_n : ∃ n : ℕ, ∃ (m : ℕ) (H : Multigraph (Fin n) (Fin m)),
      H.IsLoopless ∧ H.MaxDegreeLE 5 ∧ ¬ H.TotalColorable 7 := by
    let eV := Fintype.equivFin V
    let eE := Fintype.equivFin E
    let H : Multigraph (Fin (Fintype.card V)) (Fin (Fintype.card E)) :=
      { ends := fun e => (G.ends (eE.symm e)).map eV }
    have hH_loop : H.IsLoopless := fun e hdiag => by
      induction hg : G.ends (eE.symm e) using Sym2.ind with
      | _ a b =>
        have h1 : eV a = eV b := by simpa [H, hg] using hdiag
        exact hloop.ne_of_ends hg (eV.injective h1)
    have hH_deg : H.MaxDegreeLE 5 := fun v => by
      rw [H.degree_eq_card_filter]
      have hcard : (Finset.univ.filter fun e => v ∈ H.ends e).card = G.degree (eV.symm v) := by
        rw [G.degree_eq_card_filter]
        refine Finset.card_bij (fun e _ => eE.symm e)
          (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hm := (Finset.mem_filter.mp he).2
            simp only [H, Sym2.mem_map] at hm
            rcases hm with ⟨z, hz, hzv⟩
            have : z = eV.symm v := eV.injective (hzv.trans (eV.apply_symm_apply v).symm)
            exact this ▸ hz⟩)
          (fun _ _ _ _ h => eE.symm.injective h)
          (fun e he => ⟨eE e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only [H, Equiv.symm_apply_apply, Sym2.mem_map]
            exact ⟨eV.symm v, (Finset.mem_filter.mp he).2, eV.apply_symm_apply v⟩⟩, eE.symm_apply_apply e⟩)
      rw [hcard]; exact hdeg _
    refine ⟨Fintype.card V, Fintype.card E, H, hH_loop, hH_deg, fun hcol => hnot_G ?_⟩
    exact totalColorable_of_equiv eV eE (fun e => by simp [H]) hcol
  -- Pick minimal `n₀`
  let n₀ := Nat.find hex_n
  have hn₀_spec := Nat.find_spec hex_n
  have hn₀_min : ∀ n' < n₀, ∀ (m' : ℕ) (H : Multigraph (Fin n') (Fin m')),
      H.IsLoopless → H.MaxDegreeLE 5 → H.TotalColorable 7 := by
    intro n' hlt m' H hL hD
    by_contra hn; exact Nat.find_min hex_n hlt ⟨m', H, hL, hD, hn⟩
  -- For any `m` with a counterexample on `Fin n₀`, `m ≤ 5 * n₀`
  have hm_bd : ∀ {m : ℕ} (H : Multigraph (Fin n₀) (Fin m)), H.IsLoopless → H.MaxDegreeLE 5 → m ≤ 5 * n₀ := by
    intro m H hL hD
    have hsum := H.sum_degree hL
    simp only [Fintype.card_fin] at hsum
    have hle : ∑ v : Fin n₀, H.degree v ≤ ∑ _v : Fin n₀, 5 := Finset.sum_le_sum fun v _ => hD v
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  -- Pick maximal `m₀ ≤ 5 * n₀` via `Nat.find` on `5 * n₀ - m`
  have hex_k : ∃ k : ℕ, ∃ (H : Multigraph (Fin n₀) (Fin (5 * n₀ - k))),
      H.IsLoopless ∧ H.MaxDegreeLE 5 ∧ ¬ H.TotalColorable 7 := by
    obtain ⟨m, H, hL, hD, hnot⟩ := hn₀_spec
    have hle := hm_bd H hL hD
    refine ⟨5 * n₀ - m, ?_⟩
    have heq : 5 * n₀ - (5 * n₀ - m) = m := by omega
    rw [heq]; exact ⟨H, hL, hD, hnot⟩
  let k₀ := Nat.find hex_k
  let m₀ := 5 * n₀ - k₀
  obtain ⟨G₀, hL₀, hD₀, hnot₀⟩ := Nat.find_spec hex_k
  have hk₀_le : k₀ ≤ 5 * n₀ := by
    by_contra hgt
    have hm_zero : 5 * n₀ - k₀ = 0 := by omega
    have hcol0 : G₀.TotalColorable 7 := ⟨fun _ => 0, fun _ => 0,
      fun e => absurd e.isLt (by omega), fun e => absurd e.isLt (by omega), fun _ e => absurd e.isLt (by omega)⟩
    exact hnot₀ hcol0
  let M : MinCounterexample n₀ m₀ :=
    { G := G₀, hloop := hL₀, hdeg := hD₀, hnot := hnot₀
      hminV := fun {V' E'} _ _ _ _ H hL hD hcard => by
        let eV := Fintype.equivFin V'
        let eE := Fintype.equivFin E'
        let H' : Multigraph (Fin (Fintype.card V')) (Fin (Fintype.card E')) :=
          { ends := fun e => (H.ends (eE.symm e)).map eV }
        have hL' : H'.IsLoopless := fun e hdiag => by
          induction hg : H.ends (eE.symm e) using Sym2.ind with
          | _ a b => exact hL.ne_of_ends hg (eV.injective (by simpa [H', hg] using hdiag))
        have hD' : H'.MaxDegreeLE 5 := fun v => by
          rw [H'.degree_eq_card_filter]
          have hcardE : (Finset.univ.filter fun e => v ∈ H'.ends e).card = H.degree (eV.symm v) := by
            rw [H.degree_eq_card_filter]
            refine Finset.card_bij (fun e _ => eE.symm e)
              (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hm := (Finset.mem_filter.mp he).2
                simp only [H', Sym2.mem_map] at hm
                rcases hm with ⟨z, hz, hzv⟩
                exact (eV.injective (hzv.trans (eV.apply_symm_apply v).symm)) ▸ hz⟩)
              (fun _ _ _ _ h => eE.symm.injective h)
              (fun e he => ⟨eE e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simp only [H', Equiv.symm_apply_apply, Sym2.mem_map]
                exact ⟨eV.symm v, (Finset.mem_filter.mp he).2, eV.apply_symm_apply v⟩⟩, eE.symm_apply_apply e⟩)
          rw [hcardE]; exact hD _
        exact totalColorable_of_equiv eV eE (fun e => by simp [H']) (hn₀_min _ hcard _ H' hL' hD')
      hmaxE := fun {m'} H hL hD hgt => by
        by_contra hnotH
        have hle := hm_bd H hL hD
        have hklt : 5 * n₀ - m' < k₀ := by omega
        have heq : 5 * n₀ - (5 * n₀ - m') = m' := by omega
        exact Nat.find_min hex_k hklt (heq.symm ▸ ⟨H, hL, hD, hnotH⟩) }
  have hn₀_ge3 : 3 ≤ n₀ := M.n_ge_three
  -- Case split: is `M.G` already 5-regular, or is there a unique vertex `s` with `deg(s) < 5`?
  by_cases hreg5 : M.G.IsRegularOfDegree 5
  · -- Case A: `M.G` is 5-regular!
    have hnoPM : ∀ π : Finset (Fin m₀), ¬ M.G.IsPerfectMatching π := fun π hπ =>
      M.hnot (M.G.kostochka_five_regular_perfect_matching M.hloop hreg5 π hπ)
    obtain ⟨C₁, C₂, C₃, hd12, hd13, hd23, _, _, _, ho1, ho2, ho3, hc1, _, _⟩ :=
      five_regular_tutte_three_cuts M.G M.hloop hreg5 hnoPM
    have hC1_ge2 : 2 ≤ C₁.card := by
      rcases ho1 with ⟨k, hk⟩
      by_cases hk0 : k = 0
      · have h1 : C₁.card = 1 := by omega
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
        have hcut5 : (M.G.cutEdges C₁).card = 5 := by
          have heq : M.G.cutEdges C₁ = M.G.incEdges v := by
            ext e; simp only [M.G.mem_cutEdges, hv, Finset.mem_singleton, Multigraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨a, b, hab, rfl, _⟩; exact hab ▸ Sym2.mem_mk_left _ _
            · intro hve; have hz := M.G.ends_eq_otherEnd hve
              exact ⟨v, M.G.otherEnd e v hve, hz, rfl, (M.hloop.ne_of_ends hz).symm⟩
          rw [heq, M.G.card_incEdges, hreg5 v]
        omega
      · omega
    have hC1c_ge2 : 2 ≤ (Finset.univ \ C₁).card := by
      obtain ⟨v₂, hv₂⟩ := Finset.card_pos.mp (by rcases ho2 with ⟨k, hk⟩; omega : 0 < C₂.card)
      obtain ⟨v₃, hv₃⟩ := Finset.card_pos.mp (by rcases ho3 with ⟨k, hk⟩; omega : 0 < C₃.card)
      have hv23 : v₂ ≠ v₃ := fun h => Finset.disjoint_left.mp hd23 hv₂ (h ▸ hv₃)
      have hsub : ({v₂, v₃} : Finset (Fin n₀)) ⊆ Finset.univ \ C₁ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hd12.symm hv₂⟩
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hd13.symm hv₃⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair hv23] at this; exact this
    rcases hc1 with h1 | h3
    · exact M.no_one_cut C₁ h1
    · exact M.no_three_cut C₁ hC1_ge2 hC1c_ge2 h3
  · -- Case B: there exists a unique vertex `s : Fin n₀` with `deg(s) < 5` (and `3 ≤ deg(s) ≤ 4`)!
    have hex_s : ∃ s : Fin n₀, M.G.degree s < 5 := by
      by_contra hall; push Not at hall
      exact hreg5 fun v => le_antisymm (M.hdeg v) (hall v)
    obtain ⟨s, hs_lt⟩ := hex_s
    have hdeg_other : ∀ v : Fin n₀, v ≠ s → M.G.degree v = 5 := fun v hv => by
      by_contra hne
      exact hv (M.at_most_one_lt_five (lt_of_le_of_ne (M.hdeg v) hne) hs_lt)
    let d : ℕ := 5 - M.G.degree s
    have hd_pos : 1 ≤ d := by omega
    -- Construct 5-regular multigraph `H` = `G ⊔ G'` + `d` bridge edges between `inl s` and `inr s`!
    let H : Multigraph (Fin n₀ ⊕ Fin n₀) ((Fin m₀ ⊕ Fin m₀) ⊕ Fin d) :=
      { ends := fun
        | Sum.inl (Sum.inl e) => (M.G.ends e).map Sum.inl
        | Sum.inl (Sum.inr e) => (M.G.ends e).map Sum.inr
        | Sum.inr _ => s(Sum.inl s, Sum.inr s) }
    have hH_loop : H.IsLoopless := by
      rintro ((e | e) | i) hdiag
      · induction hg : M.G.ends e using Sym2.ind with
        | _ a b => exact M.hloop.ne_of_ends hg (by simpa [H, hg] using hdiag)
      · induction hg : M.G.ends e using Sym2.ind with
        | _ a b => exact M.hloop.ne_of_ends hg (by simpa [H, hg] using hdiag)
      · simp [H] at hdiag
    have hH_reg : H.IsRegularOfDegree 5 := by
      have hdeg_side : ∀ (b : Bool) (v : Fin n₀),
          H.degree (if b then Sum.inl v else Sum.inr v) = M.G.degree v + if v = s then d else 0 := by
        intro b v
        rw [H.degree_eq_card_filter, M.G.degree_eq_card_filter]
        let fL : Fin m₀ → (Fin m₀ ⊕ Fin m₀) ⊕ Fin d := fun e => Sum.inl (if b then Sum.inl e else Sum.inr e)
        let fR : Fin d → (Fin m₀ ⊕ Fin m₀) ⊕ Fin d := Sum.inr
        have hfL_inj : Function.Injective fL := fun _ _ h => by
          cases b <;> simp [fL] at h <;> exact h
        have hdisj : Disjoint ((Finset.univ.filter fun e : Fin m₀ => v ∈ M.G.ends e).image fL)
            (if v = s then Finset.univ.image fR else ∅) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp h1
          split_ifs at h2
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2; cases hi
          · exact Finset.notMem_empty _ h2
        have heq : (Finset.univ.filter fun e => (if b then Sum.inl v else Sum.inr v) ∈ H.ends e) =
            ((Finset.univ.filter fun e : Fin m₀ => v ∈ M.G.ends e).image fL) ∪
            (if v = s then Finset.univ.image fR else ∅) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
          rcases e with ((e | e) | i)
          · by_cases hvs : v = s <;> cases b <;> simp [H, fL, fR, hvs, Sym2.mem_map]
          · by_cases hvs : v = s <;> cases b <;> simp [H, fL, fR, hvs, Sym2.mem_map]
          · by_cases hvs : v = s <;> cases b <;> simp [H, fL, fR, hvs]
        rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hfL_inj]
        split_ifs
        · rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
        · simp
      rintro (v | v)
      · have h := hdeg_side true v; simp only [↓reduceIte] at h; rw [h]
        by_cases hvs : v = s
        · subst hvs; simp only [↓reduceIte, d]; omega
        · simp only [hvs, ↓reduceIte, add_zero]; exact hdeg_other v hvs
      · have h := hdeg_side false v; simp only [Bool.false_eq_true, ↓reduceIte] at h; rw [h]
        by_cases hvs : v = s
        · subst hvs; simp only [↓reduceIte, d]; omega
        · simp only [hvs, ↓reduceIte, add_zero]; exact hdeg_other v hvs
    have hH_noPM : ∀ π, ¬ H.IsPerfectMatching π := fun π hπ => by
      have hcolH : H.TotalColorable 7 := H.kostochka_five_regular_perfect_matching hH_loop hH_reg π hπ
      refine M.hnot (M.G.totalColorable_pullback Sum.inl (fun e => Sum.inl (Sum.inl e))
        (fun _ _ h => Sum.inl.inj (Sum.inl.inj h)) (fun _ => rfl) hcolH)
    obtain ⟨C₁, C₂, C₃, hd12, hd13, hd23, hnc12, hnc13, hnc23, ho1, ho2, ho3, hc1, hc2, hc3⟩ :=
      five_regular_tutte_three_cuts H hH_loop hH_reg hH_noPM
    -- Because `Sum.inl s` and `Sum.inr s` are joined by bridge edge `Sum.inr ⟨0, hd_pos⟩`,
    -- NO two distinct `Cᵢ, Cⱼ` can contain `Sum.inl s` and `Sum.inr s` respectively!
    have hbridge : H.ends (Sum.inr ⟨0, hd_pos⟩) = s(Sum.inl s, Sum.inr s) := rfl
    -- Therefore AT LEAST TWO of `{C₁, C₂, C₃}` do NOT separate `Sum.inl s` and `Sum.inr s`!
    -- Helper: classify any `C` with `(H.cutEdges C).card ∈ {1, 3}` and `Sum.inl s ∈ C ↔ Sum.inr s ∈ C`!
    let allL : Finset (Fin n₀ ⊕ Fin n₀) := Finset.univ.image Sum.inl
    let allR : Finset (Fin n₀ ⊕ Fin n₀) := Finset.univ.image Sum.inr
    have classify_C : ∀ C : Finset (Fin n₀ ⊕ Fin n₀),
        ((H.cutEdges C).card = 1 ∨ (H.cutEdges C).card = 3) →
        (Sum.inl s ∈ C ↔ Sum.inr s ∈ C) →
        C = (Finset.univ.erase s).image Sum.inl ∨
        C = (Finset.univ.erase s).image Sum.inr ∨
        C = insert (Sum.inl s) allR ∨
        C = insert (Sum.inr s) allL := by
      intro C hcutC hsame_s
      let CL : Finset (Fin n₀) := Finset.univ.filter fun v => Sum.inl v ∈ C
      let CR : Finset (Fin n₀) := Finset.univ.filter fun v => Sum.inr v ∈ C
      -- `H.cutEdges C` splits into `G.cutEdges CL` (in left copy) and `G.cutEdges CR` (in right copy), with ZERO bridges!
      have hcut_card_sum : (H.cutEdges C).card = (M.G.cutEdges CL).card + (M.G.cutEdges CR).card := by
        let fL : Fin m₀ → (Fin m₀ ⊕ Fin m₀) ⊕ Fin d := fun e => Sum.inl (Sum.inl e)
        let fR : Fin m₀ → (Fin m₀ ⊕ Fin m₀) ⊕ Fin d := fun e => Sum.inl (Sum.inr e)
        have hdisj : Disjoint ((M.G.cutEdges CL).image fL) ((M.G.cutEdges CR).image fR) := by
          rw [Finset.disjoint_left]; intro e h1 h2
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨b, _, h⟩ := Finset.mem_image.mp h2; cases h
        have heq : H.cutEdges C = ((M.G.cutEdges CL).image fL) ∪ ((M.G.cutEdges CR).image fR) := by
          ext e; simp only [H.mem_cutEdges, Finset.mem_union, Finset.mem_image, M.G.mem_cutEdges]
          rcases e with ((e | e) | i)
          · constructor
            · rintro ⟨a, b, hab, ha, hb⟩
              left; refine ⟨e, ?_, rfl⟩
              induction hg : M.G.ends e using Sym2.ind with
              | _ u v =>
                have hsym : s(Sum.inl u, Sum.inl v) = s(a, b) := by simpa [H, hg] using hab
                rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨u, v, rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, fun h => hb (Finset.mem_filter.mp h).2⟩
                · exact ⟨v, u, Sym2.eq_swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, fun h => hb (Finset.mem_filter.mp h).2⟩
            · rintro (⟨e', ⟨u, v, huv, hu, hv⟩, heq⟩ | ⟨e', _, heq⟩)
              · cases heq; exact ⟨Sum.inl u, Sum.inl v, by simp [H, huv], (Finset.mem_filter.mp hu).2,
                  fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
              · cases heq
          · constructor
            · rintro ⟨a, b, hab, ha, hb⟩
              right; refine ⟨e, ?_, rfl⟩
              induction hg : M.G.ends e using Sym2.ind with
              | _ u v =>
                have hsym : s(Sum.inr u, Sum.inr v) = s(a, b) := by simpa [H, hg] using hab
                rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨u, v, rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, fun h => hb (Finset.mem_filter.mp h).2⟩
                · exact ⟨v, u, Sym2.eq_swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, fun h => hb (Finset.mem_filter.mp h).2⟩
            · rintro (⟨e', _, heq⟩ | ⟨e', ⟨u, v, huv, hu, hv⟩, heq⟩)
              · cases heq
              · cases heq; exact ⟨Sum.inr u, Sum.inr v, by simp [H, huv], (Finset.mem_filter.mp hu).2,
                  fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
          · constructor
            · rintro ⟨a, b, hab, ha, hb⟩
              simp only [H, Sym2.eq_iff] at hab
              rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact absurd (hsame_s.mp ha) hb
              · exact absurd (hsame_s.mpr ha) hb
            · rintro (⟨_, _, heq⟩ | ⟨_, _, heq⟩) <;> cases heq
        rw [heq, Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inl.inj h)),
            Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inl.inj h))]
      -- Neither `(M.G.cutEdges CL).card` nor `(M.G.cutEdges CR).card` can equal `1` (by `no_one_cut`)!
      have hL_ne1 : (M.G.cutEdges CL).card ≠ 1 := M.no_one_cut CL
      have hR_ne1 : (M.G.cutEdges CR).card ≠ 1 := M.no_one_cut CR
      have h03 : ((M.G.cutEdges CL).card = 3 ∧ (M.G.cutEdges CR).card = 0) ∨
                 ((M.G.cutEdges CL).card = 0 ∧ (M.G.cutEdges CR).card = 3) := by omega
      -- Helper: if `(M.G.cutEdges A).card = 0`, then `A = ∅` or `A = Finset.univ`!
      have h0_eq : ∀ A : Finset (Fin n₀), (M.G.cutEdges A).card = 0 → A = ∅ ∨ A = Finset.univ := by
        intro A h0
        by_cases hA1 : A.Nonempty
        · by_cases hA2 : (Finset.univ \ A).Nonempty
          · exact False.elim (M.no_zero_cut A hA1 hA2 (Finset.card_eq_zero.mp h0))
          · right; ext x; simp only [Finset.mem_univ, iff_true]
            by_contra hx; exact hA2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩
        · left; exact Finset.not_nonempty_iff_eq_empty.mp hA1
      -- Helper: if `(M.G.cutEdges A).card = 3`, then `A = {s}` or `A = Finset.univ.erase s`!
      have h3_eq : ∀ A : Finset (Fin n₀), (M.G.cutEdges A).card = 3 → A = {s} ∨ A = Finset.univ.erase s := by
        intro A h3
        have hA_ne0 : A.card ≠ 0 := fun h => by
          have hA : A = ∅ := Finset.card_eq_zero.mp h
          have hc : M.G.cutEdges A = ∅ := by ext e; simp [M.G.mem_cutEdges, hA]
          rw [hc] at h3; simp at h3
        have hAc_ne0 : (Finset.univ \ A).card ≠ 0 := fun h => by
          have hAc : Finset.univ \ A = ∅ := Finset.card_eq_zero.mp h
          have hc : M.G.cutEdges A = ∅ := by
            ext e; simp only [M.G.mem_cutEdges, Finset.notMem_empty, iff_false]; rintro ⟨_, b, _, _, hb⟩
            exact Finset.notMem_empty b (hAc ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩)
          rw [hc] at h3; simp at h3
        have h1_or : A.card = 1 ∨ (Finset.univ \ A).card = 1 := by
          by_contra h; push Not at h
          exact M.no_three_cut A (by omega) (by omega) h3
        rcases h1_or with h1 | h1
        · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
          have hdv : M.G.degree v = 3 := by
            have heq : M.G.cutEdges A = M.G.incEdges v := by
              ext e; simp only [M.G.mem_cutEdges, hv, Finset.mem_singleton, Multigraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨_, _, hab, rfl, _⟩; exact hab ▸ Sym2.mem_mk_left _ _
              · intro hve; have hz := M.G.ends_eq_otherEnd hve
                exact ⟨v, M.G.otherEnd e v hve, hz, rfl, (M.hloop.ne_of_ends hz).symm⟩
            rw [← M.G.card_incEdges, ← heq, h3]
          have hvs : v = s := by by_contra hne; have := hdeg_other v hne; omega
          exact Or.inl (hvs ▸ hv)
        · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
          have hAv : A = Finset.univ.erase v := by
            ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            constructor
            · intro hx hxv; subst hxv
              have hmem : x ∈ Finset.univ \ A := by rw [hv]; simp
              exact (Finset.mem_sdiff.mp hmem).2 hx
            · intro hxv; by_contra hx
              have hmem : x ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
              rw [hv, Finset.mem_singleton] at hmem; exact hxv hmem
          have hdv : M.G.degree v = 3 := by
            have heq : M.G.cutEdges A = M.G.incEdges v := by
              ext e; simp only [M.G.mem_cutEdges, hAv, Finset.mem_erase, Finset.mem_univ, and_true,
                not_not, Multigraph.incEdges, Finset.mem_filter, true_and]
              constructor
              · rintro ⟨_, _, hab, _, rfl⟩; exact hab ▸ Sym2.mem_mk_right _ _
              · intro hve; have hz := M.G.ends_eq_otherEnd hve
                exact ⟨M.G.otherEnd e v hve, v, hz.trans Sym2.eq_swap, (M.hloop.ne_of_ends hz).symm, rfl⟩
            rw [← M.G.card_incEdges, ← heq, h3]
          have hvs : v = s := by by_contra hne; have := hdeg_other v hne; omega
          exact Or.inr (hvs ▸ hAv)
      have hC_recon : C = CL.image Sum.inl ∪ CR.image Sum.inr := by
        ext (v | v) <;> simp [CL, CR]
      rcases h03 with ⟨hL3, hR0⟩ | ⟨hL0, hR3⟩
      · rcases h3_eq CL hL3 with hCL | hCL
        · have hsR : Sum.inr s ∈ C := hsame_s.mp (by
            have hsL : s ∈ CL := by rw [hCL]; simp
            exact (Finset.mem_filter.mp hsL).2)
          have hCR : CR = Finset.univ := (h0_eq CR hR0).resolve_left fun h => by
            have : s ∈ CR := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsR⟩
            rw [h] at this; exact Finset.notMem_empty _ this
          right; right; left; rw [hC_recon, hCL, hCR]; ext x; simp [allR]
        · have hsR : Sum.inr s ∉ C := fun h => by
            have : s ∈ CL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame_s.mpr h⟩
            rw [hCL] at this; exact (Finset.mem_erase.mp this).1 rfl
          have hCR : CR = ∅ := (h0_eq CR hR0).resolve_right fun h => by
            have : s ∈ CR := h ▸ Finset.mem_univ s
            exact hsR (Finset.mem_filter.mp this).2
          left; rw [hC_recon, hCL, hCR]; simp
      · rcases h3_eq CR hR3 with hCR | hCR
        · have hsL : Sum.inl s ∈ C := hsame_s.mpr (by
            have hsR : s ∈ CR := by rw [hCR]; simp
            exact (Finset.mem_filter.mp hsR).2)
          have hCL : CL = Finset.univ := (h0_eq CL hL0).resolve_left fun h => by
            have : s ∈ CL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsL⟩
            rw [h] at this; exact Finset.notMem_empty _ this
          right; right; right; rw [hC_recon, hCL, hCR]; ext x; simp [allL]
        · have hsL : Sum.inl s ∉ C := fun h => by
            have : s ∈ CR := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame_s.mp h⟩
            rw [hCR] at this; exact (Finset.mem_erase.mp this).1 rfl
          have hCL : CL = ∅ := (h0_eq CL hL0).resolve_right fun h => by
            have : s ∈ CL := h ▸ Finset.mem_univ s
            exact hsL (Finset.mem_filter.mp this).2
          right; left; rw [hC_recon, hCL, hCR]; simp
    -- Pick the two of `{C₁, C₂, C₃}` that do NOT separate `Sum.inl s` and `Sum.inr s`, plus the third!
    have hcontra_pair : ∀ (A B Z : Finset (Fin n₀ ⊕ Fin n₀)),
        Disjoint A B → Disjoint A Z → Disjoint B Z →
        Odd Z.card → ((H.cutEdges Z).card = 1 ∨ (H.cutEdges Z).card = 3) →
        (A = (Finset.univ.erase s).image Sum.inl ∨ A = (Finset.univ.erase s).image Sum.inr ∨
         A = insert (Sum.inl s) allR ∨ A = insert (Sum.inr s) allL) →
        (B = (Finset.univ.erase s).image Sum.inl ∨ B = (Finset.univ.erase s).image Sum.inr ∨
         B = insert (Sum.inl s) allR ∨ B = insert (Sum.inr s) allL) → False := by
      intro A B Z hdAB hdAZ hdBZ hoZ hcZ hA hB
      -- Pick a vertex `t ≠ s` in `Fin n₀` (exists since `n₀ ≥ 3`)
      obtain ⟨t, ht_er⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]; omega :
        0 < (Finset.univ.erase s).card)
      have hts : t ≠ s := (Finset.mem_erase.mp ht_er).1
      -- Helper: if `A ∪ B = Finset.univ`, then `Z = ∅`, contradicting `Odd Z.card`!
      have hno_cover : A ∪ B = Finset.univ → False := fun hcov => by
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rcases hoZ with ⟨k, hk⟩; omega : 0 < Z.card)
        have hm : z ∈ A ∪ B := hcov ▸ Finset.mem_univ z
        rcases Finset.mem_union.mp hm with h | h
        · exact Finset.disjoint_left.mp hdAZ h hz
        · exact Finset.disjoint_left.mp hdBZ h hz
      -- Helper: if `A` and `B` are `erase s` on opposite sides, then `Z ⊆ {inl s, inr s}`, so `|Z| = 1`, cut = 5!
      have hboth_small : (A ∪ B = Finset.univ \ {Sum.inl s, Sum.inr s}) → False := fun hcov => by
        have hZsub : Z ⊆ {Sum.inl s, Sum.inr s} := by
          intro z hz; by_contra hnot
          have hm : z ∈ A ∪ B := hcov ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
          rcases Finset.mem_union.mp hm with h | h
          · exact Finset.disjoint_left.mp hdAZ h hz
          · exact Finset.disjoint_left.mp hdBZ h hz
        have hZle2 : Z.card ≤ 2 := (Finset.card_le_card hZsub).trans Finset.card_le_two
        have hZ1 : Z.card = 1 := by rcases hoZ with ⟨k, hk⟩; omega
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hZ1
        have hcut5 : (H.cutEdges Z).card = 5 := by
          have heq : H.cutEdges Z = H.incEdges z := by
            ext e; simp only [H.mem_cutEdges, hz, Finset.mem_singleton, Multigraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨_, _, hab, rfl, _⟩; exact hab ▸ Sym2.mem_mk_left _ _
            · intro hze; have hw := H.ends_eq_otherEnd hze
              exact ⟨z, H.otherEnd e z hze, hw, rfl, (hH_loop.ne_of_ends hw).symm⟩
          rw [heq, H.card_incEdges, hH_reg z]
        omega
      rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl
      · exact Finset.disjoint_left.mp hdAB (Finset.mem_image_of_mem _ ht_er) (Finset.mem_image_of_mem _ ht_er)
      · exact hboth_small (by ext (x | x) <;> simp [Finset.mem_erase])
      · exact hno_cover (by ext (x | x) <;> by_cases hx : x = s <;> simp [allR, hx])
      · exact Finset.disjoint_left.mp hdAB (Finset.mem_image_of_mem _ ht_er) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
      · exact hboth_small (by ext (x | x) <;> simp [Finset.mem_erase])
      · exact Finset.disjoint_left.mp hdAB (Finset.mem_image_of_mem _ ht_er) (Finset.mem_image_of_mem _ ht_er)
      · exact Finset.disjoint_left.mp hdAB (Finset.mem_image_of_mem _ ht_er) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
      · exact hno_cover (by ext (x | x) <;> by_cases hx : x = s <;> simp [allL, hx])
      · exact hno_cover (by ext (x | x) <;> by_cases hx : x = s <;> simp [allR, hx])
      · exact Finset.disjoint_left.mp hdAB (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ t))) (Finset.mem_image_of_mem _ ht_er)
      · exact Finset.disjoint_left.mp hdAB (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
      · exact Finset.disjoint_left.mp hdAB (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ s)))
      · exact Finset.disjoint_left.mp hdAB (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ t))) (Finset.mem_image_of_mem _ ht_er)
      · exact hno_cover (by ext (x | x) <;> by_cases hx : x = s <;> simp [allL, hx])
      · exact Finset.disjoint_left.mp hdAB (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ s)))
      · exact Finset.disjoint_left.mp hdAB (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    -- Now pick the 2 components not separating `inl s` and `inr s`!
    by_cases h1 : Sum.inl s ∈ C₁ ↔ Sum.inr s ∈ C₁
    · by_cases h2 : Sum.inl s ∈ C₂ ↔ Sum.inr s ∈ C₂
      · exact hcontra_pair C₁ C₂ C₃ hd12 hd13 hd23 ho3 hc3 (classify_C C₁ hc1 h1) (classify_C C₂ hc2 h2)
      · -- `C₂` separates `inl s` and `inr s`, so `C₃` cannot!
        have h3 : Sum.inl s ∈ C₃ ↔ Sum.inr s ∈ C₃ := by
          constructor <;> intro hm
          · exfalso
            by_cases h2L : Sum.inl s ∈ C₂
            · exact Finset.disjoint_left.mp hd23 h2L hm
            · have h2R : Sum.inr s ∈ C₂ := by by_contra hR; exact h2 ⟨fun h => absurd h h2L, fun h => absurd h hR⟩
              exact hnc23 (Sum.inr ⟨0, hd_pos⟩) (Sum.inr s) h2R (Sum.inl s) hm (hbridge.trans Sym2.eq_swap)
          · exfalso
            by_cases h2R : Sum.inr s ∈ C₂
            · exact Finset.disjoint_left.mp hd23 h2R hm
            · have h2L : Sum.inl s ∈ C₂ := by by_contra hL; exact h2 ⟨fun h => absurd h hL, fun h => absurd h h2R⟩
              exact hnc23 (Sum.inr ⟨0, hd_pos⟩) (Sum.inl s) h2L (Sum.inr s) hm hbridge
        exact hcontra_pair C₁ C₃ C₂ hd13 hd12 hd23.symm ho2 hc2 (classify_C C₁ hc1 h1) (classify_C C₃ hc3 h3)
    · -- `C₁` separates `inl s` and `inr s`, so neither `C₂` nor `C₃` can!
      have h2 : Sum.inl s ∈ C₂ ↔ Sum.inr s ∈ C₂ := by
        constructor <;> intro hm
        · exfalso
          by_cases h1L : Sum.inl s ∈ C₁
          · exact Finset.disjoint_left.mp hd12 h1L hm
          · have h1R : Sum.inr s ∈ C₁ := by by_contra hR; exact h1 ⟨fun h => absurd h h1L, fun h => absurd h hR⟩
            exact hnc12 (Sum.inr ⟨0, hd_pos⟩) (Sum.inr s) h1R (Sum.inl s) hm (hbridge.trans Sym2.eq_swap)
        · exfalso
          by_cases h1R : Sum.inr s ∈ C₁
          · exact Finset.disjoint_left.mp hd12 h1R hm
          · have h1L : Sum.inl s ∈ C₁ := by by_contra hL; exact h1 ⟨fun h => absurd h hL, fun h => absurd h h1R⟩
            exact hnc12 (Sum.inr ⟨0, hd_pos⟩) (Sum.inl s) h1L (Sum.inr s) hm hbridge
      have h3 : Sum.inl s ∈ C₃ ↔ Sum.inr s ∈ C₃ := by
        constructor <;> intro hm
        · exfalso
          by_cases h1L : Sum.inl s ∈ C₁
          · exact Finset.disjoint_left.mp hd13 h1L hm
          · have h1R : Sum.inr s ∈ C₁ := by by_contra hR; exact h1 ⟨fun h => absurd h h1L, fun h => absurd h hR⟩
            exact hnc13 (Sum.inr ⟨0, hd_pos⟩) (Sum.inr s) h1R (Sum.inl s) hm (hbridge.trans Sym2.eq_swap)
        · exfalso
          by_cases h1R : Sum.inr s ∈ C₁
          · exact Finset.disjoint_left.mp hd13 h1R hm
          · have h1L : Sum.inl s ∈ C₁ := by by_contra hL; exact h1 ⟨fun h => absurd h hL, fun h => absurd h h1R⟩
            exact hnc13 (Sum.inr ⟨0, hd_pos⟩) (Sum.inl s) h1L (Sum.inr s) hm hbridge
      exact hcontra_pair C₂ C₃ C₁ hd23 hd12.symm hd13.symm ho1 hc1 (classify_C C₂ hc2 h2) (classify_C C₃ hc3 h3)

end Theorem3

end Multigraph

namespace TotalColoring

/-- **Kostochka (1996) + Rosenfeld/Vijayaditya (1971):** Every finite simple graph `G` with
`G.maxDegree ≤ 5` satisfies `G.totalChromaticNumber ≤ G.maxDegree + 2` (the exact `Δ ≤ 5`
case of the Total Coloring Conjecture). -/
theorem kostochka_simpleGraph_maxDegree_le_five
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : G.maxDegree ≤ 5) :
    G.totalChromaticNumber ≤ G.maxDegree + 2 := by
  by_cases h3 : G.maxDegree ≤ 3
  · exact TotalColoring.totalChromaticNumber_le_add_two_of_maxDegree_le_three G h3
  · by_cases h4 : G.maxDegree = 4
    · rw [h4]
      exact G.totalChromaticNumber_le_of_totalColorable
        (G.totalColorable_of_toMultigraph
          (G.toMultigraph.kostochka_multigraph_maxDegree_le_four
            G.toMultigraph_isLoopless (G.toMultigraph_maxDegreeLE h4.le)))
    · have h5 : G.maxDegree = 5 := by omega
      rw [h5]
      exact G.totalChromaticNumber_le_of_totalColorable
        (G.toMultigraph_isLoopless |> fun hL =>
          G.totalColorable_of_toMultigraph
            (G.toMultigraph.kostochka_multigraph_maxDegree_le_five
              hL (G.toMultigraph_maxDegreeLE h5.le)))

end TotalColoring
