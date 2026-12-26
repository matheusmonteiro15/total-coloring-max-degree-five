module

public import TotalColoring.Defs
public import TotalColoring.SmallDegree
public import TotalColoring.Eulerian
public import TotalColoring.DegreeFour

/-!
# Kostochka's Lemmas 4 and 5: Decomposition of 5-Regular Multigraphs with a Perfect Matching

We formalize Section 4 of Kostochka (1996, *Discrete Math.* 162, pp. 203–207):

- `Multigraph.OptimalCutMatching` and `Multigraph.lemma4_optimal_cut_matching`:
  Every finite loopless `5`-regular multigraph `G` with a perfect matching admits a perfect
  matching `π` and bipartition `[V₁, V₁ᶜ]` satisfying Lemma 4 (1)–(3):
  1. `Δ(G(V₁)) ≤ 2` and `Δ(G(V₁ᶜ)) ≤ 2`;
  2. `G_π := (G \ π) \ (E(G₁) ∪ E(G₂))` has the same connected components as `G \ π`;
  3. No edge `(v₁, v₂) ∉ π` with `v₁ ∈ V₁, v₂ ∉ V₁` has `deg_{G₁ \ π}(v₁) = deg_{G₂ \ π}(v₂) = 2`.
- `Multigraph.Lemma5Decomp` and `Multigraph.lemma5_five_regular_decomp`:
  Constructs a modified perfect matching `π'` (preserving Lemma 4 (1)–(3)) and a partition
  `(F₁, F₂, F₃)` of `E(G) \ π'` together with the explicit decomposition of `G(F₃)` into
  vertex-disjoint bad odd cycles, oriented bad paths, and special `0`-bad `4`-cycles,
  satisfying all properties (1)–(8) of Kostochka's Lemma 5.
-/

@[expose] public section

open SimpleGraph

namespace Multigraph

section Lemma4

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A perfect matching `π` and bipartition `V₁ : Finset V` satisfying Kostochka's Lemma 4 (1)–(3). -/
structure OptimalCutMatching (G : Multigraph V E) (hloop : G.IsLoopless)
    (π : Finset E) (V₁ : Finset V) : Prop where
  pm : G.IsPerfectMatching π
  deg1 : ∀ v ∈ V₁, (Finset.univ.filter fun e : E => v ∈ G.ends e ∧ ∀ w ∈ G.ends e, w ∈ V₁).card ≤ 2
  deg2 : ∀ v ∉ V₁, (Finset.univ.filter fun e : E => v ∈ G.ends e ∧ ∀ w ∈ G.ends e, w ∉ V₁).card ≤ 2
  same_comp : ∀ u v : V,
    ((G.restrictEdges (Finset.univ \ π)).toSimpleGraph (fun e => hloop e.1)).Reachable u v ↔
    ((G.restrictEdges (G.cutEdges V₁ \ π)).toSimpleGraph (fun e => hloop e.1)).Reachable u v
  no_deg2_cross : ∀ e : E, e ∉ π → ∀ v₁ v₂ : V, G.ends e = s(v₁, v₂) →
    v₁ ∈ V₁ → v₂ ∉ V₁ →
    ¬ ((Finset.univ.filter fun f : E => f ∉ π ∧ v₁ ∈ G.ends f ∧ ∀ w ∈ G.ends f, w ∈ V₁).card = 2 ∧
       (Finset.univ.filter fun f : E => f ∉ π ∧ v₂ ∈ G.ends f ∧ ∀ w ∈ G.ends f, w ∉ V₁).card = 2)

/-- **Kostochka's Lemma 4 (1996, pp. 203–204):**
Every finite loopless `5`-regular multigraph with a perfect matching admits a perfect matching `π`
and a bipartition `V₁ : Finset V` satisfying `OptimalCutMatching`. -/
theorem lemma4_optimal_cut_matching (G : Multigraph V E) (hloop : G.IsLoopless)
    (hreg : G.IsRegularOfDegree 5) (π₀ : Finset E) (hπ₀ : G.IsPerfectMatching π₀) :
    ∃ (π : Finset E) (V₁ : Finset V), G.OptimalCutMatching hloop π V₁ := by
  classical
  let M : ℕ := Fintype.card E + 1
  let score (p : Finset E × Finset V) : ℕ :=
    (G.cutEdges p.2 \ p.1).card * M + (G.cutEdges p.2).card
  let valid : Finset (Finset E × Finset V) :=
    Finset.univ.filter fun p => G.IsPerfectMatching p.1
  have hvalid_ne : valid.Nonempty :=
    ⟨(π₀, ∅), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ₀⟩⟩
  obtain ⟨⟨π, V₁⟩, hmem, hmax⟩ := Finset.exists_max_image valid score hvalid_ne
  have hπ : G.IsPerfectMatching π := (Finset.mem_filter.mp hmem).2
  have hmax_le : ∀ V₁' : Finset V,
      (G.cutEdges V₁' \ π).card < (G.cutEdges V₁ \ π).card ∨
      ((G.cutEdges V₁' \ π).card = (G.cutEdges V₁ \ π).card ∧
        (G.cutEdges V₁').card ≤ (G.cutEdges V₁).card) := by
    intro V₁'
    have hle := hmax (π, V₁') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ⟩)
    dsimp only [score] at hle
    have hc1 : (G.cutEdges V₁).card < M := by
      have := Finset.card_le_univ (G.cutEdges V₁); omega
    have hc2 : (G.cutEdges V₁').card < M := by
      have := Finset.card_le_univ (G.cutEdges V₁'); omega
    by_cases hlt : (G.cutEdges V₁' \ π).card < (G.cutEdges V₁ \ π).card
    · exact Or.inl hlt
    · right
      have heq : (G.cutEdges V₁' \ π).card = (G.cutEdges V₁ \ π).card := by
        by_contra hne
        have hgt : (G.cutEdges V₁ \ π).card + 1 ≤ (G.cutEdges V₁' \ π).card := by omega
        have hmul : ((G.cutEdges V₁ \ π).card + 1) * M ≤ (G.cutEdges V₁' \ π).card * M :=
          Nat.mul_le_mul_right M hgt
        rw [Nat.add_mul, one_mul] at hmul
        omega
      rw [heq] at hle
      exact ⟨heq, by omega⟩
  -- Helper: degree split at any vertex `v` relative to `V₁`.
  have hdeg_split : ∀ (v : V),
      (Finset.univ.filter fun e : E => v ∈ G.ends e ∧ e ∈ G.cutEdges V₁).card +
      (Finset.univ.filter fun e : E => v ∈ G.ends e ∧ e ∉ G.cutEdges V₁).card = 5 := by
    intro v
    have hdisj : Disjoint
        (Finset.univ.filter fun e : E => v ∈ G.ends e ∧ e ∈ G.cutEdges V₁)
        (Finset.univ.filter fun e : E => v ∈ G.ends e ∧ e ∉ G.cutEdges V₁) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : (Finset.univ.filter fun e : E => v ∈ G.ends e ∧ e ∈ G.cutEdges V₁) ∪
        (Finset.univ.filter fun e : E => v ∈ G.ends e ∧ e ∉ G.cutEdges V₁) =
        Finset.univ.filter fun e : E => v ∈ G.ends e := by
      ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [hunion]
    have h5 := hreg v; rw [G.degree_eq_card_filter v] at h5; convert h5
  -- Helper: `π` has exactly 1 edge at each vertex `v`.
  have hpi_card : ∀ (v : V), (π.filter fun e => v ∈ G.ends e).card = 1 := by
    intro v
    have h1 := hπ v
    convert h1
  -- (1a) `deg1`: every `v ∈ V₁` has at most 2 internal edges in `V₁`.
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
        exact ⟨hv_e, fun ⟨u, w, he, _, hw⟩ => hw (hall w (he ▸ Sym2.mem_mk_right u w))⟩
      · rintro ⟨hv_e, hncut⟩
        refine ⟨hv_e, fun w hw => ?_⟩
        by_contra hw1
        obtain ⟨x, hx⟩ := G.ends_eq_otherEnd_any hv_e
        rw [hx, Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact hw1 hv
        · exact hncut ⟨v, w, hx, hv, hw1⟩
    have hsp := hdeg_split v
    rw [← hEin_eq] at hsp
    change E_cut.card + E_in.card = 5 at hsp
    have hEin_ge3 : 3 ≤ E_in.card := by change 2 < E_in.card at hgt; omega
    let V₁' := V₁.erase v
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
    have hdisj_all : Disjoint (G.cutEdges V₁ \ E_cut) E_in := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rw [hEin_eq] at h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_sdiff.mp h1).1
    have hsub_all : E_cut ⊆ G.cutEdges V₁ := fun e he => (Finset.mem_filter.mp he).2.2
    have hcard_all : (G.cutEdges V₁').card = (G.cutEdges V₁).card - E_cut.card + E_in.card := by
      rw [hcut_eq, Finset.card_union_of_disjoint hdisj_all, Finset.card_sdiff,
          Finset.inter_eq_left.mpr hsub_all]
    have hcut_pi_eq : G.cutEdges V₁' \ π = ((G.cutEdges V₁ \ π) \ (E_cut \ π)) ∪ (E_in \ π) := by
      rw [hcut_eq]; ext e; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    have hdisj_pi : Disjoint ((G.cutEdges V₁ \ π) \ (E_cut \ π)) (E_in \ π) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact Finset.disjoint_left.mp hdisj_all
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).1,
          fun hc => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mpr ⟨hc, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).2⟩)⟩)
        (Finset.mem_sdiff.mp h2).1
    have hsub_pi : E_cut \ π ⊆ G.cutEdges V₁ \ π := Finset.sdiff_subset_sdiff hsub_all subset_rfl
    have hcard_pi : (G.cutEdges V₁' \ π).card =
        (G.cutEdges V₁ \ π).card - (E_cut \ π).card + (E_in \ π).card := by
      rw [hcut_pi_eq, Finset.card_union_of_disjoint hdisj_pi, Finset.card_sdiff,
          Finset.inter_eq_left.mpr hsub_pi]
    -- Count `E_in ∩ π` (at most 1 edge, since `π` is a matching at `v`!).
    have hpi_in_le1 : (E_in ∩ π).card ≤ 1 := by
      have hsub : E_in ∩ π ⊆ π.filter fun e => v ∈ G.ends e := fun e he =>
        Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp he).2, (Finset.mem_filter.mp (Finset.mem_inter.mp he).1).2.1⟩
      exact (Finset.card_le_card hsub).trans (hpi_card v).le
    have hEin_pi_ge : E_in.card - 1 ≤ (E_in \ π).card := by
      have h := Finset.card_sdiff (s := π) (t := E_in)
      rw [Finset.inter_comm] at h; omega
    have hEcut_pi_le : (E_cut \ π).card ≤ E_cut.card := Finset.card_le_card Finset.sdiff_subset
    have hle_all : E_cut.card ≤ (G.cutEdges V₁).card := Finset.card_le_card hsub_all
    have hle_pi : (E_cut \ π).card ≤ (G.cutEdges V₁ \ π).card := Finset.card_le_card hsub_pi
    rcases hmax_le V₁' with hlt | ⟨_, hle⟩ <;> omega
  -- (1b) `deg2`: every `v ∉ V₁` has at most 2 internal edges outside `V₁`.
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
        exact ⟨hv_e, fun ⟨u, w, he, hu, _⟩ => hall u (he ▸ Sym2.mem_mk_left u w) hu⟩
      · rintro ⟨hv_e, hncut⟩
        refine ⟨hv_e, fun w hw hw1 => ?_⟩
        obtain ⟨x, hx⟩ := G.ends_eq_otherEnd_any hv_e
        rw [hx, Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact hv hw1
        · exact hncut ⟨w, v, hx.trans Sym2.eq_swap, hw1, hv⟩
    have hsp := hdeg_split v
    rw [← hEin_eq] at hsp
    change E_cut.card + E_in.card = 5 at hsp
    have hEin_ge3 : 3 ≤ E_in.card := by change 2 < E_in.card at hgt; omega
    let V₁' := insert v V₁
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
    have hdisj_all : Disjoint (G.cutEdges V₁ \ E_cut) E_in := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rw [hEin_eq] at h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_sdiff.mp h1).1
    have hsub_all : E_cut ⊆ G.cutEdges V₁ := fun e he => (Finset.mem_filter.mp he).2.2
    have hcard_all : (G.cutEdges V₁').card = (G.cutEdges V₁).card - E_cut.card + E_in.card := by
      rw [hcut_eq, Finset.card_union_of_disjoint hdisj_all, Finset.card_sdiff,
          Finset.inter_eq_left.mpr hsub_all]
    have hcut_pi_eq : G.cutEdges V₁' \ π = ((G.cutEdges V₁ \ π) \ (E_cut \ π)) ∪ (E_in \ π) := by
      rw [hcut_eq]; ext e; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    have hdisj_pi : Disjoint ((G.cutEdges V₁ \ π) \ (E_cut \ π)) (E_in \ π) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact Finset.disjoint_left.mp hdisj_all
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).1,
          fun hc => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mpr ⟨hc, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).2⟩)⟩)
        (Finset.mem_sdiff.mp h2).1
    have hsub_pi : E_cut \ π ⊆ G.cutEdges V₁ \ π := Finset.sdiff_subset_sdiff hsub_all subset_rfl
    have hcard_pi : (G.cutEdges V₁' \ π).card =
        (G.cutEdges V₁ \ π).card - (E_cut \ π).card + (E_in \ π).card := by
      rw [hcut_pi_eq, Finset.card_union_of_disjoint hdisj_pi, Finset.card_sdiff,
          Finset.inter_eq_left.mpr hsub_pi]
    have hpi_in_le1 : (E_in ∩ π).card ≤ 1 := by
      have hsub : E_in ∩ π ⊆ π.filter fun e => v ∈ G.ends e := fun e he =>
        Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp he).2, (Finset.mem_filter.mp (Finset.mem_inter.mp he).1).2.1⟩
      exact (Finset.card_le_card hsub).trans (hpi_card v).le
    have hEin_pi_ge : E_in.card - 1 ≤ (E_in \ π).card := by
      have h := Finset.card_sdiff (s := π) (t := E_in)
      rw [Finset.inter_comm] at h; omega
    have hEcut_pi_le : (E_cut \ π).card ≤ E_cut.card := Finset.card_le_card Finset.sdiff_subset
    have hle_all : E_cut.card ≤ (G.cutEdges V₁).card := Finset.card_le_card hsub_all
    have hle_pi : (E_cut \ π).card ≤ (G.cutEdges V₁ \ π).card := Finset.card_le_card hsub_pi
    rcases hmax_le V₁' with hlt | ⟨_, hle⟩ <;> omega
  -- (2) `same_comp`: `G_π := cutEdges V₁ \ π` has the exact same reachability relation as `G \ π`!
  have hsame_comp : ∀ u v : V,
      ((G.restrictEdges (Finset.univ \ π)).toSimpleGraph (fun e => hloop e.1)).Reachable u v ↔
      ((G.restrictEdges (G.cutEdges V₁ \ π)).toSimpleGraph (fun e => hloop e.1)).Reachable u v := by
    let G_np := (G.restrictEdges (Finset.univ \ π)).toSimpleGraph (fun e => hloop e.1)
    let G_cut := (G.restrictEdges (G.cutEdges V₁ \ π)).toSimpleGraph (fun e => hloop e.1)
    have hle_g : G_cut ≤ G_np := fun a b ⟨⟨e, he⟩, hends⟩ =>
      ⟨⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp he).2⟩⟩, hends⟩
    intro u v
    refine ⟨?_, fun h => h.mono hle_g⟩
    intro hreach
    obtain ⟨p⟩ := hreach
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b w hab _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      by_contra hnr
      -- `a` and `b` are adjacent in `G \ π` via `e_ab ∉ π`, yet in DIFFERENT components of `G_cut`!
      obtain ⟨⟨e_ab, he_ab_np⟩, he_ab_ends⟩ := hab
      have he_ab_npi : e_ab ∉ π := (Finset.mem_sdiff.mp he_ab_np).2
      let W₁ : Finset V := Finset.univ.filter fun x => G_cut.connectedComponentMk x = G_cut.connectedComponentMk a
      have haW : a ∈ W₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hbW : b ∉ W₁ := fun h => hnr (SimpleGraph.ConnectedComponent.eq.mp (Finset.mem_filter.mp h).2.symm)
      have hno_cross : ∀ x ∈ W₁, ∀ y ∉ W₁, ∀ e ∈ G.cutEdges V₁ \ π, G.ends e ≠ s(x, y) := by
        intro x hx y hy e he hends
        have hadj : G_cut.Adj x y := ⟨⟨e, he⟩, hends⟩
        have heq := SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable
        exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans (Finset.mem_filter.mp hx).2⟩)
      -- Flip `V₁` on `W₁ᶜ`!
      let V₁' : Finset V := (V₁ ∩ W₁) ∪ ((Finset.univ \ V₁) \ W₁)
      have hV₁'_mem : ∀ x, x ∈ V₁' ↔ (x ∈ V₁ ∧ x ∈ W₁) ∨ (x ∉ V₁ ∧ x ∉ W₁) := by
        intro x; simp [V₁']
      have hsub_cut : G.cutEdges V₁ \ π ⊆ G.cutEdges V₁' \ π := by
        intro e he
        obtain ⟨he_cut, he_npi⟩ := Finset.mem_sdiff.mp he
        obtain ⟨x, y, hxy, hx1, hy1⟩ := (G.mem_cutEdges V₁ e).mp he_cut
        refine Finset.mem_sdiff.mpr ⟨?_, he_npi⟩
        by_cases hxW : x ∈ W₁ <;> by_cases hyW : y ∈ W₁
        · exact (G.mem_cutEdges V₁' e).mpr ⟨x, y, hxy, (hV₁'_mem x).mpr (Or.inl ⟨hx1, hxW⟩),
            fun h => by rcases (hV₁'_mem y).mp h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hy1 h1; exact h2 hyW⟩
        · exact absurd hxy (hno_cross x hxW y hyW e he)
        · exact absurd (hxy.trans Sym2.eq_swap) (hno_cross y hyW x hxW e he)
        · exact (G.mem_cutEdges V₁' e).mpr ⟨y, x, hxy.trans Sym2.eq_swap,
            (hV₁'_mem y).mpr (Or.inr ⟨hy1, hyW⟩),
            fun h => by rcases (hV₁'_mem x).mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hxW h2; exact h1 hx1⟩
      have hab_not_old : e_ab ∉ G.cutEdges V₁ \ π := fun h => hno_cross a haW b hbW e_ab h he_ab_ends
      have hab_in_new : e_ab ∈ G.cutEdges V₁' \ π := by
        refine Finset.mem_sdiff.mpr ⟨?_, he_ab_npi⟩
        by_cases ha1 : a ∈ V₁ <;> by_cases hb1 : b ∈ V₁
        · exact (G.mem_cutEdges V₁' e_ab).mpr ⟨a, b, he_ab_ends, (hV₁'_mem a).mpr (Or.inl ⟨ha1, haW⟩),
            fun h => by rcases (hV₁'_mem b).mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hbW h2; exact h1 hb1⟩
        · exact absurd (Finset.mem_sdiff.mpr ⟨(G.mem_cutEdges V₁ e_ab).mpr ⟨a, b, he_ab_ends, ha1, hb1⟩, he_ab_npi⟩) hab_not_old
        · exact absurd (Finset.mem_sdiff.mpr ⟨(G.mem_cutEdges V₁ e_ab).mpr ⟨b, a, he_ab_ends.trans Sym2.eq_swap, hb1, ha1⟩, he_ab_npi⟩) hab_not_old
        · exact (G.mem_cutEdges V₁' e_ab).mpr ⟨b, a, he_ab_ends.trans Sym2.eq_swap,
            (hV₁'_mem b).mpr (Or.inr ⟨hb1, hbW⟩),
            fun h => by rcases (hV₁'_mem a).mp h with ⟨h1, _⟩ | ⟨_, h2⟩; exact ha1 h1; exact h2 haW⟩
      have hlt : (G.cutEdges V₁ \ π).card < (G.cutEdges V₁' \ π).card :=
        Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub_cut |>.mpr ⟨e_ab, hab_in_new, hab_not_old⟩)
      rcases hmax_le V₁' with h1 | ⟨h2, _⟩ <;> omega
  -- (3) `no_deg2_cross`: swapping `v₁` and `v₂` increases `|cutEdges \ π|` by `2 * k ≥ 2`!
  have hno_cross2 : ∀ e : E, e ∉ π → ∀ v₁ v₂ : V, G.ends e = s(v₁, v₂) →
      v₁ ∈ V₁ → v₂ ∉ V₁ →
      ¬ ((Finset.univ.filter fun f : E => f ∉ π ∧ v₁ ∈ G.ends f ∧ ∀ w ∈ G.ends f, w ∈ V₁).card = 2 ∧
         (Finset.univ.filter fun f : E => f ∉ π ∧ v₂ ∈ G.ends f ∧ ∀ w ∈ G.ends f, w ∉ V₁).card = 2) := by
    intro e₀ he₀_npi v₁ v₂ he₀_ends hv₁ hv₂ ⟨h1_2, h2_2⟩
    have hv12 : v₁ ≠ v₂ := fun h => hv₂ (h ▸ hv₁)
    let V₁' : Finset V := insert v₂ (V₁.erase v₁)
    have hV₁'_mem : ∀ x, x ∈ V₁' ↔ x = v₂ ∨ (x ≠ v₁ ∧ x ∈ V₁) := by
      intro x; simp [V₁']
    -- Define the 4 disjoint edge groups of `univ \ π` incident to `{v₁, v₂}`:
    let E1_in := Finset.univ.filter fun f : E => f ∉ π ∧ v₁ ∈ G.ends f ∧ ∀ w ∈ G.ends f, w ∈ V₁
    let E2_in := Finset.univ.filter fun f : E => f ∉ π ∧ v₂ ∈ G.ends f ∧ ∀ w ∈ G.ends f, w ∉ V₁
    let E1_out := Finset.univ.filter fun f : E => f ∉ π ∧ v₁ ∈ G.ends f ∧ f ∈ G.cutEdges V₁ ∧ v₂ ∉ G.ends f
    let E2_out := Finset.univ.filter fun f : E => f ∉ π ∧ v₂ ∈ G.ends f ∧ f ∈ G.cutEdges V₁ ∧ v₁ ∉ G.ends f
    let E_par := Finset.univ.filter fun f : E => f ∉ π ∧ G.ends f = s(v₁, v₂)
    have hpar_pos : 1 ≤ E_par.card :=
      Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀_npi, he₀_ends⟩⟩
    -- At `v₁`: its `π`-edge cannot be in `V₁` (since `deg_{G₁}(v₁) ≤ 2` and `E1_in.card = 2`),
    -- so `E1_in`, `E1_out`, `E_par` partition the `4` edges of `univ \ π` incident to `v₁`!
    have h1_sum : E1_in.card + E1_out.card + E_par.card = 4 := by
      have hnp1 : (Finset.univ.filter fun f : E => f ∉ π ∧ v₁ ∈ G.ends f).card = 4 := by
        have hdisj : Disjoint (Finset.univ.filter fun f : E => f ∉ π ∧ v₁ ∈ G.ends f)
            (π.filter fun f => v₁ ∈ G.ends f) := by
          rw [Finset.disjoint_left]; intro f h1 h2
          exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).1
        have hunion : (Finset.univ.filter fun f : E => f ∉ π ∧ v₁ ∈ G.ends f) ∪
            (π.filter fun f => v₁ ∈ G.ends f) = Finset.univ.filter fun f : E => v₁ ∈ G.ends f := by
          ext f; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        have h5 := hreg v₁; rw [G.degree_eq_card_filter v₁] at h5
        have h1' := hpi_card v₁
        have := Finset.card_union_of_disjoint hdisj
        rw [hunion] at this
        have h5' : (Finset.univ.filter fun f : E => v₁ ∈ G.ends f).card = 5 := by convert h5
        omega
      have hd1 : Disjoint E1_in E1_out := by
        rw [Finset.disjoint_left]; intro f h1 h2
        obtain ⟨a, b, hab, _, hb⟩ := (G.mem_cutEdges V₁ f).mp (Finset.mem_filter.mp h2).2.2.2.1
        exact hb ((Finset.mem_filter.mp h1).2.2.2 b (hab ▸ Sym2.mem_mk_right a b))
      have hd2 : Disjoint (E1_in ∪ E1_out) E_par := by
        rw [Finset.disjoint_left]; intro f h1 h2
        have hfe := (Finset.mem_filter.mp h2).2.2
        rcases Finset.mem_union.mp h1 with h1' | h1'
        · exact hv₂ ((Finset.mem_filter.mp h1').2.2.2 v₂ (hfe ▸ Sym2.mem_mk_right v₁ v₂))
        · exact (Finset.mem_filter.mp h1').2.2.2.2 (hfe ▸ Sym2.mem_mk_right v₁ v₂)
      rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, ← hnp1]
      congr 1; ext f
      simp only [Finset.mem_union, E1_in, E1_out, E_par, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ((⟨hn, hv, _⟩ | ⟨hn, hv, _, _⟩) | ⟨hn, he⟩)
        · exact ⟨hn, hv⟩
        · exact ⟨hn, hv⟩
        · exact ⟨hn, he ▸ Sym2.mem_mk_left v₁ v₂⟩
      · rintro ⟨hn, hv⟩
        obtain ⟨w, hw⟩ := G.ends_eq_otherEnd_any hv
        by_cases hw2 : w = v₂
        · right; exact ⟨hn, hw2 ▸ hw⟩
        · by_cases hw1 : w ∈ V₁
          · left; left; refine ⟨hn, hv, fun x hx => ?_⟩
            rw [hw, Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption
          · left; right; refine ⟨hn, hv, (G.mem_cutEdges V₁ f).mpr ⟨v₁, w, hw, hv₁, hw1⟩, ?_⟩
            rw [hw, Sym2.mem_iff]; rintro (h | h); exact hv12.symm h; exact hw2 h.symm
    have h2_sum : E2_in.card + E2_out.card + E_par.card = 4 := by
      have hnp2 : (Finset.univ.filter fun f : E => f ∉ π ∧ v₂ ∈ G.ends f).card = 4 := by
        have hdisj : Disjoint (Finset.univ.filter fun f : E => f ∉ π ∧ v₂ ∈ G.ends f)
            (π.filter fun f => v₂ ∈ G.ends f) := by
          rw [Finset.disjoint_left]; intro f h1 h2
          exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).1
        have hunion : (Finset.univ.filter fun f : E => f ∉ π ∧ v₂ ∈ G.ends f) ∪
            (π.filter fun f => v₂ ∈ G.ends f) = Finset.univ.filter fun f : E => v₂ ∈ G.ends f := by
          ext f; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        have h5 := hreg v₂; rw [G.degree_eq_card_filter v₂] at h5
        have h1' := hpi_card v₂
        have := Finset.card_union_of_disjoint hdisj
        rw [hunion] at this
        have h5' : (Finset.univ.filter fun f : E => v₂ ∈ G.ends f).card = 5 := by convert h5
        omega
      have hd1 : Disjoint E2_in E2_out := by
        rw [Finset.disjoint_left]; intro f h1 h2
        obtain ⟨a, b, hab, ha, _⟩ := (G.mem_cutEdges V₁ f).mp (Finset.mem_filter.mp h2).2.2.2.1
        exact (Finset.mem_filter.mp h1).2.2.2 a (hab ▸ Sym2.mem_mk_left a b) ha
      have hd2 : Disjoint (E2_in ∪ E2_out) E_par := by
        rw [Finset.disjoint_left]; intro f h1 h2
        have hfe := (Finset.mem_filter.mp h2).2.2
        rcases Finset.mem_union.mp h1 with h1' | h1'
        · exact (Finset.mem_filter.mp h1').2.2.2 v₁ (hfe ▸ Sym2.mem_mk_left v₁ v₂) hv₁
        · exact (Finset.mem_filter.mp h1').2.2.2.2 (hfe ▸ Sym2.mem_mk_left v₁ v₂)
      rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, ← hnp2]
      congr 1; ext f
      simp only [Finset.mem_union, E2_in, E2_out, E_par, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ((⟨hn, hv, _⟩ | ⟨hn, hv, _, _⟩) | ⟨hn, he⟩)
        · exact ⟨hn, hv⟩
        · exact ⟨hn, hv⟩
        · exact ⟨hn, he ▸ Sym2.mem_mk_right v₁ v₂⟩
      · rintro ⟨hn, hv⟩
        obtain ⟨w, hw⟩ := G.ends_eq_otherEnd_any hv
        by_cases hw1 : w = v₁
        · right; exact ⟨hn, by rw [hw, hw1, Sym2.eq_swap]⟩
        · by_cases hwV : w ∈ V₁
          · left; right; refine ⟨hn, hv, (G.mem_cutEdges V₁ f).mpr ⟨w, v₂, hw.trans Sym2.eq_swap, hwV, hv₂⟩, ?_⟩
            rw [hw, Sym2.mem_iff]; rintro (h | h); exact hv12 h; exact hw1 h.symm
          · left; left; refine ⟨hn, hv, fun x hx => ?_⟩
            rw [hw, Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption
    -- Relate `cutEdges V₁' \ π` to `cutEdges V₁ \ π`:
    have hcut_eq : G.cutEdges V₁' \ π = ((G.cutEdges V₁ \ π) \ (E1_out ∪ E2_out)) ∪ (E1_in ∪ E2_in) := by
      ext f
      simp only [Finset.mem_union, Finset.mem_sdiff, Multigraph.mem_cutEdges, E1_in, E2_in, E1_out, E2_out,
        Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hpi : f ∈ π
      · simp [hpi]
      simp only [hpi, not_false_eq_true, and_true, true_and]
      induction hf : G.ends f using Sym2.ind with
      | _ a b =>
        have hab_ne : a ≠ b := fun h => hloop f (hf ▸ h ▸ Sym2.mk_isDiag_iff.mpr rfl)
        have hcut_iff : ∀ S : Finset V, (∃ u w, s(a, b) = s(u, w) ∧ u ∈ S ∧ w ∉ S) ↔
            (a ∈ S ∧ b ∉ S) ∨ (b ∈ S ∧ a ∉ S) := fun S => by
          constructor
          · rintro ⟨u, w, heq, hu, hw⟩
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨hu, hw⟩
            · exact Or.inr ⟨hu, hw⟩
          · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
            · exact ⟨a, b, rfl, ha, hb⟩
            · exact ⟨b, a, Sym2.eq_swap, hb, ha⟩
        rw [hcut_iff V₁', hcut_iff V₁]
        simp only [hV₁'_mem, Sym2.mem_iff]
        have hstep : ∀ x y : V, x ≠ y →
            (((x = v₂ ∨ x ≠ v₁ ∧ x ∈ V₁) ∧ ¬(y = v₂ ∨ y ≠ v₁ ∧ y ∈ V₁) ∨
              (y = v₂ ∨ y ≠ v₁ ∧ y ∈ V₁) ∧ ¬(x = v₂ ∨ x ≠ v₁ ∧ x ∈ V₁)) ↔
             (((x ∈ V₁ ∧ y ∉ V₁ ∨ y ∈ V₁ ∧ x ∉ V₁) ∧
               ¬((v₁ = x ∨ v₁ = y) ∧ (x ∈ V₁ ∧ y ∉ V₁ ∨ y ∈ V₁ ∧ x ∉ V₁) ∧ ¬(v₂ = x ∨ v₂ = y) ∨
                 (v₂ = x ∨ v₂ = y) ∧ (x ∈ V₁ ∧ y ∉ V₁ ∨ y ∈ V₁ ∧ x ∉ V₁) ∧ ¬(v₁ = x ∨ v₁ = y))) ∨
              ((v₁ = x ∨ v₁ = y) ∧ ∀ w, w = x ∨ w = y → w ∈ V₁) ∨
              ((v₂ = x ∨ v₂ = y) ∧ ∀ w, w = x ∨ w = y → w ∉ V₁))) := by
          intro x y hxy
          have hsym_case : ∀ p q : V, p ≠ q → p = v₁ →
              (((p = v₂ ∨ p ≠ v₁ ∧ p ∈ V₁) ∧ ¬(q = v₂ ∨ q ≠ v₁ ∧ q ∈ V₁) ∨
                (q = v₂ ∨ q ≠ v₁ ∧ q ∈ V₁) ∧ ¬(p = v₂ ∨ p ≠ v₁ ∧ p ∈ V₁)) ↔
               (((p ∈ V₁ ∧ q ∉ V₁ ∨ q ∈ V₁ ∧ p ∉ V₁) ∧
                 ¬((v₁ = p ∨ v₁ = q) ∧ (p ∈ V₁ ∧ q ∉ V₁ ∨ q ∈ V₁ ∧ p ∉ V₁) ∧ ¬(v₂ = p ∨ v₂ = q) ∨
                   (v₂ = p ∨ v₂ = q) ∧ (p ∈ V₁ ∧ q ∉ V₁ ∨ q ∈ V₁ ∧ p ∉ V₁) ∧ ¬(v₁ = p ∨ v₁ = q))) ∨
                ((v₁ = p ∨ v₁ = q) ∧ ∀ w, w = p ∨ w = q → w ∈ V₁) ∨
                ((v₂ = p ∨ v₂ = q) ∧ ∀ w, w = p ∨ w = q → w ∉ V₁))) := by
            intro p q hpq hp1; subst hp1
            by_cases hq2 : q = v₂
            · subst hq2; simp [hv₁, hv₂, hv12, hv12.symm]
            · by_cases hqV : q ∈ V₁ <;> simp [hv₁, hv12, hv12.symm, hpq.symm, hq2, Ne.symm hq2, hqV]
          have hsym_case2 : ∀ p q : V, p ≠ q → p = v₂ → q ≠ v₁ →
              (((p = v₂ ∨ p ≠ v₁ ∧ p ∈ V₁) ∧ ¬(q = v₂ ∨ q ≠ v₁ ∧ q ∈ V₁) ∨
                (q = v₂ ∨ q ≠ v₁ ∧ q ∈ V₁) ∧ ¬(p = v₂ ∨ p ≠ v₁ ∧ p ∈ V₁)) ↔
               (((p ∈ V₁ ∧ q ∉ V₁ ∨ q ∈ V₁ ∧ p ∉ V₁) ∧
                 ¬((v₁ = p ∨ v₁ = q) ∧ (p ∈ V₁ ∧ q ∉ V₁ ∨ q ∈ V₁ ∧ p ∉ V₁) ∧ ¬(v₂ = p ∨ v₂ = q) ∨
                   (v₂ = p ∨ v₂ = q) ∧ (p ∈ V₁ ∧ q ∉ V₁ ∨ q ∈ V₁ ∧ p ∉ V₁) ∧ ¬(v₁ = p ∨ v₁ = q))) ∨
                ((v₁ = p ∨ v₁ = q) ∧ ∀ w, w = p ∨ w = q → w ∈ V₁) ∨
                ((v₂ = p ∨ v₂ = q) ∧ ∀ w, w = p ∨ w = q → w ∉ V₁))) := by
            intro p q hpq hp2 hq1; subst hp2
            by_cases hqV : q ∈ V₁ <;> simp [hv₂, hv12, hv12.symm, hpq.symm, hq1, Ne.symm hq1, hqV]
          by_cases hx1 : x = v₁
          · exact hsym_case x y hxy hx1
          · by_cases hy1 : y = v₁
            · have h := hsym_case y x hxy.symm hy1
              simpa [or_comm] using h
            · by_cases hx2 : x = v₂
              · exact hsym_case2 x y hxy hx2 hy1
              · by_cases hy2 : y = v₂
                · have h := hsym_case2 y x hxy.symm hy2 hx1
                  simpa [or_comm] using h
                · simp [hx1, hy1, hx2, hy2, Ne.symm hx1, Ne.symm hy1, Ne.symm hx2, Ne.symm hy2]
        exact hstep a b hab_ne
    have hd_in : Disjoint E1_in E2_in := by
      rw [Finset.disjoint_left]; intro f h1 h2
      exact (Finset.mem_filter.mp h2).2.2.2 v₁ (Finset.mem_filter.mp h1).2.2.1 hv₁
    have hd_out : Disjoint E1_out E2_out := by
      rw [Finset.disjoint_left]; intro f h1 h2
      exact (Finset.mem_filter.mp h1).2.2.2.2 (Finset.mem_filter.mp h2).2.2.1
    have hd_main : Disjoint ((G.cutEdges V₁ \ π) \ (E1_out ∪ E2_out)) (E1_in ∪ E2_in) := by
      rw [Finset.disjoint_left]; intro f h1 h2
      have hcut1 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).1
      obtain ⟨a, b, hab, ha, hb⟩ := (G.mem_cutEdges V₁ f).mp hcut1
      rcases Finset.mem_union.mp h2 with h2' | h2'
      · exact hb ((Finset.mem_filter.mp h2').2.2.2 b (hab ▸ Sym2.mem_mk_right a b))
      · exact (Finset.mem_filter.mp h2').2.2.2 a (hab ▸ Sym2.mem_mk_left a b) ha
    have hsub_out : E1_out ∪ E2_out ⊆ G.cutEdges V₁ \ π := by
      intro f hf
      rcases Finset.mem_union.mp hf with h | h
      · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp h).2.2.2.1, (Finset.mem_filter.mp h).2.1⟩
      · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp h).2.2.2.1, (Finset.mem_filter.mp h).2.1⟩
    have hcard_new : (G.cutEdges V₁' \ π).card =
        (G.cutEdges V₁ \ π).card - (E1_out.card + E2_out.card) + (E1_in.card + E2_in.card) := by
      rw [hcut_eq, Finset.card_union_of_disjoint hd_main, Finset.card_sdiff,
          Finset.inter_eq_left.mpr hsub_out,
          Finset.card_union_of_disjoint hd_out, Finset.card_union_of_disjoint hd_in]
    have hle_out : E1_out.card + E2_out.card ≤ (G.cutEdges V₁ \ π).card := by
      rw [← Finset.card_union_of_disjoint hd_out]; exact Finset.card_le_card hsub_out
    have h1_eq : E1_in.card = 2 := h1_2
    have h2_eq : E2_in.card = 2 := h2_2
    rcases hmax_le V₁' with hlt | ⟨heq, _⟩ <;> omega
  exact ⟨π, V₁, ⟨hπ, hdeg1, hdeg2, hsame_comp, hno_cross2⟩⟩

end Lemma4

section Lemma5Defs

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A non-marked bad odd cycle `C = [v₀, ..., v_{2t}]` in `G(F₃) ∩ G_i`
(`side = true` means `V(C) ⊆ V₁`; `side = false` means `V(C) ⊆ V₁ᶜ`). -/
structure BadOddCycle (G : Multigraph V E) (V₁ : Finset V) (π F₃ : Finset E) where
  side : Bool
  vs : List V
  es : List E
  vs_nodup : vs.Nodup
  es_nodup : es.Nodup
  len_ge : 3 ≤ vs.length
  len_odd : vs.length % 2 = 1
  len_eq : es.length = vs.length
  vs_side : ∀ v ∈ vs, (v ∈ V₁) ↔ (side = true)
  es_in_F3 : ∀ e ∈ es, e ∈ F₃
  es_not_pi : ∀ e ∈ es, e ∉ π
  ends_ok : ∀ (i : ℕ) (hi : i < vs.length),
    G.ends (es[i]'(by omega)) = s(vs[i], vs[(i + 1) % vs.length]'(Nat.mod_lt _ (by omega)))

/-- A non-marked bad path `P = (v₁, v₂, v₃, v₄)` in `G(F₃) ∩ G_i`, oriented per Kostochka's (9)
so that `deg_{F_{3-i}}(v₁) = deg_{F_i}(v₄) = 1`. -/
structure BadPath (G : Multigraph V E) (V₁ : Finset V) (π F₁ F₂ F₃ : Finset E) where
  side : Bool
  v₁ : V
  v₂ : V
  v₃ : V
  v₄ : V
  e₁₂ : E
  e₂₃ : E
  e₃₄ : E
  e₄₁ : E
  nodup : [v₁, v₂, v₃, v₄].Nodup
  edges_nodup : [e₁₂, e₂₃, e₃₄, e₄₁].Nodup
  v_side : ∀ v ∈ [v₁, v₂, v₃, v₄], (v ∈ V₁) ↔ (side = true)
  e₁₂_ends : G.ends e₁₂ = s(v₁, v₂)
  e₂₃_ends : G.ends e₂₃ = s(v₂, v₃)
  e₃₄_ends : G.ends e₃₄ = s(v₃, v₄)
  e₄₁_ends : G.ends e₄₁ = s(v₄, v₁)
  e₁₂_F3 : e₁₂ ∈ F₃
  e₂₃_F3 : e₂₃ ∈ F₃
  e₃₄_F3 : e₃₄ ∈ F₃
  e₄₁_pi : e₄₁ ∈ π
  deg_v1 : if side then G.subDegree F₁ v₁ = 2 ∧ G.subDegree F₂ v₁ = 1
           else G.subDegree F₁ v₁ = 1 ∧ G.subDegree F₂ v₁ = 2
  deg_v2 : G.subDegree F₁ v₂ = 1 ∧ G.subDegree F₂ v₂ = 1
  deg_v3 : G.subDegree F₁ v₃ = 1 ∧ G.subDegree F₂ v₃ = 1
  deg_v4 : if side then G.subDegree F₁ v₄ = 1 ∧ G.subDegree F₂ v₄ = 2
           else G.subDegree F₁ v₄ = 2 ∧ G.subDegree F₂ v₄ = 1

/-- A special `0`-bad `4`-cycle `C = (v₁, v₂, v₃, v₄)` in `G(F₃) ∩ G_i` for which there exist
`x, y ∉ V(C)` with `F_i ⊇ {(x, v₁), (x, v₃), (y, v₂), (y, v₄)}`. -/
structure SpecialFourCycle (G : Multigraph V E) (V₁ : Finset V) (π F₁ F₂ F₃ : Finset E) where
  side : Bool
  v₁ : V
  v₂ : V
  v₃ : V
  v₄ : V
  e₁₂ : E
  e₂₃ : E
  e₃₄ : E
  e₄₁ : E
  x : V
  y : V
  ex₁ : E
  ex₃ : E
  ey₂ : E
  ey₄ : E
  nodup : [v₁, v₂, v₃, v₄].Nodup
  edges_nodup : [e₁₂, e₂₃, e₃₄, e₄₁].Nodup
  v_side : ∀ v ∈ [v₁, v₂, v₃, v₄], (v ∈ V₁) ↔ (side = true)
  e₁₂_ends : G.ends e₁₂ = s(v₁, v₂)
  e₂₃_ends : G.ends e₂₃ = s(v₂, v₃)
  e₃₄_ends : G.ends e₃₄ = s(v₃, v₄)
  e₄₁_ends : G.ends e₄₁ = s(v₄, v₁)
  es_F3 : e₁₂ ∈ F₃ ∧ e₂₃ ∈ F₃ ∧ e₃₄ ∈ F₃ ∧ e₄₁ ∈ F₃
  es_not_pi : e₁₂ ∉ π ∧ e₂₃ ∉ π ∧ e₃₄ ∉ π ∧ e₄₁ ∉ π
  x_not_mem : x ∉ [v₁, v₂, v₃, v₄]
  y_not_mem : y ∉ [v₁, v₂, v₃, v₄]
  ex₁_ends : G.ends ex₁ = s(x, v₁)
  ex₃_ends : G.ends ex₃ = s(x, v₃)
  ey₂_ends : G.ends ey₂ = s(y, v₂)
  ey₄_ends : G.ends ey₄ = s(y, v₄)
  ext_in_Fi : if side then ex₁ ∈ F₁ ∧ ex₃ ∈ F₁ ∧ ey₂ ∈ F₁ ∧ ey₄ ∈ F₁
              else ex₁ ∈ F₂ ∧ ex₃ ∈ F₂ ∧ ey₂ ∈ F₂ ∧ ey₄ ∈ F₂

/-- Complete structured output of Kostochka's Lemma 5 for a `5`-regular loopless multigraph `G`. -/
structure Lemma5Decomp (G : Multigraph V E) (hloop : G.IsLoopless)
    (π : Finset E) (V₁ : Finset V) (F₁ F₂ F₃ : Finset E) where
  opt : G.OptimalCutMatching hloop π V₁
  disj12 : Disjoint F₁ F₂
  disj13 : Disjoint F₁ F₃
  disj23 : Disjoint F₂ F₃
  disj_pi : Disjoint π (F₁ ∪ F₂ ∪ F₃)
  cover : π ∪ F₁ ∪ F₂ ∪ F₃ = Finset.univ
  deg_le2 : ∀ v : V, G.subDegree F₁ v ≤ 2 ∧ G.subDegree F₂ v ≤ 2 ∧ G.subDegree F₃ v ≤ 2
  int_deg1_F1 : ∀ v ∈ V₁, ∀ e₁ ∈ F₁, ∀ e₂ ∈ F₁,
    v ∈ G.ends e₁ → (∀ w ∈ G.ends e₁, w ∈ V₁) →
    v ∈ G.ends e₂ → (∀ w ∈ G.ends e₂, w ∈ V₁) → e₁ = e₂
  int_deg1_F2 : ∀ v ∉ V₁, ∀ e₁ ∈ F₂, ∀ e₂ ∈ F₂,
    v ∈ G.ends e₁ → (∀ w ∈ G.ends e₁, w ∉ V₁) →
    v ∈ G.ends e₂ → (∀ w ∈ G.ends e₂, w ∉ V₁) → e₁ = e₂
  oddCycles : List (BadOddCycle G V₁ π F₃)
  badPaths : List (BadPath G V₁ π F₁ F₂ F₃)
  fourCycles : List (SpecialFourCycle G V₁ π F₁ F₂ F₃)
  oddCycles_nodup : oddCycles.Pairwise fun C₁ C₂ => ∀ v ∈ C₁.vs, v ∉ C₂.vs
  badPaths_nodup : badPaths.Pairwise fun P₁ P₂ => ∀ v ∈ [P₁.v₁, P₁.v₂, P₁.v₃, P₁.v₄], v ∉ [P₂.v₁, P₂.v₂, P₂.v₃, P₂.v₄]
  fourCycles_nodup : fourCycles.Pairwise fun Q₁ Q₂ => ∀ v ∈ [Q₁.v₁, Q₁.v₂, Q₁.v₃, Q₁.v₄], v ∉ [Q₂.v₁, Q₂.v₂, Q₂.v₃, Q₂.v₄]
  disj_odd_path : ∀ C ∈ oddCycles, ∀ P ∈ badPaths, ∀ v ∈ C.vs, v ∉ [P.v₁, P.v₂, P.v₃, P.v₄]
  disj_odd_four : ∀ C ∈ oddCycles, ∀ Q ∈ fourCycles, ∀ v ∈ C.vs, v ∉ [Q.v₁, Q.v₂, Q.v₃, Q.v₄]
  disj_path_four : ∀ P ∈ badPaths, ∀ Q ∈ fourCycles, ∀ v ∈ [P.v₁, P.v₂, P.v₃, P.v₄], v ∉ [Q.v₁, Q.v₂, Q.v₃, Q.v₄]
  F3_edges_cover : ∀ e : E, e ∈ F₃ ↔
    (∃ C ∈ oddCycles, e ∈ C.es) ∨
    (∃ P ∈ badPaths, e ∈ [P.e₁₂, P.e₂₃, P.e₃₄]) ∨
    (∃ Q ∈ fourCycles, e ∈ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁])
  oddCycle_deg1 : ∀ C ∈ oddCycles, ∀ v ∈ C.vs, G.subDegree F₁ v = 1 ∧ G.subDegree F₂ v = 1
  fourCycle_deg1 : ∀ Q ∈ fourCycles, ∀ v ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄], G.subDegree F₁ v = 1 ∧ G.subDegree F₂ v = 1
  /-- Lemma 5(6): for any `2`-bad `4`-cycle `(v₁, v₂, v₃, v₄)` with `(v₁, v₄), (v₂, v₃) ∈ π`
  such that `v₁` and `v₃` lie in the same component of `G \ π`, the edges `(v₁, v₂)` and `(v₃, v₄)`
  belong to different `F_i` (`i ∈ {1, 2}`). -/
  twoBad_diff : ∀ (v₁ v₂ v₃ v₄ : V) (m₁ m₂ e₁₂ e₃₄ : E),
    [v₁, v₂, v₃, v₄].Nodup →
    ((∀ v ∈ [v₁, v₂, v₃, v₄], v ∈ V₁) ∨ (∀ v ∈ [v₁, v₂, v₃, v₄], v ∉ V₁)) →
    m₁ ∈ π → m₂ ∈ π → e₁₂ ∉ π → e₃₄ ∉ π →
    G.ends m₁ = s(v₁, v₄) → G.ends m₂ = s(v₂, v₃) →
    G.ends e₁₂ = s(v₁, v₂) → G.ends e₃₄ = s(v₃, v₄) →
    ((G.restrictEdges (Finset.univ \ π)).toSimpleGraph (fun e => hloop e.1)).Reachable v₁ v₃ →
    (e₁₂ ∈ F₁ ∧ e₃₄ ∈ F₂) ∨ (e₁₂ ∈ F₂ ∧ e₃₄ ∈ F₁)
  /-- Lemma 5(7): for any `1`-bad `4`-cycle `(v₁, v₂, v₃, v₄)` in `G_i` with `(v₁, v₄) ∈ π`,
  if its path is NOT in `F₃` (i.e. it is marked), then `(v₁, v₂), (v₃, v₄) ∈ F_{3-i}` and `(v₂, v₃) ∈ F_i`. -/
  markedBadPath_edges : ∀ (side : Bool) (v₁ v₂ v₃ v₄ : V) (m e₁₂ e₂₃ e₃₄ : E),
    [v₁, v₂, v₃, v₄].Nodup →
    (∀ v ∈ [v₁, v₂, v₃, v₄], (v ∈ V₁) ↔ (side = true)) →
    m ∈ π → e₁₂ ∉ π → e₂₃ ∉ π → e₃₄ ∉ π →
    G.ends m = s(v₁, v₄) → G.ends e₁₂ = s(v₁, v₂) → G.ends e₂₃ = s(v₂, v₃) → G.ends e₃₄ = s(v₃, v₄) →
    e₁₂ ∉ F₃ →
    if side then e₁₂ ∈ F₂ ∧ e₃₄ ∈ F₂ ∧ e₂₃ ∈ F₁
    else e₁₂ ∈ F₁ ∧ e₃₄ ∈ F₁ ∧ e₂₃ ∈ F₂
  /-- Lemma 5(3) reverse: any `0`-bad `4`-cycle in `G_i` NOT placed in `F₃` has NO `x, y ∉ V(C)`
  with `F_i ⊇ {(x, v₁), (x, v₃), (y, v₂), (y, v₄)}`. -/
  zeroBad_not_special : ∀ (side : Bool) (v₁ v₂ v₃ v₄ : V) (e₁₂ e₂₃ e₃₄ e₄₁ : E),
    [v₁, v₂, v₃, v₄].Nodup →
    (∀ v ∈ [v₁, v₂, v₃, v₄], (v ∈ V₁) ↔ (side = true)) →
    e₁₂ ∉ π → e₂₃ ∉ π → e₃₄ ∉ π → e₄₁ ∉ π →
    G.ends e₁₂ = s(v₁, v₂) → G.ends e₂₃ = s(v₂, v₃) → G.ends e₃₄ = s(v₃, v₄) → G.ends e₄₁ = s(v₄, v₁) →
    e₁₂ ∉ F₃ →
    ¬ ∃ (x y : V) (ex₁ ex₃ ey₂ ey₄ : E),
      x ∉ [v₁, v₂, v₃, v₄] ∧ y ∉ [v₁, v₂, v₃, v₄] ∧
      G.ends ex₁ = s(x, v₁) ∧ G.ends ex₃ = s(x, v₃) ∧
      G.ends ey₂ = s(y, v₂) ∧ G.ends ey₄ = s(y, v₄) ∧
      (if side then ex₁ ∈ F₁ ∧ ex₃ ∈ F₁ ∧ ey₂ ∈ F₁ ∧ ey₄ ∈ F₁
       else ex₁ ∈ F₂ ∧ ex₃ ∈ F₂ ∧ ey₂ ∈ F₂ ∧ ey₄ ∈ F₂)

end Lemma5Defs

section Deg2Classification

variable {W F : Type*} [Fintype W] [Fintype F] [DecidableEq W] [DecidableEq F]

/-- Structural classification of a connected finite loopless multigraph with `Δ ≤ 2`. -/
private inductive Deg2CompKind (W F : Type*)
  | iso (v : W)
  | twoCyc (u v : W) (e₁ e₂ : F)
  | path (vs : List W) (es : List F)
  | evenCyc (vs : List W) (es : List F)
  | oddCyc (vs : List W) (es : List F)

/-- Invariant satisfied by a `Deg2CompKind` witness on a multigraph `H`. -/
private def IsDeg2Comp (H : Multigraph W F) : Deg2CompKind W F → Prop
  | .iso v => (∀ w : W, w = v) ∧ IsEmpty F
  | .twoCyc u v e₁ e₂ =>
      u ≠ v ∧ e₁ ≠ e₂ ∧ H.ends e₁ = s(u, v) ∧ H.ends e₂ = s(u, v) ∧
      (∀ w : W, w = u ∨ w = v) ∧ (∀ f : F, f = e₁ ∨ f = e₂)
  | .path vs es =>
      2 ≤ vs.length ∧ es.length + 1 = vs.length ∧ vs.Nodup ∧ es.Nodup ∧
      (∀ w : W, w ∈ vs) ∧ (∀ f : F, f ∈ es) ∧
      (∀ (i : ℕ) (hi : i < es.length) (h1 : i < vs.length) (h2 : i + 1 < vs.length),
        H.ends es[i] = s(vs[i], vs[i + 1]))
  | .evenCyc vs es =>
      4 ≤ vs.length ∧ vs.length % 2 = 0 ∧ es.length = vs.length ∧ vs.Nodup ∧ es.Nodup ∧
      (∀ w : W, w ∈ vs) ∧ (∀ f : F, f ∈ es) ∧
      (∀ (i : ℕ) (hi : i < vs.length) (hie : i < es.length),
        H.ends es[i] = s(vs[i], vs[(i + 1) % vs.length]'(Nat.mod_lt _ (by omega))))
  | .oddCyc vs es =>
      3 ≤ vs.length ∧ vs.length % 2 = 1 ∧ es.length = vs.length ∧ vs.Nodup ∧ es.Nodup ∧
      (∀ w : W, w ∈ vs) ∧ (∀ f : F, f ∈ es) ∧
      (∀ (i : ℕ) (hi : i < vs.length) (hie : i < es.length),
        H.ends es[i] = s(vs[i], vs[(i + 1) % vs.length]'(Nat.mod_lt _ (by omega))))

/-- Every connected finite loopless multigraph with maximum degree at most `2` is either an
isolated vertex, a `2`-cycle, a simple path (`≥ 2` vertices), an even cycle (`≥ 4`), or an odd cycle (`≥ 3`). -/
private lemma exists_deg2_comp_classification (H : Multigraph W F) (hloop : H.IsLoopless)
    (hΔ2 : H.MaxDegreeLE 2) (hconn : (H.toSimpleGraph hloop).Connected) :
    ∃ k : Deg2CompKind W F, IsDeg2Comp H k := by
  classical
  let Hs := H.toSimpleGraph hloop
  by_cases h1 : Fintype.card W ≤ 1
  · obtain ⟨v₀⟩ := hconn.nonempty
    refine ⟨.iso v₀, fun w => Fintype.card_le_one_iff.mp h1 w v₀, ⟨fun f => ?_⟩⟩
    induction hf : H.ends f using Sym2.ind with
    | _ a b =>
      exact hloop f (by rw [hf, Fintype.card_le_one_iff.mp h1 a b]; exact Sym2.mk_isDiag_iff.mpr rfl)
  · by_cases h2 : Fintype.card W = 2
    · obtain ⟨u, v, huv, huniv⟩ := Finset.card_eq_two.mp (show (Finset.univ : Finset W).card = 2 by rwa [Finset.card_univ])
      have hall : ∀ w : W, w = u ∨ w = v := fun w => by
        have : w ∈ ({u, v} : Finset W) := huniv ▸ Finset.mem_univ w
        simpa using this
      have hadj : Hs.Adj u v := by
        obtain ⟨p⟩ := hconn u v
        cases p with
        | nil => exact absurd rfl huv
        | @cons _ w _ huw _ =>
          have hwu : w ≠ u := (Hs.ne_of_adj huw).symm
          have hwv : w = v := by
            rcases hall w with rfl | rfl
            · exact absurd rfl hwu
            · rfl
          exact hwv ▸ huw
      obtain ⟨e₁, he₁⟩ := hadj
      have halle : ∀ f : F, H.ends f = s(u, v) := by
        intro f
        induction hf : H.ends f using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := fun h => hloop f (by rw [hf, h]; exact Sym2.mk_isDiag_iff.mpr rfl)
          rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
          · exact absurd rfl hab
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hab
      by_cases h2e : ∃ e₂ : F, e₂ ≠ e₁
      · obtain ⟨e₂, he₂_ne⟩ := h2e
        refine ⟨.twoCyc u v e₁ e₂, huv, he₂_ne.symm, he₁, halle e₂, hall, fun f => ?_⟩
        by_contra hnot; push Not at hnot
        have hsub : ({e₁, e₂, f} : Finset F) ⊆ Finset.univ.filter fun e => u ∈ H.ends e := by
          intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl <;>
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (halle _).symm ▸ Sym2.mem_mk_left u v⟩
        have h3 : ({e₁, e₂, f} : Finset F).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [he₂_ne.symm, Ne.symm hnot.1]),
              Finset.card_pair (Ne.symm hnot.2)]
        have hdeg : H.degree u ≤ 2 := hΔ2 u
        rw [H.degree_eq_card_filter u] at hdeg
        have hle := Finset.card_le_card hsub
        omega
      · push Not at h2e
        refine ⟨.path [u, v] [e₁], by simp, by simp, by simp [huv], by simp,
          fun w => by simp [hall w], fun f => by simp [h2e f], fun i hi _ _ => ?_⟩
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simpa using he₁
    · -- `Fintype.card W ≥ 3`: first show `H` has NO parallel edges!
      have hcard3 : 3 ≤ Fintype.card W := by omega
      have hno_par : ∀ e₁ e₂ : F, e₁ ≠ e₂ → H.ends e₁ ≠ H.ends e₂ := by
        intro e₁ e₂ hne heq
        induction h1' : H.ends e₁ using Sym2.ind with
        | _ u v =>
          have h2' : H.ends e₂ = s(u, v) := heq.symm.trans h1'
          have huv : u ≠ v := fun h => hloop e₁ (by rw [h1', h]; exact Sym2.mk_isDiag_iff.mpr rfl)
          have hpair_inc : ∀ x : W, x = u ∨ x = v → ∀ f : F, x ∈ H.ends f → f = e₁ ∨ f = e₂ := by
            intro x hx f hxf
            by_contra hnot; push Not at hnot
            have hmem1 : x ∈ H.ends e₁ := by rw [h1', Sym2.mem_iff]; exact hx
            have hmem2 : x ∈ H.ends e₂ := by rw [h2', Sym2.mem_iff]; exact hx
            have hsub : ({e₁, e₂, f} : Finset F) ⊆ Finset.univ.filter fun e => x ∈ H.ends e := by
              intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
            have h3 : ({e₁, e₂, f} : Finset F).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hne, Ne.symm hnot.1]),
                  Finset.card_pair (Ne.symm hnot.2)]
            have hdeg : H.degree x ≤ 2 := hΔ2 x
            rw [H.degree_eq_card_filter x] at hdeg
            have hle := Finset.card_le_card hsub
            omega
          have hclosed : ∀ a b : W, Hs.Adj a b → (a = u ∨ a = v) → (b = u ∨ b = v) := by
            intro a b ⟨f, hf⟩ ha
            rcases hpair_inc a ha f (hf ▸ Sym2.mem_mk_left a b) with rfl | rfl
            · have hb : b ∈ s(u, v) := h1' ▸ (hf ▸ Sym2.mem_mk_right a b)
              exact Sym2.mem_iff.mp hb
            · have hb : b ∈ s(u, v) := h2' ▸ (hf ▸ Sym2.mem_mk_right a b)
              exact Sym2.mem_iff.mp hb
          have hall_uv : ∀ w : W, w = u ∨ w = v := by
            intro w
            obtain ⟨p⟩ := hconn u w
            have hwalk : ∀ {a b : W} (q : Hs.Walk a b), (a = u ∨ a = v) → (b = u ∨ b = v) := by
              intro a b q
              induction q with
              | nil => exact id
              | @cons a b _ hab _ ih => intro ha; exact ih (hclosed a b hab ha)
            exact hwalk p (Or.inl rfl)
          have hle2 : Fintype.card W ≤ 2 := by
            have hsub : (Finset.univ : Finset W) ⊆ {u, v} := fun w _ => by
              simp only [Finset.mem_insert, Finset.mem_singleton]; exact hall_uv w
            exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
          omega
      have hHs_deg : ∀ w : W, Hs.degree w ≤ 2 := fun w =>
        (H.toSimpleGraph_degree_le hloop w).trans (hΔ2 w)
      rcases TotalColoring.connected_maxDegree_le_two_structure Hs hconn hHs_deg with hle1 | ⟨m, hm2, p, hpath⟩ | ⟨m, hm3, p, hcyc⟩
      · omega
      · -- Simple path on `m = card W ≥ 3` vertices!
        have hm_eq : m = Fintype.card W := by
          have := Fintype.card_congr p; simpa using this
        let vs : List W := List.ofFn p
        have hvs_len : vs.length = m := List.length_ofFn
        have hvs_nodup : vs.Nodup := List.nodup_ofFn.mpr p.injective
        have hex_e : ∀ i : Fin (m - 1), ∃ e : F, H.ends e = s(p ⟨i.val, by omega⟩, p ⟨i.val + 1, by omega⟩) := fun i =>
          (hpath ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩).mpr (Or.inl rfl)
        let eFn (i : Fin (m - 1)) : F := (hex_e i).choose
        have heFn_ends : ∀ i : Fin (m - 1), H.ends (eFn i) = s(p ⟨i.val, by omega⟩, p ⟨i.val + 1, by omega⟩) :=
          fun i => (hex_e i).choose_spec
        let es : List F := List.ofFn eFn
        have hes_len : es.length = m - 1 := List.length_ofFn
        have heFn_inj : Function.Injective eFn := by
          intro i j hij
          have hsym := (heFn_ends i).symm.trans (hij ▸ heFn_ends j)
          rcases Sym2.eq_iff.mp hsym with ⟨h1', _⟩ | ⟨h1', h2'⟩
          · exact Fin.ext (by have := congrArg Fin.val (p.injective h1'); dsimp at this; omega)
          · have ha := congrArg Fin.val (p.injective h1')
            have hb := congrArg Fin.val (p.injective h2')
            dsimp at ha hb; omega
        refine ⟨.path vs es, by omega, by omega, hvs_nodup, List.nodup_ofFn.mpr heFn_inj,
          fun w => List.mem_ofFn.mpr ⟨p.symm w, p.apply_symm_apply w⟩, fun f => ?_, fun i hi _ _ => ?_⟩
        · induction hf : H.ends f using Sym2.ind with
          | _ a b =>
            have hadj : Hs.Adj (p (p.symm a)) (p (p.symm b)) := by
              rw [p.apply_symm_apply, p.apply_symm_apply]; exact ⟨f, hf⟩
            rcases (hpath (p.symm a) (p.symm b)).mp hadj with hstep | hstep
            · let idx : Fin (m - 1) := ⟨(p.symm a).val, by have := (p.symm b).isLt; omega⟩
              have hsame : H.ends (eFn idx) = H.ends f := by
                rw [heFn_ends idx, hf]
                have h1' : (⟨idx.val, by omega⟩ : Fin m) = p.symm a := Fin.ext rfl
                have h2' : (⟨idx.val + 1, by omega⟩ : Fin m) = p.symm b := Fin.ext hstep
                rw [h1', h2', p.apply_symm_apply, p.apply_symm_apply]
              have hfeq : f = eFn idx := by
                by_contra hne; exact hno_par _ _ hne hsame.symm
              exact hfeq ▸ List.mem_ofFn.mpr ⟨idx, rfl⟩
            · let idx : Fin (m - 1) := ⟨(p.symm b).val, by have := (p.symm a).isLt; omega⟩
              have hsame : H.ends (eFn idx) = H.ends f := by
                rw [heFn_ends idx, hf, Sym2.eq_swap]
                have h1' : (⟨idx.val, by omega⟩ : Fin m) = p.symm b := Fin.ext rfl
                have h2' : (⟨idx.val + 1, by omega⟩ : Fin m) = p.symm a := Fin.ext hstep
                rw [h1', h2', p.apply_symm_apply, p.apply_symm_apply]
              have hfeq : f = eFn idx := by
                by_contra hne; exact hno_par _ _ hne hsame.symm
              exact hfeq ▸ List.mem_ofFn.mpr ⟨idx, rfl⟩
        · simp only [es, vs, List.getElem_ofFn]
          exact heFn_ends ⟨i, by omega⟩
      · -- Cycle on `m = card W ≥ 3` vertices!
        have hm_eq : m = Fintype.card W := by
          have := Fintype.card_congr p; simpa using this
        let vs : List W := List.ofFn p
        have hvs_len : vs.length = m := List.length_ofFn
        have hvs_nodup : vs.Nodup := List.nodup_ofFn.mpr p.injective
        have hex_e : ∀ i : Fin m, ∃ e : F, H.ends e = s(p i, p ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := fun i =>
          (hcyc i ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩).mpr (Or.inl rfl)
        let eFn (i : Fin m) : F := (hex_e i).choose
        have heFn_ends : ∀ i : Fin m, H.ends (eFn i) = s(p i, p ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) :=
          fun i => (hex_e i).choose_spec
        let es : List F := List.ofFn eFn
        have hes_len : es.length = m := List.length_ofFn
        have heFn_inj : Function.Injective eFn := by
          intro i j hij
          have hsym := (heFn_ends i).symm.trans (hij ▸ heFn_ends j)
          rcases Sym2.eq_iff.mp hsym with ⟨h1', _⟩ | ⟨h1', h2'⟩
          · exact p.injective h1'
          · exfalso
            have ha := congrArg Fin.val (p.injective h1')
            have hb := congrArg Fin.val (p.injective h2')
            dsimp at ha hb
            have hi := i.isLt; have hj := j.isLt
            by_cases h1 : i.val + 1 < m <;> by_cases h2 : j.val + 1 < m
            · rw [Nat.mod_eq_of_lt h1] at hb; rw [Nat.mod_eq_of_lt h2] at ha; omega
            · have : j.val + 1 = m := by omega
              rw [this, Nat.mod_self] at ha; rw [Nat.mod_eq_of_lt h1] at hb; omega
            · have : i.val + 1 = m := by omega
              rw [this, Nat.mod_self] at hb; rw [Nat.mod_eq_of_lt h2] at ha; omega
            · have hi1 : i.val + 1 = m := by omega
              have hj1 : j.val + 1 = m := by omega
              rw [hi1, Nat.mod_self] at hb; rw [hj1, Nat.mod_self] at ha; omega
        have hall_e : ∀ f : F, f ∈ es := by
          intro f
          induction hf : H.ends f using Sym2.ind with
          | _ a b =>
            have hadj : Hs.Adj (p (p.symm a)) (p (p.symm b)) := by
              rw [p.apply_symm_apply, p.apply_symm_apply]; exact ⟨f, hf⟩
            rcases (hcyc (p.symm a) (p.symm b)).mp hadj with hstep | hstep
            · have hsame : H.ends (eFn (p.symm a)) = H.ends f := by
                rw [heFn_ends (p.symm a), hf]
                have h2' : (⟨((p.symm a).val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = p.symm b := Fin.ext hstep
                rw [h2', p.apply_symm_apply, p.apply_symm_apply]
              have hfeq : f = eFn (p.symm a) := by
                by_contra hne; exact hno_par _ _ hne hsame.symm
              exact hfeq ▸ List.mem_ofFn.mpr ⟨p.symm a, rfl⟩
            · have hsame : H.ends (eFn (p.symm b)) = H.ends f := by
                rw [heFn_ends (p.symm b), hf, Sym2.eq_swap]
                have h2' : (⟨((p.symm b).val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = p.symm a := Fin.ext hstep
                rw [h2', p.apply_symm_apply, p.apply_symm_apply]
              have hfeq : f = eFn (p.symm b) := by
                by_contra hne; exact hno_par _ _ hne hsame.symm
              exact hfeq ▸ List.mem_ofFn.mpr ⟨p.symm b, rfl⟩
        have hends_ok : ∀ (i : ℕ) (hi : i < vs.length) (hie : i < es.length),
            H.ends es[i] = s(vs[i], vs[(i + 1) % vs.length]'(Nat.mod_lt _ (by omega))) := by
          intro i hi _
          simp only [es, vs, List.getElem_ofFn, hvs_len]
          exact heFn_ends ⟨i, by omega⟩
        by_cases heven : m % 2 = 0
        · exact ⟨.evenCyc vs es, by omega, by omega, by omega, hvs_nodup, List.nodup_ofFn.mpr heFn_inj,
            fun w => List.mem_ofFn.mpr ⟨p.symm w, p.apply_symm_apply w⟩, hall_e, hends_ok⟩
        · exact ⟨.oddCyc vs es, by omega, by omega, by omega, hvs_nodup, List.nodup_ofFn.mpr heFn_inj,
            fun w => List.mem_ofFn.mpr ⟨p.symm w, p.apply_symm_apply w⟩, hall_e, hends_ok⟩

end Deg2Classification

section SingleComponentDecomp

universe u_v u_e

variable {V : Type u_v} {E : Type u_e} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Vertices listed in a `Deg2CompKind`. -/
private def Deg2CompKind.verts : Deg2CompKind V E → List V
  | .iso v => [v]
  | .twoCyc u v _ _ => [u, v]
  | .path vs _ => vs
  | .evenCyc vs _ => vs
  | .oddCyc vs _ => vs

/-- Edges listed in a `Deg2CompKind`. -/
private def Deg2CompKind.edges : Deg2CompKind V E → List E
  | .iso _ => []
  | .twoCyc _ _ e₁ e₂ => [e₁, e₂]
  | .path _ es => es
  | .evenCyc _ es => es
  | .oddCyc _ es => es

/-- Invariant for a lifted `Deg2CompKind V E` on a vertex subset `K : Finset V` and edge subset `EK : Finset E`. -/
private def IsLiftedDeg2Comp (G : Multigraph V E) (K : Finset V) (EK : Finset E) :
    Deg2CompKind V E → Prop
  | .iso v => K = {v} ∧ EK = ∅
  | .twoCyc u v e₁ e₂ =>
      u ≠ v ∧ e₁ ≠ e₂ ∧ G.ends e₁ = s(u, v) ∧ G.ends e₂ = s(u, v) ∧
      K = {u, v} ∧ EK = {e₁, e₂}
  | .path vs es =>
      2 ≤ vs.length ∧ es.length + 1 = vs.length ∧ vs.Nodup ∧ es.Nodup ∧
      (∀ w, w ∈ K ↔ w ∈ vs) ∧ (∀ f, f ∈ EK ↔ f ∈ es) ∧
      (∀ (i : ℕ) (hi : i < es.length) (h1 : i < vs.length) (h2 : i + 1 < vs.length),
        G.ends es[i] = s(vs[i], vs[i + 1]))
  | .evenCyc vs es =>
      4 ≤ vs.length ∧ vs.length % 2 = 0 ∧ es.length = vs.length ∧ vs.Nodup ∧ es.Nodup ∧
      (∀ w, w ∈ K ↔ w ∈ vs) ∧ (∀ f, f ∈ EK ↔ f ∈ es) ∧
      (∀ (i : ℕ) (hi : i < vs.length) (hie : i < es.length),
        G.ends es[i] = s(vs[i], vs[(i + 1) % vs.length]'(Nat.mod_lt _ (by omega))))
  | .oddCyc vs es =>
      3 ≤ vs.length ∧ vs.length % 2 = 1 ∧ es.length = vs.length ∧ vs.Nodup ∧ es.Nodup ∧
      (∀ w, w ∈ K ↔ w ∈ vs) ∧ (∀ f, f ∈ EK ↔ f ∈ es) ∧
      (∀ (i : ℕ) (hi : i < vs.length) (hie : i < es.length),
        G.ends es[i] = s(vs[i], vs[(i + 1) % vs.length]'(Nat.mod_lt _ (by omega))))

omit [Fintype V] [Fintype E] in
/-- Exact degree of any `w ∈ K` inside `EK` for a lifted `Deg2CompKind`. -/
private lemma lifted_comp_deg (G : Multigraph V E)
    {K : Finset V} {EK : Finset E} {k : Deg2CompKind V E} (hk : IsLiftedDeg2Comp G K EK k) :
    match k with
    | .iso v => (EK.filter fun e => v ∈ G.ends e).card = 0
    | .twoCyc _ _ _ _ => ∀ w ∈ K, (EK.filter fun e => w ∈ G.ends e).card = 2
    | .path vs _ =>
        ∀ (i : ℕ) (hi : i < vs.length),
          (EK.filter fun e => vs[i] ∈ G.ends e).card =
            if i = 0 ∨ i + 1 = vs.length then 1 else 2
    | .evenCyc _ _ => ∀ w ∈ K, (EK.filter fun e => w ∈ G.ends e).card = 2
    | .oddCyc _ _ => ∀ w ∈ K, (EK.filter fun e => w ∈ G.ends e).card = 2 := by
  classical
  cases k with
  | iso v =>
    rcases hk with ⟨_, rfl⟩; simp
  | twoCyc u v e₁ e₂ =>
    rcases hk with ⟨huv, hne, h1, h2, rfl, rfl⟩
    intro w hw
    have hflt : ({e₁, e₂} : Finset E).filter (fun e => w ∈ G.ends e) = {e₁, e₂} := by
      ext f; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      constructor
      · exact And.left
      · intro hf; refine ⟨hf, ?_⟩
        rcases hf with rfl | rfl <;> rcases hw with rfl | rfl <;>
          simp [h1, h2, Sym2.mem_iff]
    rw [hflt, Finset.card_pair hne]
  | path vs es =>
    rcases hk with ⟨hlen2, helen, hvn, hen, _, hEK, hends⟩
    intro i hi
    have hmem_idx : ∀ (j : ℕ) (hj : j < es.length),
        vs[i] ∈ G.ends es[j] ↔ j = i ∨ j + 1 = i := by
      intro j hj
      rw [hends j hj (by omega) (by omega), Sym2.mem_iff]
      constructor
      · rintro (h | h)
        · left; have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hvn
            (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, by omega⟩) h); dsimp at this; omega
        · right; have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hvn
            (a₁ := ⟨i, hi⟩) (a₂ := ⟨j + 1, by omega⟩) h); dsimp at this; omega
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
    by_cases hi0 : i = 0
    · subst hi0
      have hflt : EK.filter (fun e => vs[0] ∈ G.ends e) = {es[0]'(by omega)} := by
        ext f; simp only [Finset.mem_filter, Finset.mem_singleton, hEK]
        constructor
        · rintro ⟨hf, hv⟩
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
          have h0 : j = 0 := by have := (hmem_idx j hj).mp hv; omega
          subst h0; rfl
        · rintro rfl
          exact ⟨List.getElem_mem _, (hmem_idx 0 (by omega)).mpr (Or.inl rfl)⟩
      rw [hflt, Finset.card_singleton]; simp
    · by_cases hilast : i + 1 = vs.length
      · have hflt : EK.filter (fun e => vs[i] ∈ G.ends e) = {es[i - 1]'(by omega)} := by
          ext f; simp only [Finset.mem_filter, Finset.mem_singleton, hEK]
          constructor
          · rintro ⟨hf, hv⟩
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
            have h0 : j = i - 1 := by have := (hmem_idx j hj).mp hv; omega
            subst h0; rfl
          · rintro rfl
            exact ⟨List.getElem_mem _, (hmem_idx (i - 1) (by omega)).mpr (Or.inr (by omega))⟩
        rw [hflt, Finset.card_singleton]; simp [hilast]
      · have hne : es[i - 1]'(by omega) ≠ es[i]'(by omega) := fun h => by
          have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hen
            (a₁ := ⟨i - 1, by omega⟩) (a₂ := ⟨i, by omega⟩) h); dsimp at this; omega
        have hflt : EK.filter (fun e => vs[i] ∈ G.ends e) = {es[i - 1]'(by omega), es[i]'(by omega)} := by
          ext f; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hEK]
          constructor
          · rintro ⟨hf, hv⟩
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
            rcases (hmem_idx j hj).mp hv with rfl | h1
            · exact Or.inr rfl
            · have : j = i - 1 := by omega
              subst this; exact Or.inl rfl
          · rintro (rfl | rfl)
            · exact ⟨List.getElem_mem _, (hmem_idx (i - 1) (by omega)).mpr (Or.inr (by omega))⟩
            · exact ⟨List.getElem_mem _, (hmem_idx i (by omega)).mpr (Or.inl rfl)⟩
        rw [hflt, Finset.card_pair hne]; simp [hi0, hilast]
  | evenCyc vs es =>
    rcases hk with ⟨hlen4, _, helen, hvn, hen, hK, hEK, hends⟩
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hK w).mp hw)
    have hmem_idx : ∀ (j : ℕ) (hj : j < es.length),
        vs[i] ∈ G.ends es[j] ↔ j = i ∨ (j + 1) % vs.length = i := by
      intro j hj
      rw [hends j (by omega) hj, Sym2.mem_iff]
      constructor
      · rintro (h | h)
        · left; have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hvn
            (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, by omega⟩) h); dsimp at this; omega
        · right; have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hvn
            (a₁ := ⟨i, hi⟩) (a₂ := ⟨(j + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) h); dsimp at this; omega
      · rintro (rfl | h)
        · exact Or.inl rfl
        · right; simp [h]
    let pIdx := (i + vs.length - 1) % vs.length
    have hpIdx_lt : pIdx < es.length := by have := Nat.mod_lt (i + vs.length - 1) (by omega : 0 < vs.length); omega
    have hpIdx_step : (pIdx + 1) % vs.length = i := by
      dsimp only [pIdx]
      rw [Nat.mod_add_mod]
      have h1 : i + vs.length - 1 + 1 = i + vs.length := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have hpIdx_ne : pIdx ≠ i := by
      intro h; dsimp only [pIdx] at h
      by_cases hi0 : i = 0
      · subst hi0; rw [zero_add, Nat.mod_eq_of_lt (by omega : vs.length - 1 < vs.length)] at h; omega
      · have h1 : i + vs.length - 1 = (i - 1) + vs.length := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i - 1 < vs.length)] at h; omega
    have hne : es[pIdx]'hpIdx_lt ≠ es[i]'(by omega) := fun h => by
      have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hen
        (a₁ := ⟨pIdx, hpIdx_lt⟩) (a₂ := ⟨i, by omega⟩) h); dsimp at this; omega
    have hflt : EK.filter (fun e => vs[i] ∈ G.ends e) = {es[pIdx]'hpIdx_lt, es[i]'(by omega)} := by
      ext f; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hEK]
      constructor
      · rintro ⟨hf, hv⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
        rcases (hmem_idx j hj).mp hv with rfl | h1
        · exact Or.inr rfl
        · have hj_eq : j = pIdx := by
            dsimp only [pIdx]
            by_cases hlt : j + 1 < vs.length
            · rw [Nat.mod_eq_of_lt hlt] at h1
              have h2 : i + vs.length - 1 = j + vs.length := by omega
              rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · have hj1 : j + 1 = vs.length := by omega
              rw [hj1, Nat.mod_self] at h1
              rw [← h1, zero_add, Nat.mod_eq_of_lt (by omega : vs.length - 1 < vs.length)]; omega
          subst hj_eq; exact Or.inl rfl
      · rintro (rfl | rfl)
        · exact ⟨List.getElem_mem _, (hmem_idx pIdx hpIdx_lt).mpr (Or.inr hpIdx_step)⟩
        · exact ⟨List.getElem_mem _, (hmem_idx i (by omega)).mpr (Or.inl rfl)⟩
    rw [hflt, Finset.card_pair hne]
  | oddCyc vs es =>
    rcases hk with ⟨hlen3, _, helen, hvn, hen, hK, hEK, hends⟩
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hK w).mp hw)
    have hmem_idx : ∀ (j : ℕ) (hj : j < es.length),
        vs[i] ∈ G.ends es[j] ↔ j = i ∨ (j + 1) % vs.length = i := by
      intro j hj
      rw [hends j (by omega) hj, Sym2.mem_iff]
      constructor
      · rintro (h | h)
        · left; have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hvn
            (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, by omega⟩) h); dsimp at this; omega
        · right; have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hvn
            (a₁ := ⟨i, hi⟩) (a₂ := ⟨(j + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) h); dsimp at this; omega
      · rintro (rfl | h)
        · exact Or.inl rfl
        · right; simp [h]
    let pIdx := (i + vs.length - 1) % vs.length
    have hpIdx_lt : pIdx < es.length := by have := Nat.mod_lt (i + vs.length - 1) (by omega : 0 < vs.length); omega
    have hpIdx_step : (pIdx + 1) % vs.length = i := by
      dsimp only [pIdx]
      rw [Nat.mod_add_mod]
      have h1 : i + vs.length - 1 + 1 = i + vs.length := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have hpIdx_ne : pIdx ≠ i := by
      intro h; dsimp only [pIdx] at h
      by_cases hi0 : i = 0
      · subst hi0; rw [zero_add, Nat.mod_eq_of_lt (by omega : vs.length - 1 < vs.length)] at h; omega
      · have h1 : i + vs.length - 1 = (i - 1) + vs.length := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i - 1 < vs.length)] at h; omega
    have hne : es[pIdx]'hpIdx_lt ≠ es[i]'(by omega) := fun h => by
      have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hen
        (a₁ := ⟨pIdx, hpIdx_lt⟩) (a₂ := ⟨i, by omega⟩) h); dsimp at this; omega
    have hflt : EK.filter (fun e => vs[i] ∈ G.ends e) = {es[pIdx]'hpIdx_lt, es[i]'(by omega)} := by
      ext f; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hEK]
      constructor
      · rintro ⟨hf, hv⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
        rcases (hmem_idx j hj).mp hv with rfl | h1
        · exact Or.inr rfl
        · have hj_eq : j = pIdx := by
            dsimp only [pIdx]
            by_cases hlt : j + 1 < vs.length
            · rw [Nat.mod_eq_of_lt hlt] at h1
              have h2 : i + vs.length - 1 = j + vs.length := by omega
              rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · have hj1 : j + 1 = vs.length := by omega
              rw [hj1, Nat.mod_self] at h1
              rw [← h1, zero_add, Nat.mod_eq_of_lt (by omega : vs.length - 1 < vs.length)]; omega
          subst hj_eq; exact Or.inl rfl
      · rintro (rfl | rfl)
        · exact ⟨List.getElem_mem _, (hmem_idx pIdx hpIdx_lt).mpr (Or.inr hpIdx_step)⟩
        · exact ⟨List.getElem_mem _, (hmem_idx i (by omega)).mpr (Or.inl rfl)⟩
    rw [hflt, Finset.card_pair hne]

/-- Packaged component decomposition of `H⁺ = (G \ π)[S] ∩ (G₁ ∪ G₂)` on a single connected
component `S` of `G \ π`. -/
private structure HPlusPartition (G : Multigraph V E) (hloop : G.IsLoopless)
    (π : Finset E) (V₁ : Finset V) (S : Finset V) where
  E_H : Finset E
  H_minus : Finset E
  H_plus : Finset E
  Comp : Type u_v
  compFin : Fintype Comp
  compDec : DecidableEq Comp
  compOf : S → Comp
  Vc : Comp → Finset V
  Ec : Comp → Finset E
  sideC : Comp → Bool
  kind : Comp → Deg2CompKind V E
  E_H_eq : E_H = Finset.univ.filter fun e => e ∉ π ∧ ∀ w ∈ G.ends e, w ∈ S
  H_minus_eq : H_minus = E_H.filter fun e => e ∈ G.cutEdges V₁
  H_plus_eq : H_plus = E_H.filter fun e => e ∉ G.cutEdges V₁
  Vc_sub : ∀ c, Vc c ⊆ S
  Vc_ne : ∀ c, (Vc c).Nonempty
  mem_Vc_iff : ∀ (v : S) (c : Comp), v.1 ∈ Vc c ↔ compOf v = c
  Vc_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (Vc c₁) (Vc c₂)
  Ec_eq : ∀ c, Ec c = H_plus.filter fun e => ∀ w ∈ G.ends e, w ∈ Vc c
  Ec_mem_iff : ∀ e ∈ H_plus, ∀ c, e ∈ Ec c ↔ ∃ w ∈ G.ends e, w ∈ Vc c
  Ec_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (Ec c₁) (Ec c₂)
  H_plus_cover : ∀ e ∈ H_plus, ∃! c : Comp, e ∈ Ec c
  side_const : ∀ c, ∀ v ∈ Vc c, (v ∈ V₁) ↔ sideC c = true
  kind_ok : ∀ c, IsLiftedDeg2Comp G (Vc c) (Ec c) (kind c)
  deg_sum4 : ∀ v : S,
    (H_minus.filter fun e => v.1 ∈ G.ends e).card +
    ((Ec (compOf v)).filter fun e => v.1 ∈ G.ends e).card = 4

attribute [instance] HPlusPartition.compFin HPlusPartition.compDec

/-- Build the `HPlusPartition` on any connected component `S` of `G \ π`. -/
private noncomputable def buildHPlusPartition (G : Multigraph V E) (hloop : G.IsLoopless)
    (hreg : G.IsRegularOfDegree 5) {π : Finset E} {V₁ : Finset V}
    (hopt : G.OptimalCutMatching hloop π V₁)
    (S : Finset V)
    (hS_closed : ∀ e : E, e ∉ π → ∀ u v, G.ends e = s(u, v) → (u ∈ S ↔ v ∈ S)) :
    HPlusPartition G hloop π V₁ S := by
  classical
  let E_H : Finset E := Finset.univ.filter fun e => e ∉ π ∧ ∀ w ∈ G.ends e, w ∈ S
  let H_minus : Finset E := E_H.filter fun e => e ∈ G.cutEdges V₁
  let H_plus : Finset E := E_H.filter fun e => e ∉ G.cutEdges V₁
  have hHplus_same : ∀ e ∈ H_plus, ∀ u v, G.ends e = s(u, v) → (u ∈ V₁ ↔ v ∈ V₁) := by
    intro e he u v hends
    have hnc := (Finset.mem_filter.mp he).2
    constructor
    · intro hu; by_contra hv; exact hnc ((G.mem_cutEdges V₁ e).mpr ⟨u, v, hends, hu, hv⟩)
    · intro hv; by_contra hu; exact hnc ((G.mem_cutEdges V₁ e).mpr ⟨v, u, hends.trans Sym2.eq_swap, hv, hu⟩)
  have hHplus_deg2 : ∀ v : V, (H_plus.filter fun e => v ∈ G.ends e).card ≤ 2 := by
    intro v
    by_cases hv : v ∈ V₁
    · refine (Finset.card_le_card fun e he => ?_).trans (hopt.deg1 v hv)
      obtain ⟨heP, hve⟩ := Finset.mem_filter.mp he
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve, fun w hw => ?_⟩
      obtain ⟨x, hx⟩ := G.ends_eq_otherEnd_any hve
      rw [hx, Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact hv
      · exact (hHplus_same e heP v w hx).mp hv
    · refine (Finset.card_le_card fun e he => ?_).trans (hopt.deg2 v hv)
      obtain ⟨heP, hve⟩ := Finset.mem_filter.mp he
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve, fun w hw => ?_⟩
      obtain ⟨x, hx⟩ := G.ends_eq_otherEnd_any hve
      rw [hx, Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact hv
      · exact fun hw1 => hv ((hHplus_same e heP v w hx).mpr hw1)
  let HP : SimpleGraph S := ((G.restrictEdges H_plus).toSimpleGraph (fun e => hloop e.1)).induce (S : Set V)
  let Comp := HP.ConnectedComponent
  let compOf : S → Comp := HP.connectedComponentMk
  let Vc (c : Comp) : Finset V := S.filter fun v => ∃ hv : v ∈ S, compOf ⟨v, hv⟩ = c
  let Ec (c : Comp) : Finset E := H_plus.filter fun e => ∀ w ∈ G.ends e, w ∈ Vc c
  have hVc_sub : ∀ c, Vc c ⊆ S := fun c => Finset.filter_subset _ _
  have hmem_Vc : ∀ (v : S) (c : Comp), v.1 ∈ Vc c ↔ compOf v = c := fun v c => by
    simp only [Vc, Finset.mem_filter]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨v.2, v.2, h⟩⟩
  have hVc_ne : ∀ c, (Vc c).Nonempty := by
    intro c; obtain ⟨v, rfl⟩ := c.exists_rep
    exact ⟨v.1, (hmem_Vc v _).mpr rfl⟩
  have hVc_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (Vc c₁) (Vc c₂) := by
    intro c₁ c₂ hne; rw [Finset.disjoint_left]; intro v h1 h2
    have hvS : v ∈ S := hVc_sub c₁ h1
    exact hne (((hmem_Vc ⟨v, hvS⟩ c₁).mp h1).symm.trans ((hmem_Vc ⟨v, hvS⟩ c₂).mp h2))
  have hEc_mem : ∀ e ∈ H_plus, ∀ c, e ∈ Ec c ↔ ∃ w ∈ G.ends e, w ∈ Vc c := by
    intro e heP c
    have heS : ∀ x ∈ G.ends e, x ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp heP).1).2.2
    constructor
    · intro hec
      induction h : G.ends e using Sym2.ind with
      | _ a b => exact ⟨a, Sym2.mem_mk_left a b, (Finset.mem_filter.mp hec).2 a (h ▸ Sym2.mem_mk_left a b)⟩
    · rintro ⟨w, hwe, hwC⟩
      refine Finset.mem_filter.mpr ⟨heP, fun x hxe => ?_⟩
      by_cases hxw : x = w
      · exact hxw ▸ hwC
      · obtain ⟨y, hy⟩ := G.ends_eq_otherEnd_any hwe
        rw [hy, Sym2.mem_iff] at hxe
        have hxy : x = y := hxe.resolve_left hxw
        have hwS : w ∈ S := heS w hwe
        have hxS : x ∈ S := heS x (hy ▸ (hxy ▸ Sym2.mem_mk_right w x))
        have hadj : HP.Adj ⟨w, hwS⟩ ⟨x, hxS⟩ := ⟨⟨e, heP⟩, hxy ▸ hy⟩
        have heq := SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable
        exact (hmem_Vc ⟨x, hxS⟩ c).mpr (heq.trans ((hmem_Vc ⟨w, hwS⟩ c).mp hwC))
  have hEc_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (Ec c₁) (Ec c₂) := by
    intro c₁ c₂ hne; rw [Finset.disjoint_left]; intro e h1 h2
    have heP : e ∈ H_plus := (Finset.mem_filter.mp h1).1
    obtain ⟨w, hwe, hw1⟩ := (hEc_mem e heP c₁).mp h1
    exact Finset.disjoint_left.mp (hVc_disj c₁ c₂ hne) hw1 ((Finset.mem_filter.mp h2).2 w hwe)
  have hH_plus_cov : ∀ e ∈ H_plus, ∃! c : Comp, e ∈ Ec c := by
    intro e heP
    have heS : ∀ x ∈ G.ends e, x ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp heP).1).2.2
    induction h : G.ends e using Sym2.ind with
    | _ a b =>
      have haS : a ∈ S := heS a (h ▸ Sym2.mem_mk_left a b)
      refine ⟨compOf ⟨a, haS⟩, (hEc_mem e heP _).mpr ⟨a, h ▸ Sym2.mem_mk_left a b, (hmem_Vc ⟨a, haS⟩ _).mpr rfl⟩, ?_⟩
      intro c' hc'
      by_contra hne
      exact Finset.disjoint_left.mp (hEc_disj c' _ hne) hc'
        ((hEc_mem e heP _).mpr ⟨a, h ▸ Sym2.mem_mk_left a b, (hmem_Vc ⟨a, haS⟩ _).mpr rfl⟩)
  let sideC (c : Comp) : Bool := decide ((hVc_ne c).choose ∈ V₁)
  have hside_const : ∀ c, ∀ v ∈ Vc c, (v ∈ V₁) ↔ sideC c = true := by
    intro c v hv
    let v₀ := (hVc_ne c).choose
    have hv₀ : v₀ ∈ Vc c := (hVc_ne c).choose_spec
    have hvS : v ∈ S := hVc_sub c hv
    have hv₀S : v₀ ∈ S := hVc_sub c hv₀
    have hreach : HP.Reachable ⟨v, hvS⟩ ⟨v₀, hv₀S⟩ :=
      SimpleGraph.ConnectedComponent.eq.mp (((hmem_Vc ⟨v, hvS⟩ c).mp hv).trans ((hmem_Vc ⟨v₀, hv₀S⟩ c).mp hv₀).symm)
    obtain ⟨p⟩ := hreach
    have hstay : ∀ {a b : S} (q : HP.Walk a b), a.1 ∈ V₁ ↔ b.1 ∈ V₁ := by
      intro a b q
      induction q with
      | nil => rfl
      | @cons x y _ hxy _ ih =>
        obtain ⟨⟨e, heP⟩, hends⟩ := hxy
        exact (hHplus_same e heP x.1 y.1 hends).trans ih
    rw [hstay p]; simp [sideC, v₀]
  -- Classify each component `c : Comp` by applying `exists_deg2_comp_classification` to `H_c`!
  have hclass : ∀ c : Comp, ∃ k : Deg2CompKind V E, IsLiftedDeg2Comp G (Vc c) (Ec c) k := by
    intro c
    let Hc : Multigraph (Vc c) (Ec c) :=
      { ends := fun e => sym2Subtype (G.ends e.1) (Finset.mem_filter.mp e.2).2 }
    have hHc_map : ∀ e : Ec c, (Hc.ends e).map Subtype.val = G.ends e.1 := fun e =>
      sym2Subtype_map_val (G.ends e.1) (Finset.mem_filter.mp e.2).2
    have hHc_loop : Hc.IsLoopless := fun e hdiag =>
      hloop e.1 (hHc_map e ▸ hdiag.map)
    have hHc_Δ2 : Hc.MaxDegreeLE 2 := fun v => by
      rw [Hc.degree_eq_card_filter v]
      refine (Finset.card_le_card_of_injOn (fun e : Ec c => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h)).trans
        (hHplus_deg2 v.1)
      intro e he
      have hv_e : v.1 ∈ G.ends e.1 := by
        rw [← hHc_map e]; exact Sym2.mem_map.mpr ⟨v, (Finset.mem_filter.mp he).2, rfl⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp e.2).1, hv_e⟩
    have hHc_conn : (Hc.toSimpleGraph hHc_loop).Connected := by
      have : Nonempty (Vc c) := ⟨⟨(hVc_ne c).choose, (hVc_ne c).choose_spec⟩⟩
      refine ⟨fun x y => ?_⟩
      have hxS : x.1 ∈ S := hVc_sub c x.2
      have hyS : y.1 ∈ S := hVc_sub c y.2
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp
        (((hmem_Vc ⟨x.1, hxS⟩ c).mp x.2).trans ((hmem_Vc ⟨y.1, hyS⟩ c).mp y.2).symm)
      have hlift : ∀ {a b : S} (q : HP.Walk a b) (ha : a.1 ∈ Vc c) (hb : b.1 ∈ Vc c),
          (Hc.toSimpleGraph hHc_loop).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
        intro a b q
        induction q with
        | nil => intro ha hb; exact SimpleGraph.Reachable.refl (⟨_, ha⟩ : Vc c)
        | @cons a b w hab _ ih =>
          intro ha hw
          obtain ⟨⟨e, heP⟩, hends⟩ := hab
          have hec : e ∈ Ec c := (hEc_mem e heP c).mpr ⟨a.1, hends ▸ Sym2.mem_mk_left _ _, ha⟩
          have hb : b.1 ∈ Vc c := (Finset.mem_filter.mp hec).2 b.1 (hends ▸ Sym2.mem_mk_right _ _)
          have hadj : (Hc.toSimpleGraph hHc_loop).Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
            refine ⟨⟨e, hec⟩, ?_⟩
            apply Sym2.map.injective Subtype.val_injective
            change Sym2.map Subtype.val (Hc.ends ⟨e, hec⟩) = s(a.1, b.1)
            change G.ends e = s(a.1, b.1) at hends
            rw [hHc_map ⟨e, hec⟩, hends]
          exact hadj.reachable.trans (ih hb hw)
      exact hlift p x.2 y.2
    obtain ⟨k0, hk0⟩ := exists_deg2_comp_classification Hc hHc_loop hHc_Δ2 hHc_conn
    cases k0 with
    | iso v =>
      rcases hk0 with ⟨hallV, hempE⟩
      refine ⟨.iso v.1, ?_, ?_⟩
      · ext w; simp only [Finset.mem_singleton]
        exact ⟨fun hw => congrArg Subtype.val (hallV ⟨w, hw⟩), fun h => h ▸ v.2⟩
      · ext e; simp only [Finset.notMem_empty, iff_false]
        intro he; exact hempE.false ⟨e, he⟩
    | twoCyc u v e₁ e₂ =>
      rcases hk0 with ⟨huv, hne, h1, h2, hallV, hallE⟩
      refine ⟨.twoCyc u.1 v.1 e₁.1 e₂.1, fun h => huv (Subtype.ext h), fun h => hne (Subtype.ext h),
        by rw [← hHc_map e₁, h1]; rfl, by rw [← hHc_map e₂, h2]; rfl, ?_, ?_⟩
      · ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hw; rcases hallV ⟨w, hw⟩ with h | h <;> [left; right] <;> exact congrArg Subtype.val h
        · rintro (rfl | rfl); exact u.2; exact v.2
      · ext f; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hf; rcases hallE ⟨f, hf⟩ with h | h <;> [left; right] <;> exact congrArg Subtype.val h
        · rintro (rfl | rfl); exact e₁.2; exact e₂.2
    | path vs es =>
      rcases hk0 with ⟨hl2, hel, hvn, hen, hallV, hallE, hends⟩
      refine ⟨.path (vs.map Subtype.val) (es.map Subtype.val), by simpa, by simpa,
        hvn.map Subtype.val_injective, hen.map Subtype.val_injective, ?_, ?_, ?_⟩
      · intro w; simp only [List.mem_map]
        exact ⟨fun hw => ⟨⟨w, hw⟩, hallV ⟨w, hw⟩, rfl⟩, fun ⟨x, _, hx⟩ => hx ▸ x.2⟩
      · intro f; simp only [List.mem_map]
        exact ⟨fun hf => ⟨⟨f, hf⟩, hallE ⟨f, hf⟩, rfl⟩, fun ⟨x, _, hx⟩ => hx ▸ x.2⟩
      · intro i hi h1 h2
        simp only [List.length_map] at hi h1 h2
        simp only [List.getElem_map]
        rw [← hHc_map es[i], hends i hi h1 h2]; rfl
    | evenCyc vs es =>
      rcases hk0 with ⟨hl4, hev, hel, hvn, hen, hallV, hallE, hends⟩
      refine ⟨.evenCyc (vs.map Subtype.val) (es.map Subtype.val), by simpa, by simpa, by simpa,
        hvn.map Subtype.val_injective, hen.map Subtype.val_injective, ?_, ?_, ?_⟩
      · intro w; simp only [List.mem_map]
        exact ⟨fun hw => ⟨⟨w, hw⟩, hallV ⟨w, hw⟩, rfl⟩, fun ⟨x, _, hx⟩ => hx ▸ x.2⟩
      · intro f; simp only [List.mem_map]
        exact ⟨fun hf => ⟨⟨f, hf⟩, hallE ⟨f, hf⟩, rfl⟩, fun ⟨x, _, hx⟩ => hx ▸ x.2⟩
      · intro i hi hie
        simp only [List.length_map] at hi hie ⊢
        simp only [List.getElem_map]
        rw [← hHc_map es[i], hends i hi hie]; rfl
    | oddCyc vs es =>
      rcases hk0 with ⟨hl3, hodd, hel, hvn, hen, hallV, hallE, hends⟩
      refine ⟨.oddCyc (vs.map Subtype.val) (es.map Subtype.val), by simpa, by simpa, by simpa,
        hvn.map Subtype.val_injective, hen.map Subtype.val_injective, ?_, ?_, ?_⟩
      · intro w; simp only [List.mem_map]
        exact ⟨fun hw => ⟨⟨w, hw⟩, hallV ⟨w, hw⟩, rfl⟩, fun ⟨x, _, hx⟩ => hx ▸ x.2⟩
      · intro f; simp only [List.mem_map]
        exact ⟨fun hf => ⟨⟨f, hf⟩, hallE ⟨f, hf⟩, rfl⟩, fun ⟨x, _, hx⟩ => hx ▸ x.2⟩
      · intro i hi hie
        simp only [List.length_map] at hi hie ⊢
        simp only [List.getElem_map]
        rw [← hHc_map es[i], hends i hi hie]; rfl
  let kind (c : Comp) : Deg2CompKind V E := (hclass c).choose
  have hkind_ok : ∀ c, IsLiftedDeg2Comp G (Vc c) (Ec c) (kind c) := fun c => (hclass c).choose_spec
  have hdeg_sum4 : ∀ v : S,
      (H_minus.filter fun e => v.1 ∈ G.ends e).card +
      ((Ec (compOf v)).filter fun e => v.1 ∈ G.ends e).card = 4 := by
    intro v
    have hEc_eq_Hplus : (Ec (compOf v)).filter (fun e => v.1 ∈ G.ends e) =
        H_plus.filter fun e => v.1 ∈ G.ends e := by
      ext e; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hec, hv⟩; exact ⟨(Finset.mem_filter.mp hec).1, hv⟩
      · rintro ⟨heP, hv⟩
        exact ⟨(hEc_mem e heP _).mpr ⟨v.1, hv, (hmem_Vc v _).mpr rfl⟩, hv⟩
    rw [hEc_eq_Hplus]
    have hdisj : Disjoint (H_minus.filter fun e => v.1 ∈ G.ends e) (H_plus.filter fun e => v.1 ∈ G.ends e) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : (H_minus.filter fun e => v.1 ∈ G.ends e) ∪ (H_plus.filter fun e => v.1 ∈ G.ends e) =
        Finset.univ.filter fun e : E => e ∉ π ∧ v.1 ∈ G.ends e := by
      ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, H_minus, H_plus, E_H]
      constructor
      · rintro (⟨⟨⟨hn, _⟩, _⟩, hv⟩ | ⟨⟨⟨hn, _⟩, _⟩, hv⟩) <;> exact ⟨hn, hv⟩
      · rintro ⟨hn, hv⟩
        have hallS : ∀ w ∈ G.ends e, w ∈ S := by
          obtain ⟨x, hx⟩ := G.ends_eq_otherEnd_any hv
          intro w hw; rw [hx, Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact v.2
          · exact (hS_closed e hn v.1 w hx).mp v.2
        by_cases hc : e ∈ G.cutEdges V₁
        · exact Or.inl ⟨⟨⟨hn, hallS⟩, hc⟩, hv⟩
        · exact Or.inr ⟨⟨⟨hn, hallS⟩, hc⟩, hv⟩
    rw [hunion]
    have hdisj_pi : Disjoint (Finset.univ.filter fun e : E => e ∉ π ∧ v.1 ∈ G.ends e)
        (π.filter fun e => v.1 ∈ G.ends e) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).1
    have hunion_all : (Finset.univ.filter fun e : E => e ∉ π ∧ v.1 ∈ G.ends e) ∪
        (π.filter fun e => v.1 ∈ G.ends e) = Finset.univ.filter fun e : E => v.1 ∈ G.ends e := by
      ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have h5 := hreg v.1; rw [G.degree_eq_card_filter v.1] at h5
    have h1 : (π.filter fun e => v.1 ∈ G.ends e).card = 1 := by have := hopt.pm v.1; convert this
    have hsum := Finset.card_union_of_disjoint hdisj_pi
    rw [hunion_all] at hsum
    have h5' : (Finset.univ.filter fun e : E => v.1 ∈ G.ends e).card = 5 := by convert h5
    omega
  let compFinInst : Fintype Comp := Fintype.ofSurjective compOf (fun c => c.exists_rep)
  exact
    { E_H := E_H, H_minus := H_minus, H_plus := H_plus, Comp := Comp,
      compFin := compFinInst, compDec := inferInstance,
      compOf := compOf, Vc := Vc, Ec := Ec, sideC := sideC, kind := kind,
      E_H_eq := rfl, H_minus_eq := rfl, H_plus_eq := rfl,
      Vc_sub := hVc_sub, Vc_ne := hVc_ne, mem_Vc_iff := hmem_Vc, Vc_disj := hVc_disj,
      Ec_eq := fun _ => rfl, Ec_mem_iff := hEc_mem, Ec_disj := hEc_disj,
      H_plus_cover := hH_plus_cov, side_const := hside_const, kind_ok := hkind_ok,
      deg_sum4 := hdeg_sum4 }

/-- Raw (parameter-free) data for a bad odd cycle in `F₃`. -/
private structure RawOddCyc (V E : Type*) where
  side : Bool
  vs : List V
  es : List E

/-- Raw (parameter-free) data for an oriented bad path in `F₃`. -/
private structure RawBadPath (V E : Type*) where
  side : Bool
  v₁ : V
  v₂ : V
  v₃ : V
  v₄ : V
  e₁₂ : E
  e₂₃ : E
  e₃₄ : E
  e₄₁ : E

/-- Raw (parameter-free) data for a special `0`-bad `4`-cycle in `F₃`. -/
private structure RawFourCyc (V E : Type*) where
  side : Bool
  v₁ : V
  v₂ : V
  v₃ : V
  v₄ : V
  e₁₂ : E
  e₂₃ : E
  e₃₄ : E
  e₄₁ : E
  x : V
  y : V
  ex₁ : E
  ex₃ : E
  ey₂ : E
  ey₄ : E

/-- Local output of Procedures 1 & 2 on a single connected component `S` of `G \ π`. -/
private structure SingleCompOutput (G : Multigraph V E) (π : Finset E) (V₁ : Finset V)
    (S : Finset V) where
  π_swap_out : Finset E
  π_swap_in : Finset E
  F₁_S : Finset E
  F₂_S : Finset E
  F₃_S : Finset E
  oddCycs : List (RawOddCyc V E)
  badPaths : List (RawBadPath V E)
  fourCycs : List (RawFourCyc V E)
  swap_out_sub_pi : π_swap_out ⊆ π
  swap_out_in_S : ∀ e ∈ π_swap_out, ∀ w ∈ G.ends e, w ∈ S
  swap_out_int : ∀ e ∈ π_swap_out, e ∉ G.cutEdges V₁
  swap_in_npi : ∀ e ∈ π_swap_in, e ∉ π
  swap_in_in_S : ∀ e ∈ π_swap_in, ∀ w ∈ G.ends e, w ∈ S
  swap_in_int : ∀ e ∈ π_swap_in, e ∉ G.cutEdges V₁
  swap_deg_eq : ∀ v : V,
    (π_swap_in.filter fun e => v ∈ G.ends e).card =
    (π_swap_out.filter fun e => v ∈ G.ends e).card
  F1_in_S : ∀ e ∈ F₁_S, ∀ w ∈ G.ends e, w ∈ S
  F2_in_S : ∀ e ∈ F₂_S, ∀ w ∈ G.ends e, w ∈ S
  F3_in_S : ∀ e ∈ F₃_S, ∀ w ∈ G.ends e, w ∈ S
  disj12 : Disjoint F₁_S F₂_S
  disj13 : Disjoint F₁_S F₃_S
  disj23 : Disjoint F₂_S F₃_S
  disj_in_F : Disjoint π_swap_in (F₁_S ∪ F₂_S ∪ F₃_S)
  cover_S : π_swap_in ∪ F₁_S ∪ F₂_S ∪ F₃_S =
    (Finset.univ.filter fun e => e ∉ π ∧ ∀ w ∈ G.ends e, w ∈ S) ∪ π_swap_out
  F1_sub_npi_or_out : ∀ e ∈ F₁_S, e ∉ π ∨ e ∈ π_swap_out
  F2_sub_npi_or_out : ∀ e ∈ F₂_S, e ∉ π ∨ e ∈ π_swap_out
  F3_sub_npi : ∀ e ∈ F₃_S, e ∉ π
  deg_le2 : ∀ v ∈ S, G.subDegree F₁_S v ≤ 2 ∧ G.subDegree F₂_S v ≤ 2 ∧ G.subDegree F₃_S v ≤ 2
  int_deg1_F1 : ∀ v ∈ V₁, ∀ e₁ ∈ F₁_S, ∀ e₂ ∈ F₁_S,
    v ∈ G.ends e₁ → (∀ w ∈ G.ends e₁, w ∈ V₁) →
    v ∈ G.ends e₂ → (∀ w ∈ G.ends e₂, w ∈ V₁) → e₁ = e₂
  int_deg1_F2 : ∀ v ∉ V₁, ∀ e₁ ∈ F₂_S, ∀ e₂ ∈ F₂_S,
    v ∈ G.ends e₁ → (∀ w ∈ G.ends e₁, w ∉ V₁) →
    v ∈ G.ends e₂ → (∀ w ∈ G.ends e₂, w ∉ V₁) → e₁ = e₂
  -- Raw `F₃` family invariants:
  oddCycs_ok : ∀ C ∈ oddCycs,
    C.vs.Nodup ∧ C.es.Nodup ∧ 3 ≤ C.vs.length ∧ C.vs.length % 2 = 1 ∧ C.es.length = C.vs.length ∧
    (∀ v ∈ C.vs, v ∈ S) ∧ (∀ v ∈ C.vs, (v ∈ V₁) ↔ C.side = true) ∧
    (∀ e ∈ C.es, e ∈ F₃_S) ∧ (∀ e ∈ C.es, e ∉ π) ∧
    (∀ (i : ℕ) (hi : i < C.vs.length) (hie : i < C.es.length),
      G.ends C.es[i] = s(C.vs[i], C.vs[(i + 1) % C.vs.length]'(Nat.mod_lt _ (by omega)))) ∧
    (∀ v ∈ C.vs, G.subDegree F₁_S v = 1 ∧ G.subDegree F₂_S v = 1)
  badPaths_ok : ∀ P ∈ badPaths,
    [P.v₁, P.v₂, P.v₃, P.v₄].Nodup ∧ [P.e₁₂, P.e₂₃, P.e₃₄, P.e₄₁].Nodup ∧
    (∀ v ∈ [P.v₁, P.v₂, P.v₃, P.v₄], v ∈ S) ∧
    (∀ v ∈ [P.v₁, P.v₂, P.v₃, P.v₄], (v ∈ V₁) ↔ P.side = true) ∧
    G.ends P.e₁₂ = s(P.v₁, P.v₂) ∧ G.ends P.e₂₃ = s(P.v₂, P.v₃) ∧
    G.ends P.e₃₄ = s(P.v₃, P.v₄) ∧ G.ends P.e₄₁ = s(P.v₄, P.v₁) ∧
    P.e₁₂ ∈ F₃_S ∧ P.e₂₃ ∈ F₃_S ∧ P.e₃₄ ∈ F₃_S ∧ P.e₄₁ ∈ π ∧ P.e₄₁ ∉ π_swap_out ∧
    (if P.side then G.subDegree F₁_S P.v₁ = 2 ∧ G.subDegree F₂_S P.v₁ = 1
     else G.subDegree F₁_S P.v₁ = 1 ∧ G.subDegree F₂_S P.v₁ = 2) ∧
    G.subDegree F₁_S P.v₂ = 1 ∧ G.subDegree F₂_S P.v₂ = 1 ∧
    G.subDegree F₁_S P.v₃ = 1 ∧ G.subDegree F₂_S P.v₃ = 1 ∧
    (if P.side then G.subDegree F₁_S P.v₄ = 1 ∧ G.subDegree F₂_S P.v₄ = 2
     else G.subDegree F₁_S P.v₄ = 2 ∧ G.subDegree F₂_S P.v₄ = 1)
  fourCycs_ok : ∀ Q ∈ fourCycs,
    [Q.v₁, Q.v₂, Q.v₃, Q.v₄].Nodup ∧ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁].Nodup ∧
    (∀ v ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄], v ∈ S) ∧
    (∀ v ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄], (v ∈ V₁) ↔ Q.side = true) ∧
    G.ends Q.e₁₂ = s(Q.v₁, Q.v₂) ∧ G.ends Q.e₂₃ = s(Q.v₂, Q.v₃) ∧
    G.ends Q.e₃₄ = s(Q.v₃, Q.v₄) ∧ G.ends Q.e₄₁ = s(Q.v₄, Q.v₁) ∧
    Q.e₁₂ ∈ F₃_S ∧ Q.e₂₃ ∈ F₃_S ∧ Q.e₃₄ ∈ F₃_S ∧ Q.e₄₁ ∈ F₃_S ∧
    Q.e₁₂ ∉ π ∧ Q.e₂₃ ∉ π ∧ Q.e₃₄ ∉ π ∧ Q.e₄₁ ∉ π ∧
    Q.x ∉ [Q.v₁, Q.v₂, Q.v₃, Q.v₄] ∧ Q.y ∉ [Q.v₁, Q.v₂, Q.v₃, Q.v₄] ∧
    G.ends Q.ex₁ = s(Q.x, Q.v₁) ∧ G.ends Q.ex₃ = s(Q.x, Q.v₃) ∧
    G.ends Q.ey₂ = s(Q.y, Q.v₂) ∧ G.ends Q.ey₄ = s(Q.y, Q.v₄) ∧
    (if Q.side then Q.ex₁ ∈ F₁_S ∧ Q.ex₃ ∈ F₁_S ∧ Q.ey₂ ∈ F₁_S ∧ Q.ey₄ ∈ F₁_S
     else Q.ex₁ ∈ F₂_S ∧ Q.ex₃ ∈ F₂_S ∧ Q.ey₂ ∈ F₂_S ∧ Q.ey₄ ∈ F₂_S) ∧
    (∀ v ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄], G.subDegree F₁_S v = 1 ∧ G.subDegree F₂_S v = 1)
  oddCycs_disj : oddCycs.Pairwise fun C₁ C₂ => ∀ v ∈ C₁.vs, v ∉ C₂.vs
  badPaths_disj : badPaths.Pairwise fun P₁ P₂ => ∀ v ∈ [P₁.v₁, P₁.v₂, P₁.v₃, P₁.v₄], v ∉ [P₂.v₁, P₂.v₂, P₂.v₃, P₂.v₄]
  fourCycs_disj : fourCycs.Pairwise fun Q₁ Q₂ => ∀ v ∈ [Q₁.v₁, Q₁.v₂, Q₁.v₃, Q₁.v₄], v ∉ [Q₂.v₁, Q₂.v₂, Q₂.v₃, Q₂.v₄]
  disj_oc_bp : ∀ C ∈ oddCycs, ∀ P ∈ badPaths, ∀ v ∈ C.vs, v ∉ [P.v₁, P.v₂, P.v₃, P.v₄]
  disj_oc_fc : ∀ C ∈ oddCycs, ∀ Q ∈ fourCycs, ∀ v ∈ C.vs, v ∉ [Q.v₁, Q.v₂, Q.v₃, Q.v₄]
  disj_bp_fc : ∀ P ∈ badPaths, ∀ Q ∈ fourCycs, ∀ v ∈ [P.v₁, P.v₂, P.v₃, P.v₄], v ∉ [Q.v₁, Q.v₂, Q.v₃, Q.v₄]
  F3_cover : ∀ e : E, e ∈ F₃_S ↔
    (∃ C ∈ oddCycs, e ∈ C.es) ∨
    (∃ P ∈ badPaths, e ∈ [P.e₁₂, P.e₂₃, P.e₃₄]) ∨
    (∃ Q ∈ fourCycs, e ∈ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁])
  -- Local Lemma 5 (6), (7), (3-reverse) inside `S` relative to `π_S := (π \ π_swap_out) ∪ π_swap_in`:
  twoBad_local : ∀ (v₁ v₂ v₃ v₄ : V) (m₁ m₂ e₁₂ e₃₄ : E),
    [v₁, v₂, v₃, v₄].Nodup → (∀ v ∈ [v₁, v₂, v₃, v₄], v ∈ S) →
    ((∀ v ∈ [v₁, v₂, v₃, v₄], v ∈ V₁) ∨ (∀ v ∈ [v₁, v₂, v₃, v₄], v ∉ V₁)) →
    m₁ ∈ (π \ π_swap_out) ∪ π_swap_in → m₂ ∈ (π \ π_swap_out) ∪ π_swap_in →
    e₁₂ ∉ (π \ π_swap_out) ∪ π_swap_in → e₃₄ ∉ (π \ π_swap_out) ∪ π_swap_in →
    G.ends m₁ = s(v₁, v₄) → G.ends m₂ = s(v₂, v₃) →
    G.ends e₁₂ = s(v₁, v₂) → G.ends e₃₄ = s(v₃, v₄) →
    (e₁₂ ∈ F₁_S ∧ e₃₄ ∈ F₂_S) ∨ (e₁₂ ∈ F₂_S ∧ e₃₄ ∈ F₁_S)
  markedBP_local : ∀ (side : Bool) (v₁ v₂ v₃ v₄ : V) (m e₁₂ e₂₃ e₃₄ : E),
    [v₁, v₂, v₃, v₄].Nodup → (∀ v ∈ [v₁, v₂, v₃, v₄], v ∈ S) →
    (∀ v ∈ [v₁, v₂, v₃, v₄], (v ∈ V₁) ↔ side = true) →
    m ∈ (π \ π_swap_out) ∪ π_swap_in →
    e₁₂ ∉ (π \ π_swap_out) ∪ π_swap_in →
    e₂₃ ∉ (π \ π_swap_out) ∪ π_swap_in →
    e₃₄ ∉ (π \ π_swap_out) ∪ π_swap_in →
    G.ends m = s(v₁, v₄) → G.ends e₁₂ = s(v₁, v₂) →
    G.ends e₂₃ = s(v₂, v₃) → G.ends e₃₄ = s(v₃, v₄) →
    e₁₂ ∉ F₃_S →
    if side then e₁₂ ∈ F₂_S ∧ e₃₄ ∈ F₂_S ∧ e₂₃ ∈ F₁_S
    else e₁₂ ∈ F₁_S ∧ e₃₄ ∈ F₁_S ∧ e₂₃ ∈ F₂_S
  zeroBad_local : ∀ (side : Bool) (v₁ v₂ v₃ v₄ : V) (e₁₂ e₂₃ e₃₄ e₄₁ : E),
    [v₁, v₂, v₃, v₄].Nodup → (∀ v ∈ [v₁, v₂, v₃, v₄], v ∈ S) →
    (∀ v ∈ [v₁, v₂, v₃, v₄], (v ∈ V₁) ↔ side = true) →
    e₁₂ ∉ (π \ π_swap_out) ∪ π_swap_in → e₂₃ ∉ (π \ π_swap_out) ∪ π_swap_in →
    e₃₄ ∉ (π \ π_swap_out) ∪ π_swap_in → e₄₁ ∉ (π \ π_swap_out) ∪ π_swap_in →
    G.ends e₁₂ = s(v₁, v₂) → G.ends e₂₃ = s(v₂, v₃) →
    G.ends e₃₄ = s(v₃, v₄) → G.ends e₄₁ = s(v₄, v₁) →
    e₁₂ ∉ F₃_S →
    ¬ ∃ (x y : V) (ex₁ ex₃ ey₂ ey₄ : E),
      x ∉ [v₁, v₂, v₃, v₄] ∧ y ∉ [v₁, v₂, v₃, v₄] ∧
      G.ends ex₁ = s(x, v₁) ∧ G.ends ex₃ = s(x, v₃) ∧
      G.ends ey₂ = s(y, v₂) ∧ G.ends ey₄ = s(y, v₄) ∧
      (if side then ex₁ ∈ F₁_S ∧ ex₃ ∈ F₁_S ∧ ey₂ ∈ F₁_S ∧ ey₄ ∈ F₁_S
       else ex₁ ∈ F₂_S ∧ ex₃ ∈ F₂_S ∧ ey₂ ∈ F₂_S ∧ ey₄ ∈ F₂_S)

/-- Helper: even-indexed elements of a list `es`. -/
private def evenIdxSet {α : Type*} [DecidableEq α] (es : List α) : Finset α :=
  (Finset.range es.length |>.filter fun i => i % 2 = 0).attach.image fun ⟨i, hi⟩ =>
    es[i]'(Finset.mem_range.mp (Finset.mem_filter.mp hi).1)

/-- Helper: odd-indexed elements of a list `es`. -/
private def oddIdxSet {α : Type*} [DecidableEq α] (es : List α) : Finset α :=
  (Finset.range es.length |>.filter fun i => i % 2 = 1).attach.image fun ⟨i, hi⟩ =>
    es[i]'(Finset.mem_range.mp (Finset.mem_filter.mp hi).1)

private lemma mem_evenIdxSet_iff {α : Type*} [DecidableEq α] {es : List α} (_hnd : es.Nodup)
    (e : α) : e ∈ evenIdxSet es ↔ ∃ (i : ℕ) (hi : i < es.length), i % 2 = 0 ∧ es[i] = e := by
  unfold evenIdxSet
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨i, ⟨hi, hev⟩, rfl⟩; exact ⟨i, hi, hev, rfl⟩
  · rintro ⟨i, hi, hev, rfl⟩; exact ⟨i, ⟨hi, hev⟩, rfl⟩

private lemma mem_oddIdxSet_iff {α : Type*} [DecidableEq α] {es : List α} (_hnd : es.Nodup)
    (e : α) : e ∈ oddIdxSet es ↔ ∃ (i : ℕ) (hi : i < es.length), i % 2 = 1 ∧ es[i] = e := by
  unfold oddIdxSet
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨i, ⟨hi, hodd⟩, rfl⟩; exact ⟨i, hi, hodd, rfl⟩
  · rintro ⟨i, hi, hodd, rfl⟩; exact ⟨i, ⟨hi, hodd⟩, rfl⟩

private lemma evenIdxSet_disjoint_oddIdxSet {α : Type*} [DecidableEq α] {es : List α} (hnd : es.Nodup) :
    Disjoint (evenIdxSet es) (oddIdxSet es) := by
  rw [Finset.disjoint_left]; intro e h1 h2
  obtain ⟨i, hi, hev, rfl⟩ := (mem_evenIdxSet_iff hnd e).mp h1
  obtain ⟨j, hj, hodd, heq⟩ := (mem_oddIdxSet_iff hnd _).mp h2
  have hfin := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd
    (a₁ := ⟨j, hj⟩) (a₂ := ⟨i, hi⟩) heq)
  dsimp at hfin; omega

private lemma evenIdxSet_union_oddIdxSet {α : Type*} [DecidableEq α] {es : List α} (hnd : es.Nodup) :
    evenIdxSet es ∪ oddIdxSet es = es.toFinset := by
  ext e
  simp only [Finset.mem_union, mem_evenIdxSet_iff hnd, mem_oddIdxSet_iff hnd, List.mem_toFinset,
    List.mem_iff_getElem]
  constructor
  · rintro (⟨i, hi, _, rfl⟩ | ⟨i, hi, _, rfl⟩) <;> exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    by_cases hev : i % 2 = 0
    · exact Or.inl ⟨i, hi, hev, rfl⟩
    · exact Or.inr ⟨i, hi, by omega, rfl⟩

omit [Fintype V] [Fintype E] in
/-- On a lifted even cycle, every vertex is incident to `1` even-indexed edge and `1` odd-indexed edge. -/
private lemma evenCyc_even_odd_deg (G : Multigraph V E) {K : Finset V} {EK : Finset E}
    {vs : List V} {es : List E} (hk : IsLiftedDeg2Comp G K EK (.evenCyc vs es)) :
    ∀ w ∈ K, ((evenIdxSet es).filter fun e => w ∈ G.ends e).card = 1 ∧
      ((oddIdxSet es).filter fun e => w ∈ G.ends e).card = 1 := by
  rcases hk with ⟨hlen4, hlen_ev, helen, hvn, hen, hK, _, hends⟩
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hK w).mp hw)
  have hmem_idx : ∀ (j : ℕ) (hj : j < es.length),
      vs[i] ∈ G.ends es[j] ↔ j = i ∨ (j + 1) % vs.length = i := by
    intro j hj
    rw [hends j (by omega) hj, Sym2.mem_iff]
    constructor
    · rintro (h | h)
      · left; have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hvn
          (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, by omega⟩) h); dsimp at this; omega
      · right; have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hvn
          (a₁ := ⟨i, hi⟩) (a₂ := ⟨(j + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) h); dsimp at this; omega
    · rintro (rfl | h)
      · exact Or.inl rfl
      · right; simp [h]
  let pIdx := (i + vs.length - 1) % vs.length
  have hpIdx_lt : pIdx < es.length := by have := Nat.mod_lt (i + vs.length - 1) (by omega : 0 < vs.length); omega
  have hpIdx_step : (pIdx + 1) % vs.length = i := by
    dsimp only [pIdx]; rw [Nat.mod_add_mod]
    have h1 : i + vs.length - 1 + 1 = i + vs.length := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have huniq_p : ∀ j : ℕ, j < es.length → (j + 1) % vs.length = i → j = pIdx := by
    intro j hj h1; dsimp only [pIdx]
    by_cases hlt : j + 1 < vs.length
    · rw [Nat.mod_eq_of_lt hlt] at h1
      have h2 : i + vs.length - 1 = j + vs.length := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hj1 : j + 1 = vs.length := by omega
      rw [hj1, Nat.mod_self] at h1
      rw [← h1, zero_add, Nat.mod_eq_of_lt (by omega : vs.length - 1 < vs.length)]; omega
  have hpIdx_par : pIdx % 2 ≠ i % 2 := by
    dsimp only [pIdx]
    by_cases hi0 : i = 0
    · subst hi0; rw [zero_add, Nat.mod_eq_of_lt (by omega : vs.length - 1 < vs.length)]; omega
    · have h1 : i + vs.length - 1 = (i - 1) + vs.length := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i - 1 < vs.length)]; omega
  by_cases hi_ev : i % 2 = 0
  · have hp_odd : pIdx % 2 = 1 := by omega
    have hE : (evenIdxSet es).filter (fun e => vs[i] ∈ G.ends e) = {es[i]'(by omega)} := by
      ext e; simp only [Finset.mem_filter, mem_evenIdxSet_iff hen, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨j, hj, hj_ev, rfl⟩, hv⟩
        rcases (hmem_idx j hj).mp hv with rfl | h1
        · rfl
        · have := huniq_p j hj h1; omega
      · rintro rfl; exact ⟨⟨i, by omega, hi_ev, rfl⟩, (hmem_idx i (by omega)).mpr (Or.inl rfl)⟩
    have hO : (oddIdxSet es).filter (fun e => vs[i] ∈ G.ends e) = {es[pIdx]'hpIdx_lt} := by
      ext e; simp only [Finset.mem_filter, mem_oddIdxSet_iff hen, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨j, hj, hj_odd, rfl⟩, hv⟩
        rcases (hmem_idx j hj).mp hv with rfl | h1
        · omega
        · have hj_eq := huniq_p j hj h1; subst hj_eq; rfl
      · rintro rfl; exact ⟨⟨pIdx, hpIdx_lt, hp_odd, rfl⟩, (hmem_idx pIdx hpIdx_lt).mpr (Or.inr hpIdx_step)⟩
    rw [hE, hO, Finset.card_singleton, Finset.card_singleton]; exact ⟨rfl, rfl⟩
  · have hi_odd : i % 2 = 1 := by omega
    have hp_ev : pIdx % 2 = 0 := by omega
    have hE : (evenIdxSet es).filter (fun e => vs[i] ∈ G.ends e) = {es[pIdx]'hpIdx_lt} := by
      ext e; simp only [Finset.mem_filter, mem_evenIdxSet_iff hen, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨j, hj, hj_ev, rfl⟩, hv⟩
        rcases (hmem_idx j hj).mp hv with rfl | h1
        · omega
        · have hj_eq := huniq_p j hj h1; subst hj_eq; rfl
      · rintro rfl; exact ⟨⟨pIdx, hpIdx_lt, hp_ev, rfl⟩, (hmem_idx pIdx hpIdx_lt).mpr (Or.inr hpIdx_step)⟩
    have hO : (oddIdxSet es).filter (fun e => vs[i] ∈ G.ends e) = {es[i]'(by omega)} := by
      ext e; simp only [Finset.mem_filter, mem_oddIdxSet_iff hen, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨j, hj, hj_odd, rfl⟩, hv⟩
        rcases (hmem_idx j hj).mp hv with rfl | h1
        · rfl
        · have := huniq_p j hj h1; omega
      · rintro rfl; exact ⟨⟨i, by omega, hi_odd, rfl⟩, (hmem_idx i (by omega)).mpr (Or.inl rfl)⟩
    rw [hE, hO, Finset.card_singleton, Finset.card_singleton]; exact ⟨rfl, rfl⟩

omit [Fintype V] [Fintype E] in
/-- On a lifted odd cycle, `vs[0]` has `0` odd-indexed and `2` even-indexed incident edges,
while every `vs[i]` (`0 < i`) has `1` odd-indexed and `1` even-indexed incident edge. -/
private lemma oddCyc_even_odd_deg (G : Multigraph V E) {K : Finset V} {EK : Finset E}
    {vs : List V} {es : List E} (hk : IsLiftedDeg2Comp G K EK (.oddCyc vs es)) :
    ∀ (i : ℕ) (hi : i < vs.length),
      if i = 0 then
        ((evenIdxSet es).filter fun e => vs[i] ∈ G.ends e).card = 2 ∧
        ((oddIdxSet es).filter fun e => vs[i] ∈ G.ends e).card = 0
      else
        ((evenIdxSet es).filter fun e => vs[i] ∈ G.ends e).card = 1 ∧
        ((oddIdxSet es).filter fun e => vs[i] ∈ G.ends e).card = 1 := by
  rcases hk with ⟨hlen3, hlen_odd, helen, hvn, hen, _, _, hends⟩
  intro i hi
  have hmem_idx : ∀ (j : ℕ) (hj : j < es.length),
      vs[i] ∈ G.ends es[j] ↔ j = i ∨ (j + 1) % vs.length = i := by
    intro j hj
    rw [hends j (by omega) hj, Sym2.mem_iff]
    constructor
    · rintro (h | h)
      · left; have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hvn
          (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, by omega⟩) h); dsimp at this; omega
      · right; have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hvn
          (a₁ := ⟨i, hi⟩) (a₂ := ⟨(j + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) h); dsimp at this; omega
    · rintro (rfl | h)
      · exact Or.inl rfl
      · right; simp [h]
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceIte]
    have hlast_ev : (vs.length - 1) % 2 = 0 := by omega
    have hlast_ne : vs.length - 1 ≠ 0 := by omega
    have hne : es[vs.length - 1]'(by omega) ≠ es[0]'(by omega) := fun h => by
      have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hen
        (a₁ := ⟨vs.length - 1, by omega⟩) (a₂ := ⟨0, by omega⟩) h); dsimp at this; omega
    have hlast_step : (vs.length - 1 + 1) % vs.length = 0 := by
      have h1 : vs.length - 1 + 1 = vs.length := by omega
      rw [h1, Nat.mod_self]
    have hE : (evenIdxSet es).filter (fun e => vs[0] ∈ G.ends e) =
        {es[vs.length - 1]'(by omega), es[0]'(by omega)} := by
      ext e; simp only [Finset.mem_filter, mem_evenIdxSet_iff hen, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨j, hj, _, rfl⟩, hv⟩
        rcases (hmem_idx j hj).mp hv with rfl | h1
        · exact Or.inr rfl
        · left
          have hj_eq : j = vs.length - 1 := by
            by_cases hlt : j + 1 < vs.length
            · rw [Nat.mod_eq_of_lt hlt] at h1; omega
            · omega
          subst hj_eq; rfl
      · rintro (rfl | rfl)
        · exact ⟨⟨vs.length - 1, by omega, hlast_ev, rfl⟩, (hmem_idx (vs.length - 1) (by omega)).mpr (Or.inr hlast_step)⟩
        · exact ⟨⟨0, by omega, rfl, rfl⟩, (hmem_idx 0 (by omega)).mpr (Or.inl rfl)⟩
    have hO : (oddIdxSet es).filter (fun e => vs[0] ∈ G.ends e) = ∅ := by
      ext e; simp only [Finset.mem_filter, mem_oddIdxSet_iff hen, Finset.notMem_empty, iff_false]
      rintro ⟨⟨j, hj, hj_odd, rfl⟩, hv⟩
      rcases (hmem_idx j hj).mp hv with rfl | h1
      · omega
      · by_cases hlt : j + 1 < vs.length
        · rw [Nat.mod_eq_of_lt hlt] at h1; omega
        · omega
    rw [hE, hO, Finset.card_pair hne, Finset.card_empty]; exact ⟨rfl, rfl⟩
  · simp only [hi0, ↓reduceIte]
    have huniq_p : ∀ j : ℕ, j < es.length → (j + 1) % vs.length = i → j = i - 1 := by
      intro j hj h1
      by_cases hlt : j + 1 < vs.length
      · rw [Nat.mod_eq_of_lt hlt] at h1; omega
      · have hj1 : j + 1 = vs.length := by omega
        rw [hj1, Nat.mod_self] at h1; omega
    have hp_step : (i - 1 + 1) % vs.length = i := by
      have h1 : i - 1 + 1 = i := by omega
      rw [h1, Nat.mod_eq_of_lt hi]
    by_cases hi_ev : i % 2 = 0
    · have hp_odd : (i - 1) % 2 = 1 := by omega
      have hE : (evenIdxSet es).filter (fun e => vs[i] ∈ G.ends e) = {es[i]'(by omega)} := by
        ext e; simp only [Finset.mem_filter, mem_evenIdxSet_iff hen, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨j, hj, hj_ev, rfl⟩, hv⟩
          rcases (hmem_idx j hj).mp hv with rfl | h1
          · rfl
          · have := huniq_p j hj h1; omega
        · rintro rfl; exact ⟨⟨i, by omega, hi_ev, rfl⟩, (hmem_idx i (by omega)).mpr (Or.inl rfl)⟩
      have hO : (oddIdxSet es).filter (fun e => vs[i] ∈ G.ends e) = {es[i - 1]'(by omega)} := by
        ext e; simp only [Finset.mem_filter, mem_oddIdxSet_iff hen, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨j, hj, hj_odd, rfl⟩, hv⟩
          rcases (hmem_idx j hj).mp hv with rfl | h1
          · omega
          · have hj_eq := huniq_p j hj h1; subst hj_eq; rfl
        · rintro rfl; exact ⟨⟨i - 1, by omega, hp_odd, rfl⟩, (hmem_idx (i - 1) (by omega)).mpr (Or.inr hp_step)⟩
      rw [hE, hO, Finset.card_singleton, Finset.card_singleton]; exact ⟨rfl, rfl⟩
    · have hi_odd : i % 2 = 1 := by omega
      have hp_ev : (i - 1) % 2 = 0 := by omega
      have hE : (evenIdxSet es).filter (fun e => vs[i] ∈ G.ends e) = {es[i - 1]'(by omega)} := by
        ext e; simp only [Finset.mem_filter, mem_evenIdxSet_iff hen, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨j, hj, hj_ev, rfl⟩, hv⟩
          rcases (hmem_idx j hj).mp hv with rfl | h1
          · omega
          · have hj_eq := huniq_p j hj h1; subst hj_eq; rfl
        · rintro rfl; exact ⟨⟨i - 1, by omega, hp_ev, rfl⟩, (hmem_idx (i - 1) (by omega)).mpr (Or.inr hp_step)⟩
      have hO : (oddIdxSet es).filter (fun e => vs[i] ∈ G.ends e) = {es[i]'(by omega)} := by
        ext e; simp only [Finset.mem_filter, mem_oddIdxSet_iff hen, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨j, hj, hj_odd, rfl⟩, hv⟩
          rcases (hmem_idx j hj).mp hv with rfl | h1
          · rfl
          · have := huniq_p j hj h1; omega
        · rintro rfl; exact ⟨⟨i, by omega, hi_odd, rfl⟩, (hmem_idx i (by omega)).mpr (Or.inl rfl)⟩
      rw [hE, hO, Finset.card_singleton, Finset.card_singleton]; exact ⟨rfl, rfl⟩
attribute [local instance] HPlusPartition.compFin HPlusPartition.compDec

open scoped Classical in
/-- Structured Procedure 1 component classification on `P : HPlusPartition G hloop π V₁ S`. -/
private structure AuxSetup (G : Multigraph V E) (hloop : G.IsLoopless) (π : Finset E)
    (V₁ : Finset V) (S : Finset V) (P : HPlusPartition G hloop π V₁ S) where
  PairsWith : P.Comp → P.Comp → Prop
  isTwoBad : P.Comp → Prop
  isBadPath : P.Comp → Prop
  isOddCyc : P.Comp → Prop
  isNSBPath : P.Comp → Prop
  PairsWith_iff : ∀ c₁ c₂, PairsWith c₁ c₂ ↔
    c₁ ≠ c₂ ∧ P.sideC c₁ = P.sideC c₂ ∧
    match P.kind c₁, P.kind c₂ with
    | .path [u₁, v₁] [_], .path [u₂, v₂] [_] =>
        (∃ m₁ ∈ π, ∃ m₂ ∈ π, G.ends m₁ = s(u₁, v₂) ∧ G.ends m₂ = s(v₁, u₂)) ∨
        (∃ m₁ ∈ π, ∃ m₂ ∈ π, G.ends m₁ = s(u₁, u₂) ∧ G.ends m₂ = s(v₁, v₂))
    | _, _ => False
  isTwoBad_iff : ∀ c, isTwoBad c ↔ ∃ c', PairsWith c c'
  isBadPath_iff : ∀ c, isBadPath c ↔
    match P.kind c with
    | .path [v₁, _, _, v₄] [_, _, _] => ∃ m ∈ π, G.ends m = s(v₁, v₄)
    | _ => False
  isOddCyc_iff : ∀ c, isOddCyc c ↔ match P.kind c with | .oddCyc _ _ => True | _ => False
  isNSBPath_iff : ∀ c, isNSBPath c ↔
    (match P.kind c with | .path _ _ => True | _ => False) ∧ ¬ isTwoBad c ∧ ¬ isBadPath c
  TwoBadPairFin : Finset (P.Comp × P.Comp)
  tbV1 : TwoBadPairFin → V
  tbV2 : TwoBadPairFin → V
  tbV3 : TwoBadPairFin → V
  tbV4 : TwoBadPairFin → V
  tbM1 : TwoBadPairFin → E
  tbM2 : TwoBadPairFin → E
  tbE12 : TwoBadPairFin → E
  tbE34 : TwoBadPairFin → E
  tbSpec : ∀ q : TwoBadPairFin,
    [tbV1 q, tbV2 q, tbV3 q, tbV4 q].Nodup ∧ [tbM1 q, tbM2 q, tbE12 q, tbE34 q].Nodup ∧
    P.Vc q.1.1 = {tbV1 q, tbV2 q} ∧ P.Vc q.1.2 = {tbV3 q, tbV4 q} ∧
    P.Ec q.1.1 = {tbE12 q} ∧ P.Ec q.1.2 = {tbE34 q} ∧
    P.sideC q.1.1 = P.sideC q.1.2 ∧ q.1.1 ≠ q.1.2 ∧
    tbM1 q ∈ π ∧ tbM2 q ∈ π ∧ tbE12 q ∈ P.H_plus ∧ tbE34 q ∈ P.H_plus ∧
    G.ends (tbM1 q) = s(tbV1 q, tbV4 q) ∧ G.ends (tbM2 q) = s(tbV2 q, tbV3 q) ∧
    G.ends (tbE12 q) = s(tbV1 q, tbV2 q) ∧ G.ends (tbE34 q) = s(tbV3 q, tbV4 q)
  tbCover : ∀ c : P.Comp, isTwoBad c ↔ ∃ q : TwoBadPairFin, c = q.1.1 ∨ c = q.1.2
  tbDisj : ∀ q₁ q₂ : TwoBadPairFin, q₁ ≠ q₂ →
    Disjoint (P.Vc q₁.1.1 ∪ P.Vc q₁.1.2) (P.Vc q₂.1.1 ∪ P.Vc q₂.1.2)
  tbCount : (Finset.univ.filter isTwoBad).card = 2 * TwoBadPairFin.card
  bpData : ∀ c : P.Comp, isBadPath c → (V × V × V × V) × (E × E × E × E)
  bpSpec : ∀ c (hc : isBadPath c),
    let d := bpData c hc
    P.kind c = .path [d.1.1, d.1.2.1, d.1.2.2.1, d.1.2.2.2] [d.2.1, d.2.2.1, d.2.2.2.1] ∧
    d.2.2.2.2 ∈ π ∧ G.ends d.2.2.2.2 = s(d.1.1, d.1.2.2.2)
  ocData : ∀ c : P.Comp, isOddCyc c → List V × List E
  ocSpec : ∀ c (hc : isOddCyc c), P.kind c = .oddCyc (ocData c hc).1 (ocData c hc).2
  badAll : Finset P.Comp
  badAll_eq : badAll = Finset.univ.filter fun c => isBadPath c ∨ isOddCyc c
  markedComp : Option P.Comp
  marked_mem : ∀ c : P.Comp, markedComp = some c → isBadPath c ∨ isOddCyc c
  marked_par : (if markedComp.isSome then 1 else 0) = badAll.card % 2
  UnmarkedBPFin : Finset P.Comp
  UnmarkedBPFin_eq : UnmarkedBPFin = Finset.univ.filter fun c => isBadPath c ∧ some c ≠ markedComp
  UnmarkedOCFin : Finset P.Comp
  UnmarkedOCFin_eq : UnmarkedOCFin = Finset.univ.filter fun c => isOddCyc c ∧ some c ≠ markedComp
  E_NSB : Finset E
  E_NSB_eq : E_NSB = P.H_plus.filter fun e => ∃ c : P.Comp, isNSBPath c ∧ e ∈ P.Ec c
  MidNSB : Finset V
  MidNSB_eq : MidNSB = S.filter fun v => (E_NSB.filter fun e => v ∈ G.ends e).card = 2

private lemma AuxSetup.mem_UnmarkedBP {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S}
    (D : AuxSetup G hloop π V₁ S P) (p : D.UnmarkedBPFin) :
    D.isBadPath p.1 ∧ some p.1 ≠ D.markedComp := by
  classical
  exact (Finset.mem_filter.mp (Eq.mp (congrArg (p.1 ∈ ·) D.UnmarkedBPFin_eq) p.2)).2

private lemma AuxSetup.mem_MidNSB {G : Multigraph V E} {hloop : G.IsLoopless}
    {π : Finset E} {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S}
    (D : AuxSetup G hloop π V₁ S P) (u : D.MidNSB) :
    u.1 ∈ S ∧ (D.E_NSB.filter fun e => u.1 ∈ G.ends e).card = 2 :=
  Finset.mem_filter.mp (Eq.mp (congrArg (u.1 ∈ ·) D.MidNSB_eq) u.2)

private noncomputable def buildAuxSetup (G : Multigraph V E) (hloop : G.IsLoopless)
    {π : Finset E} {V₁ : Finset V} (hopt : G.OptimalCutMatching hloop π V₁)
    {S : Finset V} (P : HPlusPartition G hloop π V₁ S) : AuxSetup G hloop π V₁ S P := by
  classical
  have hpi_card : ∀ v : V, (π.filter fun e => v ∈ G.ends e).card = 1 := fun v => by
    have := hopt.pm v; convert this
  have hpi_uniq : ∀ v : V, ∀ e₁ ∈ π, ∀ e₂ ∈ π, v ∈ G.ends e₁ → v ∈ G.ends e₂ → e₁ = e₂ :=
    fun v e₁ h1 e₂ h2 hv1 hv2 => Finset.card_le_one.mp (hpi_card v).le
      e₁ (Finset.mem_filter.mpr ⟨h1, hv1⟩) e₂ (Finset.mem_filter.mpr ⟨h2, hv2⟩)
  let PairsWith (c₁ c₂ : P.Comp) : Prop :=
    c₁ ≠ c₂ ∧ P.sideC c₁ = P.sideC c₂ ∧
    match P.kind c₁, P.kind c₂ with
    | .path [u₁, v₁] [_], .path [u₂, v₂] [_] =>
        (∃ m₁ ∈ π, ∃ m₂ ∈ π, G.ends m₁ = s(u₁, v₂) ∧ G.ends m₂ = s(v₁, u₂)) ∨
        (∃ m₁ ∈ π, ∃ m₂ ∈ π, G.ends m₁ = s(u₁, u₂) ∧ G.ends m₂ = s(v₁, v₂))
    | _, _ => False
  have hpairs_symm : ∀ c₁ c₂, PairsWith c₁ c₂ → PairsWith c₂ c₁ := by
    intro c₁ c₂ ⟨hne, hside, hbody⟩
    refine ⟨hne.symm, hside.symm, ?_⟩
    cases hk1 : P.kind c₁ <;> rw [hk1] at hbody <;> try exact False.elim hbody
    case path vs₁ es₁ =>
      match vs₁, es₁ with
      | [u₁, v₁], [e₁] =>
        cases hk2 : P.kind c₂ <;> rw [hk2] at hbody <;> try exact False.elim hbody
        case path vs₂ es₂ =>
          match vs₂, es₂ with
          | [u₂, v₂], [e₂] =>
            dsimp only at hbody ⊢
            rcases hbody with ⟨m₁, hm₁, m₂, hm₂, h1, h2⟩ | ⟨m₁, hm₁, m₂, hm₂, h1, h2⟩
            · left; exact ⟨m₂, hm₂, m₁, hm₁, h2.trans Sym2.eq_swap, h1.trans Sym2.eq_swap⟩
            · right; exact ⟨m₁, hm₁, m₂, hm₂, h1.trans Sym2.eq_swap, h2.trans Sym2.eq_swap⟩
          | [], _ | [_], _ | _ :: _ :: _ :: _, _ | [_, _], [] | [_, _], _ :: _ :: _ => exact False.elim hbody
      | [], _ | [_], _ | _ :: _ :: _ :: _, _ | [_, _], [] | [_, _], _ :: _ :: _ => exact False.elim hbody
  have hpairs_uniq : ∀ c₁ c₂ c₃, PairsWith c₁ c₂ → PairsWith c₁ c₃ → c₂ = c₃ := by
    intro c₁ c₂ c₃ h12 h13
    cases hk1 : P.kind c₁
    all_goals try (rcases h12 with ⟨_, _, hb⟩; rw [hk1] at hb; exact False.elim hb)
    case path vs₁ es₁ =>
      match vs₁, es₁ with
      | [u₁, v₁], [e₁] =>
        cases hk2 : P.kind c₂
        all_goals try (rcases h12 with ⟨_, _, hb⟩; rw [hk1, hk2] at hb; exact False.elim hb)
        case path vs₂ es₂ =>
          match vs₂, es₂ with
          | [u₂, v₂], [e₂] =>
            cases hk3 : P.kind c₃
            all_goals try (rcases h13 with ⟨_, _, hb⟩; rw [hk1, hk3] at hb; exact False.elim hb)
            case path vs₃ es₃ =>
              match vs₃, es₃ with
              | [u₃, v₃], [e₃] =>
                have hb12 := h12.2.2; rw [hk1, hk2] at hb12; dsimp only at hb12
                have hb13 := h13.2.2; rw [hk1, hk3] at hb13; dsimp only at hb13
                have h2_mem : u₂ ∈ P.Vc c₂ ∧ v₂ ∈ P.Vc c₂ := by
                  have hok := P.kind_ok c₂; rw [hk2] at hok
                  exact ⟨(hok.2.2.2.2.1 u₂).mpr (by simp), (hok.2.2.2.2.1 v₂).mpr (by simp)⟩
                have h3_mem : u₃ ∈ P.Vc c₃ ∧ v₃ ∈ P.Vc c₃ := by
                  have hok := P.kind_ok c₃; rw [hk3] at hok
                  exact ⟨(hok.2.2.2.2.1 u₃).mpr (by simp), (hok.2.2.2.2.1 v₃).mpr (by simp)⟩
                have hex2 : ∃ m ∈ π, ∃ w ∈ P.Vc c₂, G.ends m = s(u₁, w) := by
                  rcases hb12 with ⟨m₁, hm₁, _, _, h1, _⟩ | ⟨m₁, hm₁, _, _, h1, _⟩
                  · exact ⟨m₁, hm₁, v₂, h2_mem.2, h1⟩
                  · exact ⟨m₁, hm₁, u₂, h2_mem.1, h1⟩
                have hex3 : ∃ m ∈ π, ∃ w ∈ P.Vc c₃, G.ends m = s(u₁, w) := by
                  rcases hb13 with ⟨m₁, hm₁, _, _, h1, _⟩ | ⟨m₁, hm₁, _, _, h1, _⟩
                  · exact ⟨m₁, hm₁, v₃, h3_mem.2, h1⟩
                  · exact ⟨m₁, hm₁, u₃, h3_mem.1, h1⟩
                obtain ⟨mA, hmA, wA, hwA, hA⟩ := hex2
                obtain ⟨mB, hmB, wB, hwB, hB⟩ := hex3
                have hmAB : mA = mB := hpi_uniq u₁ mA hmA mB hmB
                  (hA ▸ Sym2.mem_mk_left _ _) (hB ▸ Sym2.mem_mk_left _ _)
                have hsym := hA.symm.trans (hmAB ▸ hB)
                have hcommon : ∃ w : V, w ∈ P.Vc c₂ ∧ w ∈ P.Vc c₃ := by
                  rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨_, h⟩
                  · exact ⟨wA, hwA, h ▸ hwB⟩
                  · exact absurd (by rw [hA, h]; exact Sym2.mk_isDiag_iff.mpr rfl) (hloop mA)
                obtain ⟨w, hw2, hw3⟩ := hcommon
                by_contra hne
                exact Finset.disjoint_left.mp (P.Vc_disj c₂ c₃ hne) hw2 hw3
              | [], _ | [_], _ | _ :: _ :: _ :: _, _ | [_, _], [] | [_, _], _ :: _ :: _ =>
                rcases h13 with ⟨_, _, hb⟩; rw [hk1, hk3] at hb; exact False.elim hb
          | [], _ | [_], _ | _ :: _ :: _ :: _, _ | [_, _], [] | [_, _], _ :: _ :: _ =>
            rcases h12 with ⟨_, _, hb⟩; rw [hk1, hk2] at hb; exact False.elim hb
      | [], _ | [_], _ | _ :: _ :: _ :: _, _ | [_, _], [] | [_, _], _ :: _ :: _ =>
        rcases h12 with ⟨_, _, hb⟩; rw [hk1] at hb; exact False.elim hb
  let isTwoBad (c : P.Comp) : Prop := ∃ c' : P.Comp, PairsWith c c'
  let isBadPath (c : P.Comp) : Prop :=
    match P.kind c with
    | .path [v₁, _, _, v₄] [_, _, _] => ∃ m ∈ π, G.ends m = s(v₁, v₄)
    | _ => False
  let isOddCyc (c : P.Comp) : Prop :=
    match P.kind c with | .oddCyc _ _ => True | _ => False
  let isNSBPath (c : P.Comp) : Prop :=
    (match P.kind c with | .path _ _ => True | _ => False) ∧ ¬ isTwoBad c ∧ ¬ isBadPath c
  let ordC : P.Comp ≃ Fin (Fintype.card P.Comp) := Fintype.equivFin P.Comp
  let TwoBadPairFin : Finset (P.Comp × P.Comp) :=
    Finset.univ.filter fun p => (ordC p.1).val < (ordC p.2).val ∧ PairsWith p.1 p.2
  have htb_ex : ∀ q : TwoBadPairFin,
      ∃ d : (V × V × V × V) × (E × E × E × E),
        let (v₁, v₂, v₃, v₄) := d.1
        let (m₁, m₂, e₁₂, e₃₄) := d.2
        [v₁, v₂, v₃, v₄].Nodup ∧ [m₁, m₂, e₁₂, e₃₄].Nodup ∧
        P.Vc q.1.1 = {v₁, v₂} ∧ P.Vc q.1.2 = {v₃, v₄} ∧
        P.Ec q.1.1 = {e₁₂} ∧ P.Ec q.1.2 = {e₃₄} ∧
        P.sideC q.1.1 = P.sideC q.1.2 ∧ q.1.1 ≠ q.1.2 ∧
        m₁ ∈ π ∧ m₂ ∈ π ∧ e₁₂ ∈ P.H_plus ∧ e₃₄ ∈ P.H_plus ∧
        G.ends m₁ = s(v₁, v₄) ∧ G.ends m₂ = s(v₂, v₃) ∧
        G.ends e₁₂ = s(v₁, v₂) ∧ G.ends e₃₄ = s(v₃, v₄) := by
    intro q
    rcases (Finset.mem_filter.mp q.2).2.2 with ⟨hne, hside, hbody⟩
    cases hk1 : P.kind q.1.1 <;> rw [hk1] at hbody <;> try exact False.elim hbody
    case path vs₁ es₁ =>
      match vs₁, es₁ with
      | [u₁, v₁], [e₁] =>
        cases hk2 : P.kind q.1.2 <;> rw [hk2] at hbody <;> try exact False.elim hbody
        case path vs₂ es₂ =>
          match vs₂, es₂ with
          | [u₂, v₂], [e₂] =>
            dsimp only at hbody
            have hok1 := P.kind_ok q.1.1; rw [hk1] at hok1
            have hok2 := P.kind_ok q.1.2; rw [hk2] at hok2
            have hVc1 : P.Vc q.1.1 = {u₁, v₁} := by
              ext w; simp only [hok1.2.2.2.2.1 w, List.mem_cons, List.not_mem_nil, or_false,
                Finset.mem_insert, Finset.mem_singleton]
            have hVc2 : P.Vc q.1.2 = {u₂, v₂} := by
              ext w; simp only [hok2.2.2.2.2.1 w, List.mem_cons, List.not_mem_nil, or_false,
                Finset.mem_insert, Finset.mem_singleton]
            have hEc1 : P.Ec q.1.1 = {e₁} := by
              ext f; simp only [hok1.2.2.2.2.2.1 f, List.mem_singleton, Finset.mem_singleton]
            have hEc2 : P.Ec q.1.2 = {e₂} := by
              ext f; simp only [hok2.2.2.2.2.2.1 f, List.mem_singleton, Finset.mem_singleton]
            have he1_ends : G.ends e₁ = s(u₁, v₁) := hok1.2.2.2.2.2.2 0 (by simp) (by simp) (by simp)
            have he2_ends : G.ends e₂ = s(u₂, v₂) := hok2.2.2.2.2.2.2 0 (by simp) (by simp) (by simp)
            have he1_Hp : e₁ ∈ P.H_plus := by
              have h : e₁ ∈ P.Ec q.1.1 := hEc1 ▸ Finset.mem_singleton_self e₁
              rw [P.Ec_eq] at h; exact (Finset.mem_filter.mp h).1
            have he2_Hp : e₂ ∈ P.H_plus := by
              have h : e₂ ∈ P.Ec q.1.2 := hEc2 ▸ Finset.mem_singleton_self e₂
              rw [P.Ec_eq] at h; exact (Finset.mem_filter.mp h).1
            have h12_npi : e₁ ∉ π ∧ e₂ ∉ π := by
              have h1 := he1_Hp; rw [P.H_plus_eq, P.E_H_eq] at h1
              have h2 := he2_Hp; rw [P.H_plus_eq, P.E_H_eq] at h2
              exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1,
                     (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1⟩
            have hdisjV := P.Vc_disj q.1.1 q.1.2 hne
            have hdisjE := P.Ec_disj q.1.1 q.1.2 hne
            have huv1 : u₁ ≠ v₁ := by have := hok1.2.2.1; simp at this; exact this
            have huv2 : u₂ ≠ v₂ := by have := hok2.2.2.1; simp at this; exact this
            have he12_ne : e₁ ≠ e₂ := fun h =>
              Finset.disjoint_left.mp hdisjE (hEc1 ▸ Finset.mem_singleton_self e₁) (hEc2 ▸ h ▸ Finset.mem_singleton_self e₂)
            have hnot_in2 : ∀ x ∈ ({u₁, v₁} : Finset V), x ∉ ({u₂, v₂} : Finset V) := fun x hx h2 =>
              Finset.disjoint_left.mp hdisjV (hVc1 ▸ hx) (hVc2 ▸ h2)
            have hu1_2 : u₁ ≠ u₂ := fun h => hnot_in2 u₁ (by simp) (by simp [h])
            have hu1_v2 : u₁ ≠ v₂ := fun h => hnot_in2 u₁ (by simp) (by simp [h])
            have hv1_2 : v₁ ≠ u₂ := fun h => hnot_in2 v₁ (by simp) (by simp [h])
            have hv1_v2 : v₁ ≠ v₂ := fun h => hnot_in2 v₁ (by simp) (by simp [h])
            rcases hbody with ⟨m₁, hm₁, m₂, hm₂, hm1_e, hm2_e⟩ | ⟨m₁, hm₁, m₂, hm₂, hm1_e, hm2_e⟩
            · have hm12_ne : m₁ ≠ m₂ := fun h => by
                rcases Sym2.eq_iff.mp (hm1_e.symm.trans (h ▸ hm2_e)) with ⟨h', _⟩ | ⟨h', _⟩
                · exact huv1 h'
                · exact hu1_2 h'
              refine ⟨((u₁, v₁, u₂, v₂), (m₁, m₂, e₁, e₂)), ?_, ?_, hVc1, hVc2, hEc1, hEc2,
                hside, hne, hm₁, hm₂, he1_Hp, he2_Hp, hm1_e, hm2_e, he1_ends, he2_ends⟩
              · simp [huv1, hu1_2, hu1_v2, hv1_2, hv1_v2, huv2]
              · have h1 : m₁ ≠ e₁ := fun h => h12_npi.1 (h ▸ hm₁)
                have h2 : m₁ ≠ e₂ := fun h => h12_npi.2 (h ▸ hm₁)
                have h3 : m₂ ≠ e₁ := fun h => h12_npi.1 (h ▸ hm₂)
                have h4 : m₂ ≠ e₂ := fun h => h12_npi.2 (h ▸ hm₂)
                simp [hm12_ne, h1, h2, h3, h4, he12_ne]
            · have hm12_ne : m₁ ≠ m₂ := fun h => by
                rcases Sym2.eq_iff.mp (hm1_e.symm.trans (h ▸ hm2_e)) with ⟨h', _⟩ | ⟨h', _⟩
                · exact huv1 h'
                · exact hu1_v2 h'
              refine ⟨((u₁, v₁, v₂, u₂), (m₁, m₂, e₁, e₂)), ?_, ?_, hVc1,
                by rw [hVc2]; ext x; simp [or_comm], hEc1, hEc2,
                hside, hne, hm₁, hm₂, he1_Hp, he2_Hp, hm1_e, hm2_e, he1_ends, he2_ends.trans Sym2.eq_swap⟩
              · simp [huv1, hu1_2, hu1_v2, hv1_2, hv1_v2, huv2.symm]
              · have h1 : m₁ ≠ e₁ := fun h => h12_npi.1 (h ▸ hm₁)
                have h2 : m₁ ≠ e₂ := fun h => h12_npi.2 (h ▸ hm₁)
                have h3 : m₂ ≠ e₁ := fun h => h12_npi.1 (h ▸ hm₂)
                have h4 : m₂ ≠ e₂ := fun h => h12_npi.2 (h ▸ hm₂)
                simp [hm12_ne, h1, h2, h3, h4, he12_ne]
          | [], _ | [_], _ | _ :: _ :: _ :: _, _ | [_, _], [] | [_, _], _ :: _ :: _ => exact False.elim hbody
      | [], _ | [_], _ | _ :: _ :: _ :: _, _ | [_, _], [] | [_, _], _ :: _ :: _ => exact False.elim hbody
  have htb_cover : ∀ c : P.Comp, isTwoBad c ↔ ∃ q : TwoBadPairFin, c = q.1.1 ∨ c = q.1.2 := by
    intro c; constructor
    · rintro ⟨c', hcc'⟩
      have hne_ord : (ordC c).val ≠ (ordC c').val := fun h => hcc'.1 (ordC.injective (Fin.ext h))
      rcases Nat.lt_or_gt_of_ne hne_ord with hlt | hgt
      · exact ⟨⟨(c, c'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hcc'⟩⟩, Or.inl rfl⟩
      · exact ⟨⟨(c', c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hpairs_symm c c' hcc'⟩⟩, Or.inr rfl⟩
    · rintro ⟨q, rfl | rfl⟩
      · exact ⟨q.1.2, (Finset.mem_filter.mp q.2).2.2⟩
      · exact ⟨q.1.1, hpairs_symm _ _ (Finset.mem_filter.mp q.2).2.2⟩
  have htb_disj : ∀ q₁ q₂ : TwoBadPairFin, q₁ ≠ q₂ →
      Disjoint (P.Vc q₁.1.1 ∪ P.Vc q₁.1.2) (P.Vc q₂.1.1 ∪ P.Vc q₂.1.2) := by
    intro q₁ q₂ hne
    have h1 := (Finset.mem_filter.mp q₁.2).2
    have h2 := (Finset.mem_filter.mp q₂.2).2
    have hc_ne : q₁.1.1 ≠ q₂.1.1 ∧ q₁.1.1 ≠ q₂.1.2 ∧ q₁.1.2 ≠ q₂.1.1 ∧ q₁.1.2 ≠ q₂.1.2 := by
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · exact hne (Subtype.ext (Prod.ext h (hpairs_uniq q₁.1.1 q₁.1.2 q₂.1.2 h1.2 (h ▸ h2.2))))
      · have h' := hpairs_uniq q₁.1.1 q₁.1.2 q₂.1.1 h1.2 (h ▸ hpairs_symm _ _ h2.2)
        rw [h, h'] at h1; omega
      · have h' := hpairs_uniq q₁.1.2 q₁.1.1 q₂.1.2 (hpairs_symm _ _ h1.2) (h ▸ h2.2)
        rw [h, h'] at h1; omega
      · exact hne (Subtype.ext (Prod.ext (hpairs_uniq q₁.1.2 q₁.1.1 q₂.1.1 (hpairs_symm _ _ h1.2) (h ▸ hpairs_symm _ _ h2.2)) h))
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨P.Vc_disj _ _ hc_ne.1, P.Vc_disj _ _ hc_ne.2.1⟩,
           ⟨P.Vc_disj _ _ hc_ne.2.2.1, P.Vc_disj _ _ hc_ne.2.2.2⟩⟩
  have htb_count : (Finset.univ.filter isTwoBad).card = 2 * TwoBadPairFin.card := by
    have heq : (Finset.univ.filter isTwoBad) =
        (Finset.univ : Finset (TwoBadPairFin × Bool)).image fun t => if t.2 then t.1.1.2 else t.1.1.1 := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, htb_cover c]
      constructor
      · rintro ⟨q, rfl | rfl⟩; exact ⟨(q, false), rfl⟩; exact ⟨(q, true), rfl⟩
      · rintro ⟨⟨q, b⟩, rfl⟩; cases b <;> [exact ⟨q, Or.inl rfl⟩; exact ⟨q, Or.inr rfl⟩]
    have hinj : Function.Injective (fun t : TwoBadPairFin × Bool => if t.2 then t.1.1.2 else t.1.1.1) := by
      rintro ⟨q₁, b₁⟩ ⟨q₂, b₂⟩ h; dsimp only at h
      have hq : q₁ = q₂ := by
        by_contra hne; have hdisj := htb_disj q₁ q₂ hne
        cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
        · obtain ⟨v, hv⟩ := P.Vc_ne q₁.1.1
          exact Finset.disjoint_left.mp hdisj (Finset.mem_union_left _ hv) (Finset.mem_union_left _ (h ▸ hv))
        · obtain ⟨v, hv⟩ := P.Vc_ne q₁.1.1
          exact Finset.disjoint_left.mp hdisj (Finset.mem_union_left _ hv) (Finset.mem_union_right _ (h ▸ hv))
        · obtain ⟨v, hv⟩ := P.Vc_ne q₁.1.2
          exact Finset.disjoint_left.mp hdisj (Finset.mem_union_right _ hv) (Finset.mem_union_left _ (h ▸ hv))
        · obtain ⟨v, hv⟩ := P.Vc_ne q₁.1.2
          exact Finset.disjoint_left.mp hdisj (Finset.mem_union_right _ hv) (Finset.mem_union_right _ (h ▸ hv))
      subst hq
      cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
      · rfl
      · exact absurd h (Finset.mem_filter.mp q₁.2).2.2.1
      · exact absurd h.symm (Finset.mem_filter.mp q₁.2).2.2.1
      · rfl
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_coe, Fintype.card_bool, mul_comm]
  have hbp_ex : ∀ c : P.Comp, isBadPath c →
      ∃ d : (V × V × V × V) × (E × E × E × E),
        P.kind c = .path [d.1.1, d.1.2.1, d.1.2.2.1, d.1.2.2.2] [d.2.1, d.2.2.1, d.2.2.2.1] ∧
        d.2.2.2.2 ∈ π ∧ G.ends d.2.2.2.2 = s(d.1.1, d.1.2.2.2) := by
    intro c hc; dsimp only [isBadPath] at hc
    cases hk : P.kind c <;> rw [hk] at hc <;> try exact False.elim hc
    case path vs es =>
      match vs, es with
      | [v₁, v₂, v₃, v₄], [e₁₂, e₂₃, e₃₄] =>
        obtain ⟨m, hm, hm_e⟩ := hc
        exact ⟨((v₁, v₂, v₃, v₄), (e₁₂, e₂₃, e₃₄, m)), rfl, hm, hm_e⟩
      | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | _ :: _ :: _ :: _ :: _ :: _, _
      | [_, _, _, _], [] | [_, _, _, _], [_] | [_, _, _, _], [_, _] | [_, _, _, _], _ :: _ :: _ :: _ :: _ =>
        exact False.elim hc
  have hoc_ex : ∀ c : P.Comp, isOddCyc c → ∃ p : List V × List E, P.kind c = .oddCyc p.1 p.2 := by
    intro c hc; dsimp only [isOddCyc] at hc
    cases hk : P.kind c <;> rw [hk] at hc <;> try exact False.elim hc
    exact ⟨⟨_, _⟩, rfl⟩
  let badAll : Finset P.Comp := Finset.univ.filter fun c => isBadPath c ∨ isOddCyc c
  let markedComp : Option P.Comp :=
    if h : badAll.card % 2 = 1 then
      some (Finset.card_pos.mp (by omega) : badAll.Nonempty).choose
    else none
  have hmarked_mem : ∀ c : P.Comp, markedComp = some c → isBadPath c ∨ isOddCyc c := by
    intro c hm; dsimp only [markedComp] at hm
    by_cases hodd : badAll.card % 2 = 1
    · simp only [hodd, ↓reduceDIte] at hm
      rw [← Option.some.inj hm]
      exact (Finset.mem_filter.mp (Finset.card_pos.mp (by omega) : badAll.Nonempty).choose_spec).2
    · simp only [hodd, ↓reduceDIte] at hm; cases hm
  have hmarked_par : (if markedComp.isSome then 1 else 0) = badAll.card % 2 := by
    dsimp only [markedComp]
    by_cases hodd : badAll.card % 2 = 1
    · simp [hodd]
    · simp [hodd]; omega
  let UnmarkedBPFin : Finset P.Comp := Finset.univ.filter fun c => isBadPath c ∧ some c ≠ markedComp
  let UnmarkedOCFin : Finset P.Comp := Finset.univ.filter fun c => isOddCyc c ∧ some c ≠ markedComp
  let E_NSB : Finset E := P.H_plus.filter fun e => ∃ c : P.Comp, isNSBPath c ∧ e ∈ P.Ec c
  let MidNSB : Finset V := S.filter fun v => (E_NSB.filter fun e => v ∈ G.ends e).card = 2
  exact
    { PairsWith := PairsWith, isTwoBad := isTwoBad, isBadPath := isBadPath,
      isOddCyc := isOddCyc, isNSBPath := isNSBPath,
      PairsWith_iff := fun _ _ => Iff.rfl, isTwoBad_iff := fun _ => Iff.rfl,
      isBadPath_iff := fun _ => Iff.rfl, isOddCyc_iff := fun _ => Iff.rfl,
      isNSBPath_iff := fun _ => Iff.rfl,
      TwoBadPairFin := TwoBadPairFin,
      tbV1 := fun q => (htb_ex q).choose.1.1, tbV2 := fun q => (htb_ex q).choose.1.2.1,
      tbV3 := fun q => (htb_ex q).choose.1.2.2.1, tbV4 := fun q => (htb_ex q).choose.1.2.2.2,
      tbM1 := fun q => (htb_ex q).choose.2.1, tbM2 := fun q => (htb_ex q).choose.2.2.1,
      tbE12 := fun q => (htb_ex q).choose.2.2.2.1, tbE34 := fun q => (htb_ex q).choose.2.2.2.2,
      tbSpec := fun q => (htb_ex q).choose_spec, tbCover := htb_cover,
      tbDisj := htb_disj, tbCount := by convert htb_count,
      bpData := fun c hc => (hbp_ex c hc).choose, bpSpec := fun c hc => (hbp_ex c hc).choose_spec,
      ocData := fun c hc => (hoc_ex c hc).choose, ocSpec := fun c hc => (hoc_ex c hc).choose_spec,
      badAll := badAll, badAll_eq := by ext c; simp [badAll], markedComp := markedComp,
      marked_mem := hmarked_mem, marked_par := hmarked_par,
      UnmarkedBPFin := UnmarkedBPFin, UnmarkedBPFin_eq := by ext c; simp [UnmarkedBPFin],
      UnmarkedOCFin := UnmarkedOCFin, UnmarkedOCFin_eq := by ext c; simp [UnmarkedOCFin],
      E_NSB := E_NSB, E_NSB_eq := by ext e; simp [E_NSB],
      MidNSB := MidNSB, MidNSB_eq := by ext v; simp [MidNSB] }

/-- Clean output of Petersen's balanced edge partition on `H_aux` for a single component `S`. -/
private structure BalancedAuxOutput (G : Multigraph V E) (hloop : G.IsLoopless) (π : Finset E)
    (V₁ : Finset V) (S : Finset V) (P : HPlusPartition G hloop π V₁ S)
    (D : AuxSetup G hloop π V₁ S P) where
  F₁_cut : Finset E
  F₂_cut : Finset E
  F₁_nsb : Finset E
  F₂_nsb : Finset E
  tbB1 : D.TwoBadPairFin → Bool
  tbB2 : D.TwoBadPairFin → Bool
  bpB : D.UnmarkedBPFin → Bool
  F1_cut_sub : F₁_cut ⊆ P.H_minus
  F2_cut_eq : F₂_cut = P.H_minus \ F₁_cut
  F1_nsb_sub : F₁_nsb ⊆ D.E_NSB
  F2_nsb_eq : F₂_nsb = D.E_NSB \ F₁_nsb
  mid_bal : ∀ v ∈ D.MidNSB,
    (F₁_nsb.filter fun e => v ∈ G.ends e).card = 1 ∧
    (F₂_nsb.filter fun e => v ∈ G.ends e).card = 1
  -- Exact cut/NSB degrees at every `v : S` by component kind:
  deg_iso : ∀ (v : S), (match P.kind (P.compOf v) with | .iso _ => True | _ => False) →
    (F₁_cut.filter fun e => v.1 ∈ G.ends e).card = 2 ∧
    (F₂_cut.filter fun e => v.1 ∈ G.ends e).card = 2
  deg_twoCyc : ∀ (v : S), (match P.kind (P.compOf v) with | .twoCyc _ _ _ _ => True | _ => False) →
    (F₁_cut.filter fun e => v.1 ∈ G.ends e).card = 1 ∧
    (F₂_cut.filter fun e => v.1 ∈ G.ends e).card = 1
  deg_evenCyc : ∀ (v : S), (match P.kind (P.compOf v) with | .evenCyc _ _ => True | _ => False) →
    (F₁_cut.filter fun e => v.1 ∈ G.ends e).card = 1 ∧
    (F₂_cut.filter fun e => v.1 ∈ G.ends e).card = 1
  deg_unmarkedOC : ∀ (v : S), D.isOddCyc (P.compOf v) → some (P.compOf v) ≠ D.markedComp →
    (F₁_cut.filter fun e => v.1 ∈ G.ends e).card = 1 ∧
    (F₂_cut.filter fun e => v.1 ∈ G.ends e).card = 1
  deg_markedOC : ∀ (v : S) (hoc : D.isOddCyc (P.compOf v)), some (P.compOf v) = D.markedComp →
    let vs := (D.ocData (P.compOf v) hoc).1
    have hlen : 0 < vs.length := by
      have hok := P.kind_ok (P.compOf v); rw [D.ocSpec _ hoc] at hok
      have h3 : 3 ≤ vs.length := hok.1; omega
    if v.1 = vs[0]'hlen then
      if P.sideC (P.compOf v) then
        (F₁_cut.filter fun e => v.1 ∈ G.ends e).card = 2 ∧ (F₂_cut.filter fun e => v.1 ∈ G.ends e).card = 0
      else
        (F₁_cut.filter fun e => v.1 ∈ G.ends e).card = 0 ∧ (F₂_cut.filter fun e => v.1 ∈ G.ends e).card = 2
    else
      (F₁_cut.filter fun e => v.1 ∈ G.ends e).card = 1 ∧ (F₂_cut.filter fun e => v.1 ∈ G.ends e).card = 1
  deg_twoBad : ∀ q : D.TwoBadPairFin,
    ((F₁_cut.filter fun e => D.tbV1 q ∈ G.ends e).card = (if tbB1 q then 1 else 2) ∧
     (F₂_cut.filter fun e => D.tbV1 q ∈ G.ends e).card = (if tbB1 q then 2 else 1)) ∧
    ((F₁_cut.filter fun e => D.tbV3 q ∈ G.ends e).card = (if tbB1 q then 2 else 1) ∧
     (F₂_cut.filter fun e => D.tbV3 q ∈ G.ends e).card = (if tbB1 q then 1 else 2)) ∧
    ((F₁_cut.filter fun e => D.tbV2 q ∈ G.ends e).card = (if tbB2 q then 1 else 2) ∧
     (F₂_cut.filter fun e => D.tbV2 q ∈ G.ends e).card = (if tbB2 q then 2 else 1)) ∧
    ((F₁_cut.filter fun e => D.tbV4 q ∈ G.ends e).card = (if tbB2 q then 2 else 1) ∧
     (F₂_cut.filter fun e => D.tbV4 q ∈ G.ends e).card = (if tbB2 q then 1 else 2))
  deg_unmarkedBP : ∀ p : D.UnmarkedBPFin,
    let hc : D.isBadPath p.1 := (D.mem_UnmarkedBP p).1
    let d := D.bpData p.1 hc
    ((F₁_cut.filter fun e => d.1.1 ∈ G.ends e).card = (if bpB p then 1 else 2) ∧
     (F₂_cut.filter fun e => d.1.1 ∈ G.ends e).card = (if bpB p then 2 else 1)) ∧
    ((F₁_cut.filter fun e => d.1.2.1 ∈ G.ends e).card = 1 ∧
     (F₂_cut.filter fun e => d.1.2.1 ∈ G.ends e).card = 1) ∧
    ((F₁_cut.filter fun e => d.1.2.2.1 ∈ G.ends e).card = 1 ∧
     (F₂_cut.filter fun e => d.1.2.2.1 ∈ G.ends e).card = 1) ∧
    ((F₁_cut.filter fun e => d.1.2.2.2 ∈ G.ends e).card = (if bpB p then 2 else 1) ∧
     (F₂_cut.filter fun e => d.1.2.2.2 ∈ G.ends e).card = (if bpB p then 1 else 2))
  deg_markedBP : ∀ (c : P.Comp) (hc : D.isBadPath c), some c = D.markedComp →
    let d := D.bpData c hc
    ((F₁_cut.filter fun e => d.1.1 ∈ G.ends e).card = (if P.sideC c then 2 else 1) ∧
     (F₂_cut.filter fun e => d.1.1 ∈ G.ends e).card = (if P.sideC c then 1 else 2)) ∧
    ((F₁_cut.filter fun e => d.1.2.1 ∈ G.ends e).card = 1 ∧
     (F₂_cut.filter fun e => d.1.2.1 ∈ G.ends e).card = 1) ∧
    ((F₁_cut.filter fun e => d.1.2.2.1 ∈ G.ends e).card = 1 ∧
     (F₂_cut.filter fun e => d.1.2.2.1 ∈ G.ends e).card = 1) ∧
    ((F₁_cut.filter fun e => d.1.2.2.2 ∈ G.ends e).card = (if P.sideC c then 2 else 1) ∧
     (F₂_cut.filter fun e => d.1.2.2.2 ∈ G.ends e).card = (if P.sideC c then 1 else 2))
  deg_nsb : ∀ (v : S), D.isNSBPath (P.compOf v) →
    if v.1 ∈ D.MidNSB then
      (F₁_cut.filter fun e => v.1 ∈ G.ends e).card = 1 ∧
      (F₂_cut.filter fun e => v.1 ∈ G.ends e).card = 1
    else
      (F₁_cut.filter fun e => v.1 ∈ G.ends e).card + (F₁_nsb.filter fun e => v.1 ∈ G.ends e).card = 2 ∧
      (F₂_cut.filter fun e => v.1 ∈ G.ends e).card + (F₂_nsb.filter fun e => v.1 ∈ G.ends e).card = 2

section BuildBalancedAux

open scoped Classical

private abbrev AuxV {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E} {V₁ S : Finset V}
    {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P) :=
  S ⊕ (D.TwoBadPairFin × Bool) ⊕ D.UnmarkedBPFin ⊕ D.MidNSB

private abbrev AuxE {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E} {V₁ S : Finset V}
    {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P) :=
  P.H_minus ⊕ D.E_NSB ⊕ (D.TwoBadPairFin × Bool × Bool) ⊕
  (D.UnmarkedBPFin × Bool) ⊕ { _u : Unit // D.markedComp.isSome }

private lemma aux_Hm_S {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E} {V₁ S : Finset V}
    {P : HPlusPartition G hloop π V₁ S} (_D : AuxSetup G hloop π V₁ S P)
    (e : P.H_minus) : ∀ w ∈ G.ends e.1, w ∈ S := by
  have h1 := (Finset.mem_filter.mp (Eq.mp (congrArg (e.1 ∈ ·) P.H_minus_eq) e.2)).1
  exact (Finset.mem_filter.mp (Eq.mp (congrArg (e.1 ∈ ·) P.E_H_eq) h1)).2.2

private lemma aux_NSB_S {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E} {V₁ S : Finset V}
    {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P)
    (e : D.E_NSB) : ∀ w ∈ G.ends e.1, w ∈ S := by
  have h1 := (Finset.mem_filter.mp (Eq.mp (congrArg (e.1 ∈ ·) D.E_NSB_eq) e.2)).1
  have h2 := (Finset.mem_filter.mp (Eq.mp (congrArg (e.1 ∈ ·) P.H_plus_eq) h1)).1
  exact (Finset.mem_filter.mp (Eq.mp (congrArg (e.1 ∈ ·) P.E_H_eq) h2)).2.2

private def auxMapNSB {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E} {V₁ S : Finset V}
    {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P) (v : S) : AuxV D :=
  if hv : v.1 ∈ D.MidNSB then Sum.inr (Sum.inr (Sum.inr ⟨v.1, hv⟩)) else Sum.inl v

private lemma auxMapNSB_inj {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E} {V₁ S : Finset V}
    {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P) :
    Function.Injective (auxMapNSB D) := by
  intro a b hab
  dsimp only [auxMapNSB] at hab
  split_ifs at hab
  · injection hab with h; injection h with h; injection h with h
    exact Subtype.ext (congrArg (Subtype.val : D.MidNSB → V) h)
  · exact Sum.inl.inj hab

private def auxTbEnd {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E} {V₁ S : Finset V}
    {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P)
    (q : D.TwoBadPairFin) (b₁ b₂ : Bool) : S :=
  match b₁, b₂ with
  | false, false => ⟨D.tbV1 q, P.Vc_sub q.1.1 ((D.tbSpec q).2.2.1 ▸ by simp)⟩
  | false, true  => ⟨D.tbV3 q, P.Vc_sub q.1.2 ((D.tbSpec q).2.2.2.1 ▸ by simp)⟩
  | true,  false => ⟨D.tbV2 q, P.Vc_sub q.1.1 ((D.tbSpec q).2.2.1 ▸ by simp)⟩
  | true,  true  => ⟨D.tbV4 q, P.Vc_sub q.1.2 ((D.tbSpec q).2.2.2.1 ▸ by simp)⟩

private def auxBpEnd {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E} {V₁ S : Finset V}
    {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P)
    (c : P.Comp) (hc : D.isBadPath c) (b : Bool) : S :=
  let d := D.bpData c hc
  have hok := P.kind_ok c
  have hk := (D.bpSpec c hc).1
  if b then ⟨d.1.2.2.2, P.Vc_sub c (by rw [hk] at hok; exact (hok.2.2.2.2.1 _).mpr (by simp [d]))⟩
  else ⟨d.1.1, P.Vc_sub c (by rw [hk] at hok; exact (hok.2.2.2.2.1 _).mpr (by simp [d]))⟩

private def auxOcStart {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E} {V₁ S : Finset V}
    {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P)
    (c : P.Comp) (hc : D.isOddCyc c) : S :=
  let vs := (D.ocData c hc).1
  have hk := D.ocSpec c hc
  have hok := P.kind_ok c
  have hlen : 3 ≤ vs.length := by rw [hk] at hok; exact hok.1
  ⟨vs[0]'(by omega), P.Vc_sub c (by rw [hk] at hok; exact (hok.2.2.2.2.2.1 _).mpr (List.getElem_mem _))⟩

private noncomputable def auxMarkedEnds {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P)
    (hm : D.markedComp.isSome) : Sym2 (AuxV D) := by
  classical
  exact
    let c_m := D.markedComp.get hm
    if hbp : D.isBadPath c_m then
      s(Sum.inl (auxBpEnd D c_m hbp false), Sum.inl (auxBpEnd D c_m hbp true))
    else
      have hoc : D.isOddCyc c_m := (D.marked_mem c_m (Option.some_get hm).symm).resolve_left hbp
      s(Sum.inl (auxOcStart D c_m hoc), Sum.inl (auxOcStart D c_m hoc))

private lemma aux_unmarkedBP_prop {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P)
    (p : D.UnmarkedBPFin) :
    D.isBadPath p.1 ∧ some p.1 ≠ D.markedComp := D.mem_UnmarkedBP p

private lemma aux_midNSB_prop {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P)
    (u : D.MidNSB) :
    u.1 ∈ S ∧ (D.E_NSB.filter fun e => u.1 ∈ G.ends e).card = 2 := D.mem_MidNSB u

private noncomputable def auxGraph {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P) :
    Multigraph (AuxV D) (AuxE D) :=
  { ends := fun e => match e with
      | Sum.inl e' => (sym2Subtype (G.ends e'.1) (aux_Hm_S D e')).map Sum.inl
      | Sum.inr (Sum.inl e') => (sym2Subtype (G.ends e'.1) (aux_NSB_S D e')).map (auxMapNSB D)
      | Sum.inr (Sum.inr (Sum.inl (q, b₁, b₂))) =>
          s(Sum.inr (Sum.inl (q, b₁)), Sum.inl (auxTbEnd D q b₁ b₂))
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, b)))) =>
          s(Sum.inr (Sum.inr (Sum.inl p)),
            Sum.inl (auxBpEnd D p.1 (aux_unmarkedBP_prop D p).1 b))
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨_, hm⟩))) => auxMarkedEnds D hm }

private lemma auxTbEnd_inj {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P) :
    Function.Injective (fun t : D.TwoBadPairFin × Bool × Bool => auxTbEnd D t.1 t.2.1 t.2.2) := by
  rintro ⟨q₁, a₁, a₂⟩ ⟨q₂, b₁, b₂⟩ heq
  have hv_eq : (auxTbEnd D q₁ a₁ a₂).1 = (auxTbEnd D q₂ b₁ b₂).1 := congrArg Subtype.val heq
  have hq_eq : q₁ = q₂ := by
    by_contra hne
    have h1 : (auxTbEnd D q₁ a₁ a₂).1 ∈ P.Vc q₁.1.1 ∪ P.Vc q₁.1.2 := by
      have hs := D.tbSpec q₁
      cases a₁ <;> cases a₂ <;> simp [auxTbEnd, hs.2.2.1, hs.2.2.2.1]
    have h2 : (auxTbEnd D q₂ b₁ b₂).1 ∈ P.Vc q₂.1.1 ∪ P.Vc q₂.1.2 := by
      have hs := D.tbSpec q₂
      cases b₁ <;> cases b₂ <;> simp [auxTbEnd, hs.2.2.1, hs.2.2.2.1]
    exact Finset.disjoint_left.mp (D.tbDisj q₁ q₂ hne) h1 (hv_eq ▸ h2)
  subst hq_eq
  have hnd := (D.tbSpec q₁).1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> dsimp only [auxTbEnd] at hv_eq <;>
    first | rfl | exact absurd hv_eq hnd.1.1 | exact absurd hv_eq hnd.1.2.1 |
      exact absurd hv_eq hnd.1.2.2 | exact absurd hv_eq.symm hnd.1.1 |
      exact absurd hv_eq.symm hnd.1.2.1 | exact absurd hv_eq.symm hnd.1.2.2 |
      exact absurd hv_eq hnd.2.1.1 | exact absurd hv_eq hnd.2.1.2 |
      exact absurd hv_eq.symm hnd.2.1.1 | exact absurd hv_eq.symm hnd.2.1.2 |
      exact absurd hv_eq hnd.2.2.1 | exact absurd hv_eq.symm hnd.2.2.1

private lemma auxBpEnd_inj {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P) :
    Function.Injective (fun t : D.UnmarkedBPFin × Bool =>
      auxBpEnd D t.1.1 (aux_unmarkedBP_prop D t.1).1 t.2) := by
  rintro ⟨p₁, b₁⟩ ⟨p₂, b₂⟩ heq
  have hv_eq : (auxBpEnd D p₁.1 (aux_unmarkedBP_prop D p₁).1 b₁).1 =
      (auxBpEnd D p₂.1 (aux_unmarkedBP_prop D p₂).1 b₂).1 :=
    congrArg Subtype.val heq
  have hp_eq : p₁ = p₂ := by
    apply Subtype.ext; by_contra hne
    have h1 : (auxBpEnd D p₁.1 (aux_unmarkedBP_prop D p₁).1 b₁).1 ∈ P.Vc p₁.1 := by
      dsimp only [auxBpEnd]; have hok := P.kind_ok p₁.1
      rw [(D.bpSpec p₁.1 (aux_unmarkedBP_prop D p₁).1).1] at hok; split_ifs <;> exact (hok.2.2.2.2.1 _).mpr (by simp)
    have h2 : (auxBpEnd D p₂.1 (aux_unmarkedBP_prop D p₂).1 b₂).1 ∈ P.Vc p₂.1 := by
      dsimp only [auxBpEnd]; have hok := P.kind_ok p₂.1
      rw [(D.bpSpec p₂.1 (aux_unmarkedBP_prop D p₂).1).1] at hok; split_ifs <;> exact (hok.2.2.2.2.1 _).mpr (by simp)
    exact Finset.disjoint_left.mp (P.Vc_disj p₁.1 p₂.1 hne) h1 (hv_eq ▸ h2)
  subst hp_eq
  cases b₁ <;> cases b₂
  · rfl
  · exfalso
    have hok := P.kind_ok p₁.1; rw [(D.bpSpec p₁.1 (aux_unmarkedBP_prop D p₁).1).1] at hok
    have hnd := hok.2.2.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    dsimp only [auxBpEnd] at hv_eq; simp only [Bool.false_eq_true, ↓reduceIte] at hv_eq
    exact hnd.1.2.2 hv_eq
  · exfalso
    have hok := P.kind_ok p₁.1; rw [(D.bpSpec p₁.1 (aux_unmarkedBP_prop D p₁).1).1] at hok
    have hnd := hok.2.2.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    dsimp only [auxBpEnd] at hv_eq; simp only [Bool.false_eq_true, ↓reduceIte] at hv_eq
    exact hnd.1.2.2 hv_eq.symm
  · rfl

private lemma aux_deg_split {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P)
    (A : Finset (AuxE D)) (x : AuxV D) :
    (auxGraph D).subLoopDegree A x =
    (∑ e : P.H_minus, if Sum.inl e ∈ A then (auxGraph D).incCount x (Sum.inl e) else 0) +
    (∑ e : D.E_NSB, if Sum.inr (Sum.inl e) ∈ A then (auxGraph D).incCount x (Sum.inr (Sum.inl e)) else 0) +
    (∑ e : D.TwoBadPairFin × Bool × Bool,
      if Sum.inr (Sum.inr (Sum.inl e)) ∈ A then (auxGraph D).incCount x (Sum.inr (Sum.inr (Sum.inl e))) else 0) +
    (∑ e : D.UnmarkedBPFin × Bool,
      if Sum.inr (Sum.inr (Sum.inr (Sum.inl e))) ∈ A then
        (auxGraph D).incCount x (Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))) else 0) +
    (∑ e : { _u : Unit // D.markedComp.isSome },
      if Sum.inr (Sum.inr (Sum.inr (Sum.inr e))) ∈ A then
        (auxGraph D).incCount x (Sum.inr (Sum.inr (Sum.inr (Sum.inr e)))) else 0) := by
  classical
  unfold Multigraph.subLoopDegree
  rw [← Finset.univ_inter A, ← Finset.sum_ite_mem]
  simp only [Finset.univ_inter]
  dsimp only [AuxE]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  omega

private lemma aux_inc_Hm {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P)
    (x : AuxV D) (e : P.H_minus) :
    (auxGraph D).incCount x (Sum.inl e) =
    match x with
    | Sum.inl v => if v.1 ∈ G.ends e.1 then 1 else 0
    | _ => 0 := by
  classical
  set s' := sym2Subtype (G.ends e.1) (aux_Hm_S D e)
  have hmap : s'.map Subtype.val = G.ends e.1 := sym2Subtype_map_val (G.ends e.1) (aux_Hm_S D e)
  induction hs : s' using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := fun h => hloop e.1 (by rw [← hmap, hs, h]; exact Sym2.mk_isDiag_iff.mpr rfl)
    have he_ends : G.ends e.1 = s(a.1, b.1) := by rw [← hmap, hs]; rfl
    have haux_e : (auxGraph D).ends (Sum.inl e) = s(Sum.inl a, Sum.inl b) := by
      change s'.map Sum.inl = _; rw [hs]; rfl
    rw [(auxGraph D).incCount_eq_ends x (Sum.inl a) (Sum.inl b) (Sum.inl e) haux_e]
    cases x with
    | inl v =>
      dsimp only
      simp only [he_ends, Sym2.mem_iff]
      have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      by_cases hva : a = v <;> by_cases hvb : b = v
      · exact absurd (hva.trans hvb.symm) hab
      · subst hva; simp [hab', hvb]
      · subst hvb; simp [hab'.symm, hva]
      · have h1 : v.1 ≠ a.1 := fun h => hva (Subtype.ext h.symm)
        have h2 : v.1 ≠ b.1 := fun h => hvb (Subtype.ext h.symm)
        simp [hva, hvb, h1, h2]
    | inr _ => simp

private lemma aux_inc_NSB {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P)
    (x : AuxV D) (e : D.E_NSB) :
    (auxGraph D).incCount x (Sum.inr (Sum.inl e)) =
    match x with
    | Sum.inl v => if v.1 ∈ G.ends e.1 ∧ v.1 ∉ D.MidNSB then 1 else 0
    | Sum.inr (Sum.inr (Sum.inr u)) => if u.1 ∈ G.ends e.1 then 1 else 0
    | _ => 0 := by
  classical
  set s' := sym2Subtype (G.ends e.1) (aux_NSB_S D e)
  have hmap : s'.map Subtype.val = G.ends e.1 := sym2Subtype_map_val (G.ends e.1) (aux_NSB_S D e)
  induction hs : s' using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := fun h => hloop e.1 (by rw [← hmap, hs, h]; exact Sym2.mk_isDiag_iff.mpr rfl)
    have he_ends : G.ends e.1 = s(a.1, b.1) := by rw [← hmap, hs]; rfl
    have haux_e : (auxGraph D).ends (Sum.inr (Sum.inl e)) = s(auxMapNSB D a, auxMapNSB D b) := by
      change s'.map (auxMapNSB D) = _; rw [hs]; rfl
    rw [(auxGraph D).incCount_eq_ends x (auxMapNSB D a) (auxMapNSB D b) (Sum.inr (Sum.inl e)) haux_e]
    cases x with
    | inl v =>
      dsimp only
      have hiff : ∀ w : S, auxMapNSB D w = Sum.inl v ↔ w = v ∧ v.1 ∉ D.MidNSB := fun w => by
        dsimp only [auxMapNSB]
        by_cases hw : w.1 ∈ D.MidNSB
        · rw [dite_eq_left_of_eq_true (eq_true hw)]
          exact ⟨fun h => (by cases h), fun ⟨h1, h2⟩ => absurd (h1 ▸ hw) h2⟩
        · rw [dite_eq_right_of_eq_false (eq_false hw)]
          exact ⟨fun h => by have := Sum.inl.inj h; subst this; exact ⟨rfl, hw⟩, fun ⟨h1, _⟩ => by rw [h1]⟩
      simp only [he_ends, Sym2.mem_iff]
      by_cases hvM : v.1 ∈ D.MidNSB
      · have h1 : auxMapNSB D a ≠ Sum.inl v := fun h => ((hiff a).mp h).2 hvM
        have h2 : auxMapNSB D b ≠ Sum.inl v := fun h => ((hiff b).mp h).2 hvM
        simp [hvM, h1, h2]
      · by_cases hva : a = v
        · subst hva
          have h1 : auxMapNSB D a = Sum.inl a := (hiff a).mpr ⟨rfl, hvM⟩
          have h2 : auxMapNSB D b ≠ Sum.inl a := fun h => hab ((hiff b).mp h).1.symm
          simp [hvM, h1, h2]
        · by_cases hvb : b = v
          · subst hvb
            have h1 : auxMapNSB D a ≠ Sum.inl b := fun h => hva ((hiff a).mp h).1
            have h2 : auxMapNSB D b = Sum.inl b := (hiff b).mpr ⟨rfl, hvM⟩
            simp [hvM, h1, h2]
          · have h1 : auxMapNSB D a ≠ Sum.inl v := fun h => hva ((hiff a).mp h).1
            have h2 : auxMapNSB D b ≠ Sum.inl v := fun h => hvb ((hiff b).mp h).1
            have ha' : v.1 ≠ a.1 := fun h => hva (Subtype.ext h.symm)
            have hb' : v.1 ≠ b.1 := fun h => hvb (Subtype.ext h.symm)
            simp [hvM, h1, h2, ha', hb']
    | inr x' => cases x' with
      | inl qb =>
        have h1 : ∀ w : S, auxMapNSB D w ≠ Sum.inr (Sum.inl qb) := fun w h => by
          dsimp only [auxMapNSB] at h; by_cases hw : w.1 ∈ D.MidNSB <;> simp [hw] at h
        simp [h1]
      | inr x'' => cases x'' with
        | inl p =>
          have h1 : ∀ w : S, auxMapNSB D w ≠ Sum.inr (Sum.inr (Sum.inl p)) := fun w h => by
            dsimp only [auxMapNSB] at h; by_cases hw : w.1 ∈ D.MidNSB <;> simp [hw] at h
          simp [h1]
        | inr u =>
          dsimp only
          have hiff : ∀ w : S, auxMapNSB D w = Sum.inr (Sum.inr (Sum.inr u)) ↔ u.1 = w.1 := fun w => by
            dsimp only [auxMapNSB]
            by_cases hw : w.1 ∈ D.MidNSB
            · rw [dite_eq_left_of_eq_true (eq_true hw)]
              constructor
              · intro h; exact (congrArg (Subtype.val : D.MidNSB → V) (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))).symm
              · intro h; congr 3; exact Subtype.ext h.symm
            · rw [dite_eq_right_of_eq_false (eq_false hw)]
              exact ⟨fun h => (by cases h), fun h => absurd (h ▸ u.2) hw⟩
          simp only [he_ends, Sym2.mem_iff]
          have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
          by_cases hua : u.1 = a.1
          · have h1 := (hiff a).mpr hua
            have h2 : auxMapNSB D b ≠ Sum.inr (Sum.inr (Sum.inr u)) := fun h =>
              hab' (hua.symm.trans ((hiff b).mp h))
            simp [hua, h1, h2]
          · by_cases hub : u.1 = b.1
            · have h1 : auxMapNSB D a ≠ Sum.inr (Sum.inr (Sum.inr u)) := fun h => hua ((hiff a).mp h)
              have h2 := (hiff b).mpr hub
              simp [hub, h1, h2]
            · have h1 : auxMapNSB D a ≠ Sum.inr (Sum.inr (Sum.inr u)) := fun h => hua ((hiff a).mp h)
              have h2 : auxMapNSB D b ≠ Sum.inr (Sum.inr (Sum.inr u)) := fun h => hub ((hiff b).mp h)
              simp [hua, hub, h1, h2]

private lemma aux_inc_marked_inr {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P)
    (x' : (D.TwoBadPairFin × Bool) ⊕ D.UnmarkedBPFin ⊕ D.MidNSB)
    (e : { _u : Unit // D.markedComp.isSome }) :
    (auxGraph D).incCount (Sum.inr x') (Sum.inr (Sum.inr (Sum.inr (Sum.inr e)))) = 0 := by
  classical
  rcases e with ⟨_, hm⟩
  change (auxGraph D).incCount (Sum.inr x') (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(), hm⟩)))) = 0
  have he : (auxGraph D).ends (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(), hm⟩)))) = auxMarkedEnds D hm := rfl
  dsimp only [auxMarkedEnds] at he
  by_cases hbp : D.isBadPath (D.markedComp.get hm)
  · rw [dite_eq_left_of_eq_true (eq_true hbp)] at he
    rw [(auxGraph D).incCount_eq_ends _ _ _ _ he]; simp
  · rw [dite_eq_right_of_eq_false (eq_false hbp)] at he
    rw [(auxGraph D).incCount_eq_ends _ _ _ _ he]; simp

private lemma aux_deg_tb {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P)
    (A : Finset (AuxE D)) (q : D.TwoBadPairFin) (b : Bool) :
    (auxGraph D).subLoopDegree A (Sum.inr (Sum.inl (q, b))) =
    (if Sum.inr (Sum.inr (Sum.inl (q, b, false))) ∈ A then 1 else 0) +
    (if Sum.inr (Sum.inr (Sum.inl (q, b, true))) ∈ A then 1 else 0) := by
  classical
  rw [aux_deg_split D A (Sum.inr (Sum.inl (q, b)))]
  have h1 : (∑ e : P.H_minus, if Sum.inl e ∈ A then (auxGraph D).incCount (Sum.inr (Sum.inl (q, b))) (Sum.inl e) else 0) = 0 :=
    Finset.sum_eq_zero fun e _ => by rw [aux_inc_Hm]; simp
  have h2 : (∑ e : D.E_NSB, if Sum.inr (Sum.inl e) ∈ A then (auxGraph D).incCount (Sum.inr (Sum.inl (q, b))) (Sum.inr (Sum.inl e)) else 0) = 0 :=
    Finset.sum_eq_zero fun e _ => by rw [aux_inc_NSB]; simp
  have h4 : (∑ e : D.UnmarkedBPFin × Bool,
      if Sum.inr (Sum.inr (Sum.inr (Sum.inl e))) ∈ A then
        (auxGraph D).incCount (Sum.inr (Sum.inl (q, b))) (Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))) else 0) = 0 :=
    Finset.sum_eq_zero fun ⟨p, b'⟩ _ => by rw [(auxGraph D).incCount_eq_ends _ _ _ _ rfl]; simp
  have h5 : (∑ e : { _u : Unit // D.markedComp.isSome },
      if Sum.inr (Sum.inr (Sum.inr (Sum.inr e))) ∈ A then
        (auxGraph D).incCount (Sum.inr (Sum.inl (q, b))) (Sum.inr (Sum.inr (Sum.inr (Sum.inr e)))) else 0) = 0 :=
    Finset.sum_eq_zero fun e _ => by rw [aux_inc_marked_inr]; simp
  rw [h1, h2, h4, h5]
  have h3 : (∑ e : D.TwoBadPairFin × Bool × Bool,
      if Sum.inr (Sum.inr (Sum.inl e)) ∈ A then (auxGraph D).incCount (Sum.inr (Sum.inl (q, b))) (Sum.inr (Sum.inr (Sum.inl e))) else 0) =
      (if Sum.inr (Sum.inr (Sum.inl (q, b, false))) ∈ A then 1 else 0) +
      (if Sum.inr (Sum.inr (Sum.inl (q, b, true))) ∈ A then 1 else 0) := by
    have hterm : ∀ e : D.TwoBadPairFin × Bool × Bool,
        (if Sum.inr (Sum.inr (Sum.inl e)) ∈ A then (auxGraph D).incCount (Sum.inr (Sum.inl (q, b))) (Sum.inr (Sum.inr (Sum.inl e))) else 0) =
        if e = (q, b, false) ∨ e = (q, b, true) then
          (if Sum.inr (Sum.inr (Sum.inl e)) ∈ A then 1 else 0) else 0 := by
      rintro ⟨q', b₁, b₂⟩
      rw [(auxGraph D).incCount_eq_ends _ _ _ _ rfl]
      by_cases hqb : q' = q ∧ b₁ = b
      · rcases hqb with ⟨rfl, rfl⟩; cases b₂ <;> simp
      · have h1' : (q', b₁, b₂) ≠ (q, b, false) := fun h => hqb ⟨congrArg Prod.fst h, congrArg (fun t => t.2.1) h⟩
        have h2' : (q', b₁, b₂) ≠ (q, b, true) := fun h => hqb ⟨congrArg Prod.fst h, congrArg (fun t => t.2.1) h⟩
        simp [hqb, h1', h2']
    rw [Finset.sum_congr rfl fun e _ => hterm e, ← Finset.sum_filter]
    have hflt : (Finset.univ.filter fun e : D.TwoBadPairFin × Bool × Bool => e = (q, b, false) ∨ e = (q, b, true)) =
        {(q, b, false), (q, b, true)} := by ext e; simp
    rw [hflt, Finset.sum_pair (by simp)]
  omega

private lemma aux_deg_bp {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P)
    (A : Finset (AuxE D)) (p : D.UnmarkedBPFin) :
    (auxGraph D).subLoopDegree A (Sum.inr (Sum.inr (Sum.inl p))) =
    (if Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, false)))) ∈ A then 1 else 0) +
    (if Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, true)))) ∈ A then 1 else 0) := by
  classical
  rw [aux_deg_split D A (Sum.inr (Sum.inr (Sum.inl p)))]
  have h1 : (∑ e : P.H_minus, if Sum.inl e ∈ A then (auxGraph D).incCount (Sum.inr (Sum.inr (Sum.inl p))) (Sum.inl e) else 0) = 0 :=
    Finset.sum_eq_zero fun e _ => by rw [aux_inc_Hm]; simp
  have h2 : (∑ e : D.E_NSB, if Sum.inr (Sum.inl e) ∈ A then (auxGraph D).incCount (Sum.inr (Sum.inr (Sum.inl p))) (Sum.inr (Sum.inl e)) else 0) = 0 :=
    Finset.sum_eq_zero fun e _ => by rw [aux_inc_NSB]; simp
  have h3 : (∑ e : D.TwoBadPairFin × Bool × Bool,
      if Sum.inr (Sum.inr (Sum.inl e)) ∈ A then (auxGraph D).incCount (Sum.inr (Sum.inr (Sum.inl p))) (Sum.inr (Sum.inr (Sum.inl e))) else 0) = 0 :=
    Finset.sum_eq_zero fun ⟨q, b₁, b₂⟩ _ => by rw [(auxGraph D).incCount_eq_ends _ _ _ _ rfl]; simp
  have h5 : (∑ e : { _u : Unit // D.markedComp.isSome },
      if Sum.inr (Sum.inr (Sum.inr (Sum.inr e))) ∈ A then
        (auxGraph D).incCount (Sum.inr (Sum.inr (Sum.inl p))) (Sum.inr (Sum.inr (Sum.inr (Sum.inr e)))) else 0) = 0 :=
    Finset.sum_eq_zero fun e _ => by rw [aux_inc_marked_inr]; simp
  rw [h1, h2, h3, h5]
  have h4 : (∑ e : D.UnmarkedBPFin × Bool,
      if Sum.inr (Sum.inr (Sum.inr (Sum.inl e))) ∈ A then
        (auxGraph D).incCount (Sum.inr (Sum.inr (Sum.inl p))) (Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))) else 0) =
      (if Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, false)))) ∈ A then 1 else 0) +
      (if Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, true)))) ∈ A then 1 else 0) := by
    have hterm : ∀ e : D.UnmarkedBPFin × Bool,
        (if Sum.inr (Sum.inr (Sum.inr (Sum.inl e))) ∈ A then
          (auxGraph D).incCount (Sum.inr (Sum.inr (Sum.inl p))) (Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))) else 0) =
        if e = (p, false) ∨ e = (p, true) then
          (if Sum.inr (Sum.inr (Sum.inr (Sum.inl e))) ∈ A then 1 else 0) else 0 := by
      rintro ⟨p', b⟩
      rw [(auxGraph D).incCount_eq_ends _ _ _ _ rfl]
      by_cases hp' : p' = p
      · subst hp'; cases b <;> simp
      · have h1' : (p', b) ≠ (p, false) := fun h => hp' (congrArg Prod.fst h)
        have h2' : (p', b) ≠ (p, true) := fun h => hp' (congrArg Prod.fst h)
        simp [hp', h1', h2']
    rw [Finset.sum_congr rfl fun e _ => hterm e, ← Finset.sum_filter]
    have hflt : (Finset.univ.filter fun e : D.UnmarkedBPFin × Bool => e = (p, false) ∨ e = (p, true)) =
        {(p, false), (p, true)} := by ext e; simp
    rw [hflt, Finset.sum_pair (by simp)]
  omega

private lemma aux_deg_mid {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P)
    (A : Finset (AuxE D)) (u : D.MidNSB) :
    (auxGraph D).subLoopDegree A (Sum.inr (Sum.inr (Sum.inr u))) =
    (Finset.univ.filter fun e : D.E_NSB => Sum.inr (Sum.inl e) ∈ A ∧ u.1 ∈ G.ends e.1).card := by
  classical
  rw [aux_deg_split D A (Sum.inr (Sum.inr (Sum.inr u)))]
  have h1 : (∑ e : P.H_minus, if Sum.inl e ∈ A then (auxGraph D).incCount (Sum.inr (Sum.inr (Sum.inr u))) (Sum.inl e) else 0) = 0 :=
    Finset.sum_eq_zero fun e _ => by rw [aux_inc_Hm]; simp
  have h3 : (∑ e : D.TwoBadPairFin × Bool × Bool,
      if Sum.inr (Sum.inr (Sum.inl e)) ∈ A then (auxGraph D).incCount (Sum.inr (Sum.inr (Sum.inr u))) (Sum.inr (Sum.inr (Sum.inl e))) else 0) = 0 :=
    Finset.sum_eq_zero fun ⟨q, b₁, b₂⟩ _ => by rw [(auxGraph D).incCount_eq_ends _ _ _ _ rfl]; simp
  have h4 : (∑ e : D.UnmarkedBPFin × Bool,
      if Sum.inr (Sum.inr (Sum.inr (Sum.inl e))) ∈ A then
        (auxGraph D).incCount (Sum.inr (Sum.inr (Sum.inr u))) (Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))) else 0) = 0 :=
    Finset.sum_eq_zero fun ⟨p, b⟩ _ => by rw [(auxGraph D).incCount_eq_ends _ _ _ _ rfl]; simp
  have h5 : (∑ e : { _u : Unit // D.markedComp.isSome },
      if Sum.inr (Sum.inr (Sum.inr (Sum.inr e))) ∈ A then
        (auxGraph D).incCount (Sum.inr (Sum.inr (Sum.inr u))) (Sum.inr (Sum.inr (Sum.inr (Sum.inr e)))) else 0) = 0 :=
    Finset.sum_eq_zero fun e _ => by rw [aux_inc_marked_inr]; simp
  rw [h1, h3, h4, h5]
  have h2 : (∑ e : D.E_NSB, if Sum.inr (Sum.inl e) ∈ A then (auxGraph D).incCount (Sum.inr (Sum.inr (Sum.inr u))) (Sum.inr (Sum.inl e)) else 0) =
      (Finset.univ.filter fun e : D.E_NSB => Sum.inr (Sum.inl e) ∈ A ∧ u.1 ∈ G.ends e.1).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [aux_inc_NSB]; dsimp only
    by_cases hA : Sum.inr (Sum.inl e) ∈ A <;> by_cases hu : u.1 ∈ G.ends e.1 <;> simp [hA, hu]
  omega

private lemma aux_deg_inl {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P)
    (A : Finset (AuxE D)) (v : S) :
    (auxGraph D).subLoopDegree A (Sum.inl v) =
    (Finset.univ.filter fun e : P.H_minus => Sum.inl e ∈ A ∧ v.1 ∈ G.ends e.1).card +
    (if v.1 ∉ D.MidNSB then
      (Finset.univ.filter fun e : D.E_NSB => Sum.inr (Sum.inl e) ∈ A ∧ v.1 ∈ G.ends e.1).card else 0) +
    (Finset.univ.filter fun t : D.TwoBadPairFin × Bool × Bool =>
      Sum.inr (Sum.inr (Sum.inl t)) ∈ A ∧ auxTbEnd D t.1 t.2.1 t.2.2 = v).card +
    (Finset.univ.filter fun t : D.UnmarkedBPFin × Bool =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) ∈ A ∧
      auxBpEnd D t.1.1 (aux_unmarkedBP_prop D t.1).1 t.2 = v).card +
    (∑ e : { _u : Unit // D.markedComp.isSome },
      if Sum.inr (Sum.inr (Sum.inr (Sum.inr e))) ∈ A then
        (auxGraph D).incCount (Sum.inl v) (Sum.inr (Sum.inr (Sum.inr (Sum.inr e)))) else 0) := by
  classical
  rw [aux_deg_split D A (Sum.inl v)]
  have h1 : (∑ e : P.H_minus, if Sum.inl e ∈ A then (auxGraph D).incCount (Sum.inl v) (Sum.inl e) else 0) =
      (Finset.univ.filter fun e : P.H_minus => Sum.inl e ∈ A ∧ v.1 ∈ G.ends e.1).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [aux_inc_Hm]; dsimp only
    by_cases hA : Sum.inl e ∈ A <;> by_cases hv : v.1 ∈ G.ends e.1 <;> simp [hA, hv]
  have h2 : (∑ e : D.E_NSB, if Sum.inr (Sum.inl e) ∈ A then (auxGraph D).incCount (Sum.inl v) (Sum.inr (Sum.inl e)) else 0) =
      if v.1 ∉ D.MidNSB then
        (Finset.univ.filter fun e : D.E_NSB => Sum.inr (Sum.inl e) ∈ A ∧ v.1 ∈ G.ends e.1).card else 0 := by
    by_cases hvM : v.1 ∈ D.MidNSB
    · simp only [hvM, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_eq_zero fun e _ => by rw [aux_inc_NSB]; simp [hvM]
    · simp only [hvM, not_false_eq_true, ↓reduceIte, Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [aux_inc_NSB]; dsimp only
      by_cases hA : Sum.inr (Sum.inl e) ∈ A <;> by_cases hv : v.1 ∈ G.ends e.1 <;> simp [hA, hv, hvM]
  have h3 : (∑ e : D.TwoBadPairFin × Bool × Bool,
      if Sum.inr (Sum.inr (Sum.inl e)) ∈ A then (auxGraph D).incCount (Sum.inl v) (Sum.inr (Sum.inr (Sum.inl e))) else 0) =
      (Finset.univ.filter fun t : D.TwoBadPairFin × Bool × Bool =>
        Sum.inr (Sum.inr (Sum.inl t)) ∈ A ∧ auxTbEnd D t.1 t.2.1 t.2.2 = v).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ⟨q, b₁, b₂⟩ _ => ?_
    rw [(auxGraph D).incCount_eq_ends _ _ _ _ rfl]
    by_cases hA : Sum.inr (Sum.inr (Sum.inl (q, b₁, b₂))) ∈ A <;>
      by_cases hv : auxTbEnd D q b₁ b₂ = v <;> simp [hA, hv, Ne.symm]
  have h4 : (∑ e : D.UnmarkedBPFin × Bool,
      if Sum.inr (Sum.inr (Sum.inr (Sum.inl e))) ∈ A then
        (auxGraph D).incCount (Sum.inl v) (Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))) else 0) =
      (Finset.univ.filter fun t : D.UnmarkedBPFin × Bool =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) ∈ A ∧
        auxBpEnd D t.1.1 (aux_unmarkedBP_prop D t.1).1 t.2 = v).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ⟨p, b⟩ _ => ?_
    rw [(auxGraph D).incCount_eq_ends _ _ _ _ rfl]
    by_cases hA : Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, b)))) ∈ A <;>
      by_cases hv : auxBpEnd D p.1 (aux_unmarkedBP_prop D p).1 b = v <;>
      simp [hA, hv, Ne.symm]
  rw [h1, h2, h3, h4]

private lemma aux_zero_terms {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P)
    (A : Finset (AuxE D)) (v : S) :
    let c := P.compOf v
    (¬ D.isNSBPath c →
      (Finset.univ.filter fun e : D.E_NSB => Sum.inr (Sum.inl e) ∈ A ∧ v.1 ∈ G.ends e.1).card = 0) ∧
    (¬ D.isTwoBad c →
      (Finset.univ.filter fun t : D.TwoBadPairFin × Bool × Bool =>
        Sum.inr (Sum.inr (Sum.inl t)) ∈ A ∧ auxTbEnd D t.1 t.2.1 t.2.2 = v).card = 0) ∧
    (¬ (D.isBadPath c ∧ some c ≠ D.markedComp) →
      (Finset.univ.filter fun t : D.UnmarkedBPFin × Bool =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) ∈ A ∧
        auxBpEnd D t.1.1 (aux_unmarkedBP_prop D t.1).1 t.2 = v).card = 0) ∧
    (some c ≠ D.markedComp →
      (∑ e : { _u : Unit // D.markedComp.isSome },
        if Sum.inr (Sum.inr (Sum.inr (Sum.inr e))) ∈ A then
          (auxGraph D).incCount (Sum.inl v) (Sum.inr (Sum.inr (Sum.inr (Sum.inr e)))) else 0) = 0) := by
  classical
  set c := P.compOf v
  have hv_in_c : v.1 ∈ P.Vc c := (P.mem_Vc_iff v c).mpr rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hnot; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    have h1 := Eq.mp (congrArg (e.1 ∈ ·) D.E_NSB_eq) e.2
    obtain ⟨heP, c', hc'N, hec'⟩ := Finset.mem_filter.mp h1
    have hec : e.1 ∈ P.Ec c := (P.Ec_mem_iff e.1 heP c).mpr ⟨v.1, (Finset.mem_filter.mp he).2.2, hv_in_c⟩
    have hcc' : c = c' := (P.H_plus_cover e.1 heP).unique hec hec'
    exact hnot (hcc' ▸ hc'N)
  · intro hnot; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨q, b₁, b₂⟩ ht
    have heq := (Finset.mem_filter.mp ht).2.2
    have hmem : v.1 ∈ P.Vc q.1.1 ∪ P.Vc q.1.2 := by
      rw [← congrArg Subtype.val heq]; have hs := D.tbSpec q
      cases b₁ <;> cases b₂ <;> simp [auxTbEnd, hs.2.2.1, hs.2.2.2.1]
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact hnot ((D.tbCover c).mpr ⟨q, Or.inl ((P.mem_Vc_iff v q.1.1).mp h1)⟩)
    · exact hnot ((D.tbCover c).mpr ⟨q, Or.inr ((P.mem_Vc_iff v q.1.2).mp h2)⟩)
  · intro hnot; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨p, b⟩ ht
    have heq := (Finset.mem_filter.mp ht).2.2
    have hv_p : v.1 ∈ P.Vc p.1 := by
      rw [← congrArg Subtype.val heq]; dsimp only [auxBpEnd]
      have hok := P.kind_ok p.1; rw [(D.bpSpec p.1 (aux_unmarkedBP_prop D p).1).1] at hok
      split_ifs <;> exact (hok.2.2.2.2.1 _).mpr (by simp)
    have hcp : c = p.1 := (P.mem_Vc_iff v p.1).mp hv_p
    exact hnot (hcp ▸ aux_unmarkedBP_prop D p)
  · intro hne
    refine Finset.sum_eq_zero fun ⟨_, hm⟩ _ => ?_
    split_ifs with hA
    · set c_m := D.markedComp.get hm
      have hcm_ne : c ≠ c_m := fun h => hne (by rw [h]; exact Option.some_get hm)
      have he : (auxGraph D).ends (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(), hm⟩)))) = auxMarkedEnds D hm := rfl
      dsimp only [auxMarkedEnds] at he
      by_cases hbp : D.isBadPath (D.markedComp.get hm)
      · rw [dite_eq_left_of_eq_true (eq_true hbp)] at he
        rw [(auxGraph D).incCount_eq_ends _ _ _ _ he]
        have hne_end : ∀ b : Bool, auxBpEnd D (D.markedComp.get hm) hbp b ≠ v := fun b h => by
          have hv_m : v.1 ∈ P.Vc c_m := by
            rw [← congrArg Subtype.val h]; dsimp only [auxBpEnd]
            have hok := P.kind_ok c_m; rw [(D.bpSpec c_m hbp).1] at hok
            split_ifs <;> exact (hok.2.2.2.2.1 _).mpr (by simp [c_m])
          exact hcm_ne ((P.mem_Vc_iff v c_m).mp hv_m)
        simp [hne_end false, hne_end true]
      · rw [dite_eq_right_of_eq_false (eq_false hbp)] at he
        rw [(auxGraph D).incCount_eq_ends _ _ _ _ he]
        have hoc : D.isOddCyc (D.markedComp.get hm) := (D.marked_mem _ (Option.some_get hm).symm).resolve_left hbp
        have hne_end : auxOcStart D (D.markedComp.get hm) hoc ≠ v := fun h => by
          have hv_m : v.1 ∈ P.Vc c_m := by
            rw [← congrArg Subtype.val h]; dsimp only [auxOcStart]
            have hok := P.kind_ok c_m; rw [D.ocSpec c_m hoc] at hok
            exact (hok.2.2.2.2.2.1 _).mpr (List.getElem_mem _)
          exact hcm_ne ((P.mem_Vc_iff v c_m).mp hv_m)
        simp [hne_end]
    · rfl

private lemma aux_even_deg {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P) :
    ∀ x : AuxV D, Even ((auxGraph D).loopDegree x) := by
  classical
  intro x
  change Even ((auxGraph D).subLoopDegree Finset.univ x)
  cases x with
  | inr x' => cases x' with
    | inl qb => rw [aux_deg_tb D Finset.univ qb.1 qb.2]; simp
    | inr x'' => cases x'' with
      | inl p => rw [aux_deg_bp D Finset.univ p]; simp
      | inr u =>
        rw [aux_deg_mid D Finset.univ u]
        have heq : (Finset.univ.filter fun e : D.E_NSB => Sum.inr (Sum.inl e) ∈ (Finset.univ : Finset (AuxE D)) ∧ u.1 ∈ G.ends e.1).card =
            (D.E_NSB.filter fun e => u.1 ∈ G.ends e).card :=
          Finset.card_bij (fun e _ => e.1)
            (fun e he => Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, rfl⟩)
        rw [heq, (aux_midNSB_prop D u).2]; exact ⟨1, rfl⟩
  | inl v =>
    rw [aux_deg_inl D Finset.univ v]
    set c := P.compOf v
    have hv_in_c : v.1 ∈ P.Vc c := (P.mem_Vc_iff v c).mpr rfl
    have hz := aux_zero_terms D Finset.univ v
    have hHm_card : (Finset.univ.filter fun e : P.H_minus => Sum.inl e ∈ (Finset.univ : Finset (AuxE D)) ∧ v.1 ∈ G.ends e.1).card =
        (P.H_minus.filter fun e => v.1 ∈ G.ends e).card :=
      Finset.card_bij (fun e _ => e.1)
        (fun e he => Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, rfl⟩)
    have hNSB_card : (Finset.univ.filter fun e : D.E_NSB => Sum.inr (Sum.inl e) ∈ (Finset.univ : Finset (AuxE D)) ∧ v.1 ∈ G.ends e.1).card =
        (D.E_NSB.filter fun e => v.1 ∈ G.ends e).card :=
      Finset.card_bij (fun e _ => e.1)
        (fun e he => Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, rfl⟩)
    have hdeg4 : (P.H_minus.filter fun e => v.1 ∈ G.ends e).card + ((P.Ec c).filter fun e => v.1 ∈ G.ends e).card = 4 :=
      P.deg_sum4 v
    rw [hHm_card]
    cases hk : P.kind c with
    | iso w =>
      have hok_c := hk ▸ P.kind_ok c
      have hdeg_c := lifted_comp_deg G hok_c
      have hd0 : ((P.Ec c).filter fun e => v.1 ∈ G.ends e).card = 0 :=
        (Finset.mem_singleton.mp (hok_c.1 ▸ hv_in_c)) ▸ hdeg_c
      have hn1 : ¬ D.isNSBPath c := fun h => by have h' := ((D.isNSBPath_iff c).mp h).1; rw [hk] at h'; exact h'
      have hn2 : ¬ D.isTwoBad c := fun h => by
        obtain ⟨c', hc'⟩ := (D.isTwoBad_iff c).mp h; have hb := ((D.PairsWith_iff c c').mp hc').2.2; rw [hk] at hb; exact hb
      have hn3 : ¬ D.isBadPath c := fun h => by have h' := (D.isBadPath_iff c).mp h; rw [hk] at h'; exact h'
      have hn4 : ¬ D.isOddCyc c := fun h => by have h' := (D.isOddCyc_iff c).mp h; rw [hk] at h'; exact h'
      have hnm : some c ≠ D.markedComp := fun h => by rcases D.marked_mem c h.symm with h' | h'; exact hn3 h'; exact hn4 h'
      rw [hz.1 hn1, hz.2.1 hn2, hz.2.2.1 (fun h => hn3 h.1), hz.2.2.2 hnm]; split_ifs <;> exact ⟨2, by omega⟩
    | twoCyc u w e₁ e₂ =>
      have hok_c := hk ▸ P.kind_ok c
      have hdeg_c := lifted_comp_deg G hok_c
      have hd2 := hdeg_c v.1 hv_in_c
      have hn1 : ¬ D.isNSBPath c := fun h => by have h' := ((D.isNSBPath_iff c).mp h).1; rw [hk] at h'; exact h'
      have hn2 : ¬ D.isTwoBad c := fun h => by
        obtain ⟨c', hc'⟩ := (D.isTwoBad_iff c).mp h; have hb := ((D.PairsWith_iff c c').mp hc').2.2; rw [hk] at hb; exact hb
      have hn3 : ¬ D.isBadPath c := fun h => by have h' := (D.isBadPath_iff c).mp h; rw [hk] at h'; exact h'
      have hn4 : ¬ D.isOddCyc c := fun h => by have h' := (D.isOddCyc_iff c).mp h; rw [hk] at h'; exact h'
      have hnm : some c ≠ D.markedComp := fun h => by rcases D.marked_mem c h.symm with h' | h'; exact hn3 h'; exact hn4 h'
      rw [hz.1 hn1, hz.2.1 hn2, hz.2.2.1 (fun h => hn3 h.1), hz.2.2.2 hnm]; split_ifs <;> exact ⟨1, by omega⟩
    | evenCyc vs es =>
      have hok_c := hk ▸ P.kind_ok c
      have hdeg_c := lifted_comp_deg G hok_c
      have hd2 := hdeg_c v.1 hv_in_c
      have hn1 : ¬ D.isNSBPath c := fun h => by have h' := ((D.isNSBPath_iff c).mp h).1; rw [hk] at h'; exact h'
      have hn2 : ¬ D.isTwoBad c := fun h => by
        obtain ⟨c', hc'⟩ := (D.isTwoBad_iff c).mp h; have hb := ((D.PairsWith_iff c c').mp hc').2.2; rw [hk] at hb; exact hb
      have hn3 : ¬ D.isBadPath c := fun h => by have h' := (D.isBadPath_iff c).mp h; rw [hk] at h'; exact h'
      have hn4 : ¬ D.isOddCyc c := fun h => by have h' := (D.isOddCyc_iff c).mp h; rw [hk] at h'; exact h'
      have hnm : some c ≠ D.markedComp := fun h => by rcases D.marked_mem c h.symm with h' | h'; exact hn3 h'; exact hn4 h'
      rw [hz.1 hn1, hz.2.1 hn2, hz.2.2.1 (fun h => hn3 h.1), hz.2.2.2 hnm]; split_ifs <;> exact ⟨1, by omega⟩
    | oddCyc vs es =>
      have hok_c := hk ▸ P.kind_ok c
      have hdeg_c := lifted_comp_deg G hok_c
      have hd2 := hdeg_c v.1 hv_in_c
      have hn1 : ¬ D.isNSBPath c := fun h => by have h' := ((D.isNSBPath_iff c).mp h).1; rw [hk] at h'; exact h'
      have hn2 : ¬ D.isTwoBad c := fun h => by
        obtain ⟨c', hc'⟩ := (D.isTwoBad_iff c).mp h; have hb := ((D.PairsWith_iff c c').mp hc').2.2; rw [hk] at hb; exact hb
      have hn3 : ¬ D.isBadPath c := fun h => by have h' := (D.isBadPath_iff c).mp h; rw [hk] at h'; exact h'
      rw [hz.1 hn1, hz.2.1 hn2, hz.2.2.1 (fun h => hn3 h.1)]
      by_cases hmk : some c = D.markedComp
      · have hm : D.markedComp.isSome := by rw [← hmk]; rfl
        have huniv_eq : (Finset.univ : Finset { _u : Unit // D.markedComp.isSome }) = {⟨(), hm⟩} := by
          ext ⟨⟨⟩, _⟩; simp
        rw [huniv_eq, Finset.sum_singleton]; simp only [Finset.mem_univ, ↓reduceIte]
        have hcm_eq : D.markedComp.get hm = c := Option.some.inj ((Option.some_get hm).trans hmk.symm)
        have hnbp_m : ¬ D.isBadPath (D.markedComp.get hm) := hcm_eq ▸ hn3
        have he : (auxGraph D).ends (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(), hm⟩)))) = auxMarkedEnds D hm := rfl
        dsimp only [auxMarkedEnds] at he
        rw [dite_eq_right_of_eq_false (eq_false hnbp_m)] at he
        rw [(auxGraph D).incCount_eq_ends _ _ _ _ he]
        by_cases hv0 : Sum.inl (auxOcStart D (D.markedComp.get hm)
          ((D.marked_mem _ (Option.some_get hm).symm).resolve_left hnbp_m)) = (Sum.inl v : AuxV D)
        · simp only [hv0, ↓reduceIte]; split_ifs <;> exact ⟨2, by omega⟩
        · simp only [hv0, ↓reduceIte]; split_ifs <;> exact ⟨1, by omega⟩
      · rw [hz.2.2.2 hmk]; split_ifs <;> exact ⟨1, by omega⟩
    | path vs es =>
      have hok_c := hk ▸ P.kind_ok c
      have hdeg_c := lifted_comp_deg G hok_c
      obtain ⟨idx, hidx, hv_eq⟩ := List.mem_iff_getElem.mp ((hok_c.2.2.2.2.1 v.1).mp hv_in_c)
      have hdv : ((P.Ec c).filter fun e => v.1 ∈ G.ends e).card =
          if idx = 0 ∨ idx + 1 = vs.length then 1 else 2 := hv_eq ▸ hdeg_c idx hidx
      by_cases htb : D.isTwoBad c
      · have hn1 : ¬ D.isNSBPath c := fun h => ((D.isNSBPath_iff c).mp h).2.1 htb
        have hn3 : ¬ D.isBadPath c := fun hbp => by
          obtain ⟨c', hc'⟩ := (D.isTwoBad_iff c).mp htb
          have h1 := ((D.PairsWith_iff c c').mp hc').2.2; rw [hk] at h1
          have h2 := (D.isBadPath_iff c).mp hbp; rw [hk] at h2
          match vs, es with
          | [_, _], [_] => exact False.elim h2
          | [], _ | [_], _ | _ :: _ :: _ :: _, _ | [_, _], [] | [_, _], _ :: _ :: _ => exact False.elim h1
        have hn4 : ¬ D.isOddCyc c := fun h => by have h' := (D.isOddCyc_iff c).mp h; rw [hk] at h'; exact h'
        have hnm : some c ≠ D.markedComp := fun h => by rcases D.marked_mem c h.symm with h' | h'; exact hn3 h'; exact hn4 h'
        rw [hz.1 hn1, hz.2.2.1 (fun h => hn3 h.1), hz.2.2.2 hnm]
        obtain ⟨q, hqc⟩ := (D.tbCover c).mp htb
        have hs := D.tbSpec q
        obtain ⟨t₀, ht₀⟩ : ∃ t : D.TwoBadPairFin × Bool × Bool, auxTbEnd D t.1 t.2.1 t.2.2 = v := by
          rcases hqc with hcq | hcq
          · rw [hcq, hs.2.2.1, Finset.mem_insert, Finset.mem_singleton] at hv_in_c
            rcases hv_in_c with h1 | h2
            · exact ⟨(q, false, false), Subtype.ext h1.symm⟩
            · exact ⟨(q, true, false), Subtype.ext h2.symm⟩
          · rw [hcq, hs.2.2.2.1, Finset.mem_insert, Finset.mem_singleton] at hv_in_c
            rcases hv_in_c with h1 | h2
            · exact ⟨(q, false, true), Subtype.ext h1.symm⟩
            · exact ⟨(q, true, true), Subtype.ext h2.symm⟩
        have htb1 : (Finset.univ.filter fun t : D.TwoBadPairFin × Bool × Bool =>
            Sum.inr (Sum.inr (Sum.inl t)) ∈ (Finset.univ : Finset (AuxE D)) ∧ auxTbEnd D t.1 t.2.1 t.2.2 = v).card = 1 := by
          have hflt : (Finset.univ.filter fun t : D.TwoBadPairFin × Bool × Bool =>
              Sum.inr (Sum.inr (Sum.inl t)) ∈ (Finset.univ : Finset (AuxE D)) ∧ auxTbEnd D t.1 t.2.1 t.2.2 = v) = {t₀} := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => auxTbEnd_inj D (a₁ := t) (a₂ := t₀) (h.trans ht₀.symm), fun h => h ▸ ht₀⟩
          rw [hflt, Finset.card_singleton]
        have hlen2 : vs.length = 2 := by
          have hc2 : (P.Vc c).card = 2 := by
            have hnd := hs.1
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
            rcases hqc with hcq | hcq
            · rw [hcq, hs.2.2.1, Finset.card_pair hnd.1.1]
            · rw [hcq, hs.2.2.2.1, Finset.card_pair hnd.2.2.1]
          rw [← List.toFinset_card_of_nodup hok_c.2.2.1]
          have hEq : vs.toFinset = P.Vc c := by ext w; simp [hok_c.2.2.2.2.1 w]
          rw [hEq, hc2]
        have hdv1 : ((P.Ec c).filter fun e => v.1 ∈ G.ends e).card = 1 := by rw [hdv]; split_ifs; rfl; omega
        rw [htb1]; split_ifs <;> exact ⟨2, by omega⟩
      · by_cases hbp : D.isBadPath c
        · have hn1 : ¬ D.isNSBPath c := fun h => ((D.isNSBPath_iff c).mp h).2.2 hbp
          rw [hz.1 hn1, hz.2.1 htb]
          have hbp_d := (D.bpSpec c hbp).1
          set d := D.bpData c hbp
          have hvs_eq : vs = [d.1.1, d.1.2.1, d.1.2.2.1, d.1.2.2.2] := by
            have h := hk.symm.trans hbp_d; injection h
          have hlen4 : vs.length = 4 := by rw [hvs_eq]; rfl
          by_cases hmk : some c = D.markedComp
          · have hm : D.markedComp.isSome := by rw [← hmk]; rfl
            have hcm_eq : D.markedComp.get hm = c := Option.some.inj ((Option.some_get hm).trans hmk.symm)
            rw [hz.2.2.1 (fun h => h.2 hmk)]
            have huniv_eq : (Finset.univ : Finset { _u : Unit // D.markedComp.isSome }) = {⟨(), hm⟩} := by
              ext ⟨⟨⟩, _⟩; simp
            rw [huniv_eq, Finset.sum_singleton]; simp only [Finset.mem_univ, ↓reduceIte]
            have hbp_m : D.isBadPath (D.markedComp.get hm) := hcm_eq ▸ hbp
            have he : (auxGraph D).ends (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(), hm⟩)))) = auxMarkedEnds D hm := rfl
            dsimp only [auxMarkedEnds] at he
            rw [dite_eq_left_of_eq_true (eq_true hbp_m)] at he
            rw [(auxGraph D).incCount_eq_ends _ _ _ _ he]
            have haux_bp : ∀ (c' : P.Comp) (hc' : D.isBadPath c') (b : Bool), c' = c →
                (auxBpEnd D c' hc' b).1 = (auxBpEnd D c hbp b).1 := by
              rintro c' hc' b rfl; rfl
            have hv0 : (auxBpEnd D (D.markedComp.get hm) hbp_m false).1 = vs[0]'(by omega) := by
              rw [haux_bp _ _ _ hcm_eq]; dsimp only [auxBpEnd]; simp [hvs_eq, d]
            have hv3 : (auxBpEnd D (D.markedComp.get hm) hbp_m true).1 = vs[3]'(by omega) := by
              rw [haux_bp _ _ _ hcm_eq]; dsimp only [auxBpEnd]; simp [hvs_eq, d]
            have hnd := hok_c.2.2.1
            have heq0 : (Sum.inl (auxBpEnd D (D.markedComp.get hm) hbp_m false) : AuxV D) = Sum.inl v ↔ idx = 0 := by
              constructor
              · intro h; have h' := congrArg Subtype.val (Sum.inl.inj h); rw [hv0, ← hv_eq] at h'
                have hf := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd
                  (a₁ := ⟨0, by omega⟩) (a₂ := ⟨idx, hidx⟩) h'); dsimp at hf; omega
              · intro h; subst h; congr 1; apply Subtype.ext; exact hv0.trans hv_eq
            have heq3 : (Sum.inl (auxBpEnd D (D.markedComp.get hm) hbp_m true) : AuxV D) = Sum.inl v ↔ idx + 1 = vs.length := by
              constructor
              · intro h; have h' := congrArg Subtype.val (Sum.inl.inj h); rw [hv3, ← hv_eq] at h'
                have hf := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd
                  (a₁ := ⟨3, by omega⟩) (a₂ := ⟨idx, hidx⟩) h'); dsimp at hf; omega
              · intro h; have hi3 : idx = 3 := (by omega); subst hi3; congr 1; apply Subtype.ext; exact hv3.trans hv_eq
            by_cases h0 : idx = 0
            · have h3 : idx + 1 ≠ vs.length := by omega
              have hne3 : (Sum.inl (auxBpEnd D (D.markedComp.get hm) hbp_m true) : AuxV D) ≠ Sum.inl v := fun h => h3 (heq3.mp h)
              simp only [heq0.mpr h0, hne3, ↓reduceIte, h0, true_or] at hdv ⊢
              split_ifs <;> exact ⟨2, by omega⟩
            · by_cases h3 : idx + 1 = vs.length
              · have hne0 : (Sum.inl (auxBpEnd D (D.markedComp.get hm) hbp_m false) : AuxV D) ≠ Sum.inl v := fun h => h0 (heq0.mp h)
                simp only [hne0, heq3.mpr h3, ↓reduceIte, h3, or_true] at hdv ⊢
                split_ifs <;> exact ⟨2, by omega⟩
              · have hne0 : (Sum.inl (auxBpEnd D (D.markedComp.get hm) hbp_m false) : AuxV D) ≠ Sum.inl v := fun h => h0 (heq0.mp h)
                have hne3 : (Sum.inl (auxBpEnd D (D.markedComp.get hm) hbp_m true) : AuxV D) ≠ Sum.inl v := fun h => h3 (heq3.mp h)
                simp only [hne0, hne3, ↓reduceIte, h0, h3, or_self] at hdv ⊢
                split_ifs <;> exact ⟨1, by omega⟩
          · rw [hz.2.2.2 hmk]
            let p₀ : D.UnmarkedBPFin := ⟨c, by rw [D.UnmarkedBPFin_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbp, hmk⟩⟩
            have hv0 : (auxBpEnd D c hbp false).1 = vs[0]'(by omega) := by dsimp only [auxBpEnd]; simp [hvs_eq, d]
            have hv3 : (auxBpEnd D c hbp true).1 = vs[3]'(by omega) := by dsimp only [auxBpEnd]; simp [hvs_eq, d]
            have hbp_card : (Finset.univ.filter fun t : D.UnmarkedBPFin × Bool =>
                Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) ∈ (Finset.univ : Finset (AuxE D)) ∧
                auxBpEnd D t.1.1 (aux_unmarkedBP_prop D t.1).1 t.2 = v).card =
                if idx = 0 ∨ idx + 1 = vs.length then 1 else 0 := by
              by_cases hend : idx = 0 ∨ idx + 1 = vs.length
              · simp only [hend, ↓reduceIte]
                obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Bool, auxBpEnd D p₀.1 (aux_unmarkedBP_prop D p₀).1 b₀ = v := by
                  rcases hend with h0 | h3
                  · refine ⟨false, Subtype.ext ?_⟩; subst h0; exact hv0.trans hv_eq
                  · refine ⟨true, Subtype.ext ?_⟩; have hi3 : idx = 3 := (by omega); subst hi3; exact hv3.trans hv_eq
                have hflt : (Finset.univ.filter fun t : D.UnmarkedBPFin × Bool =>
                    Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) ∈ (Finset.univ : Finset (AuxE D)) ∧
                    auxBpEnd D t.1.1 (aux_unmarkedBP_prop D t.1).1 t.2 = v) = {(p₀, b₀)} := by
                  ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                  exact ⟨fun h => auxBpEnd_inj D (a₁ := t) (a₂ := (p₀, b₀)) (h.trans hb₀.symm), fun h => h ▸ hb₀⟩
                rw [hflt, Finset.card_singleton]
              · simp only [hend, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                rintro ⟨p, b⟩ ht
                have heq := (Finset.mem_filter.mp ht).2.2
                have hp_eq : p = p₀ := by
                  apply Subtype.ext; by_contra hne
                  have hv_p : v.1 ∈ P.Vc p.1 := by
                    rw [← congrArg Subtype.val heq]; dsimp only [auxBpEnd]
                    have hok := P.kind_ok p.1; rw [(D.bpSpec p.1 (aux_unmarkedBP_prop D p).1).1] at hok
                    split_ifs <;> exact (hok.2.2.2.2.1 _).mpr (by simp)
                  exact hne ((P.mem_Vc_iff v p.1).mp hv_p).symm
                subst hp_eq
                have hval := congrArg Subtype.val heq
                have hnd := hok_c.2.2.1
                cases b
                · rw [hv0, ← hv_eq] at hval
                  have hf := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd
                    (a₁ := ⟨0, by omega⟩) (a₂ := ⟨idx, hidx⟩) hval); dsimp at hf
                  exact hend (Or.inl hf.symm)
                · rw [hv3, ← hv_eq] at hval
                  have hf := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd
                    (a₁ := ⟨3, by omega⟩) (a₂ := ⟨idx, hidx⟩) hval); dsimp at hf
                  exact hend (Or.inr (by omega))
            rw [hbp_card]
            by_cases hend : idx = 0 ∨ idx + 1 = vs.length <;> simp only [hend, ↓reduceIte] at hdv ⊢
            · split_ifs <;> exact ⟨2, by omega⟩
            · split_ifs <;> exact ⟨1, by omega⟩
        · have hnsb : D.isNSBPath c := (D.isNSBPath_iff c).mpr ⟨by rw [hk]; trivial, htb, hbp⟩
          have hn4 : ¬ D.isOddCyc c := fun h => by have h' := (D.isOddCyc_iff c).mp h; rw [hk] at h'; exact h'
          have hnm : some c ≠ D.markedComp := fun h => by rcases D.marked_mem c h.symm with h' | h'; exact hbp h'; exact hn4 h'
          rw [hNSB_card, hz.2.1 htb, hz.2.2.1 (fun h => hbp h.1), hz.2.2.2 hnm]
          have hNSB_eq : (D.E_NSB.filter fun e => v.1 ∈ G.ends e).card = ((P.Ec c).filter fun e => v.1 ∈ G.ends e).card := by
            congr 1; ext e; simp only [Finset.mem_filter, D.E_NSB_eq]
            constructor
            · rintro ⟨⟨heP, _, _, _⟩, hv⟩
              exact ⟨(P.Ec_mem_iff e heP c).mpr ⟨v.1, hv, hv_in_c⟩, hv⟩
            · rintro ⟨hec, hv⟩
              have heP : e ∈ P.H_plus := by have h := hec; rw [P.Ec_eq] at h; exact (Finset.mem_filter.mp h).1
              exact ⟨⟨heP, c, hnsb, hec⟩, hv⟩
          rw [hNSB_eq]
          by_cases hend : idx = 0 ∨ idx + 1 = vs.length
          · simp only [hend, ↓reduceIte] at hdv
            have hvNM : v.1 ∉ D.MidNSB := fun h => by
              have h2 := (aux_midNSB_prop D ⟨v.1, h⟩).2; rw [hNSB_eq, hdv] at h2; omega
            simp only [hvNM, not_false_eq_true, ↓reduceIte, hdv]; exact ⟨2, by omega⟩
          · simp only [hend, ↓reduceIte] at hdv
            have hvM : v.1 ∈ D.MidNSB := by rw [D.MidNSB_eq]; exact Finset.mem_filter.mpr ⟨v.2, by rw [hNSB_eq, hdv]⟩
            simp only [hvM, not_true_eq_false, ↓reduceIte]; exact ⟨1, by omega⟩

private lemma aux_even_edges {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P) :
    Even (Fintype.card (AuxE D)) := by
  classical
  have hEH_even : Even P.E_H.card := by
    have hhs := G.sum_subDegree hloop P.E_H
    have hdeg4_all : ∀ v : V, G.subDegree P.E_H v = if v ∈ S then 4 else 0 := by
      intro v; rw [G.subDegree_eq_card_filter]
      by_cases hv : v ∈ S
      · simp only [hv, ↓reduceIte]
        have h4 := P.deg_sum4 ⟨v, hv⟩
        have hEc_eq : (P.Ec (P.compOf ⟨v, hv⟩)).filter (fun e => v ∈ G.ends e) =
            P.H_plus.filter fun e => v ∈ G.ends e := by
          ext e; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hec, h⟩; rw [P.Ec_eq] at hec; exact ⟨(Finset.mem_filter.mp hec).1, h⟩
          · rintro ⟨heP, h⟩; exact ⟨(P.Ec_mem_iff e heP _).mpr ⟨v, h, (P.mem_Vc_iff ⟨v, hv⟩ _).mpr rfl⟩, h⟩
        rw [hEc_eq] at h4
        have hd : Disjoint (P.H_minus.filter fun e => v ∈ G.ends e) (P.H_plus.filter fun e => v ∈ G.ends e) := by
          rw [Finset.disjoint_left]; intro e h1 h2
          have ha := (Finset.mem_filter.mp h1).1; rw [P.H_minus_eq] at ha
          have hb := (Finset.mem_filter.mp h2).1; rw [P.H_plus_eq] at hb
          exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
        have hu : (P.H_minus.filter fun e => v ∈ G.ends e) ∪ (P.H_plus.filter fun e => v ∈ G.ends e) =
            P.E_H.filter fun e => v ∈ G.ends e := by
          ext e; simp only [Finset.mem_union, Finset.mem_filter, P.H_minus_eq, P.H_plus_eq]; tauto
        rw [← hu, Finset.card_union_of_disjoint hd, h4]
      · simp only [hv, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he; obtain ⟨heH, hve⟩ := Finset.mem_filter.mp he
        rw [P.E_H_eq] at heH; exact hv ((Finset.mem_filter.mp heH).2.2 v hve)
    simp_rw [hdeg4_all] at hhs
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul] at hhs
    exact ⟨S.card, by omega⟩
  have hHplus_sum : P.H_plus.card = ∑ c : P.Comp, (P.Ec c).card := by
    have hu : Finset.univ.biUnion P.Ec = P.H_plus := by
      ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨c, hc⟩ => by rw [P.Ec_eq] at hc; exact (Finset.mem_filter.mp hc).1,
        fun heP => let ⟨c, hc, _⟩ := P.H_plus_cover e heP; ⟨c, hc⟩⟩
    rw [← hu, Finset.card_biUnion fun c₁ _ c₂ _ hne => P.Ec_disj c₁ c₂ hne]
  have hEH_split : P.E_H.card = P.H_minus.card + P.H_plus.card := by
    have hd : Disjoint P.H_minus P.H_plus := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rw [P.H_minus_eq] at h1; rw [P.H_plus_eq] at h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hu : P.H_minus ∪ P.H_plus = P.E_H := by
      ext e; simp only [Finset.mem_union, P.H_minus_eq, P.H_plus_eq, Finset.mem_filter]; tauto
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hENSB_sum : D.E_NSB.card = ∑ c ∈ Finset.univ.filter D.isNSBPath, (P.Ec c).card := by
    have hu : (Finset.univ.filter D.isNSBPath).biUnion P.Ec = D.E_NSB := by
      ext e; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, D.E_NSB_eq]
      exact ⟨fun ⟨c, hc, hec⟩ => ⟨by rw [P.Ec_eq] at hec; exact (Finset.mem_filter.mp hec).1, c, hc, hec⟩,
        fun ⟨_, c, hc, hec⟩ => ⟨c, hc, hec⟩⟩
    rw [← hu, Finset.card_biUnion fun c₁ _ c₂ _ hne => P.Ec_disj c₁ c₂ hne]
  have hmod_comp : ∀ c : P.Comp,
      (P.Ec c).card % 2 =
      ((if D.isNSBPath c then (P.Ec c).card else 0) +
       (if D.isTwoBad c then 1 else 0) +
       (if D.isBadPath c ∨ D.isOddCyc c then 1 else 0)) % 2 := by
    intro c; have hok := P.kind_ok c
    cases hk : P.kind c with
    | iso _ =>
      rw [hk] at hok; rw [hok.2, Finset.card_empty]
      have hn1 : ¬ D.isNSBPath c := fun h => by have h' := ((D.isNSBPath_iff c).mp h).1; rw [hk] at h'; exact h'
      have hn2 : ¬ D.isTwoBad c := fun h => by
        obtain ⟨c', hc'⟩ := (D.isTwoBad_iff c).mp h; have hb := ((D.PairsWith_iff c c').mp hc').2.2; rw [hk] at hb; exact hb
      have hn3 : ¬ D.isBadPath c := fun h => by have h' := (D.isBadPath_iff c).mp h; rw [hk] at h'; exact h'
      have hn4 : ¬ D.isOddCyc c := fun h => by have h' := (D.isOddCyc_iff c).mp h; rw [hk] at h'; exact h'
      simp [hn1, hn2, hn3, hn4]
    | twoCyc _ _ _ _ =>
      rw [hk] at hok; rw [hok.2.2.2.2.2, Finset.card_pair hok.2.1]
      have hn1 : ¬ D.isNSBPath c := fun h => by have h' := ((D.isNSBPath_iff c).mp h).1; rw [hk] at h'; exact h'
      have hn2 : ¬ D.isTwoBad c := fun h => by
        obtain ⟨c', hc'⟩ := (D.isTwoBad_iff c).mp h; have hb := ((D.PairsWith_iff c c').mp hc').2.2; rw [hk] at hb; exact hb
      have hn3 : ¬ D.isBadPath c := fun h => by have h' := (D.isBadPath_iff c).mp h; rw [hk] at h'; exact h'
      have hn4 : ¬ D.isOddCyc c := fun h => by have h' := (D.isOddCyc_iff c).mp h; rw [hk] at h'; exact h'
      simp [hn1, hn2, hn3, hn4]
    | evenCyc vs es =>
      rw [hk] at hok
      have hcard : (P.Ec c).card = es.length := by
        rw [← List.toFinset_card_of_nodup hok.2.2.2.2.1]; congr 1; ext f; simp [hok.2.2.2.2.2.2.1 f]
      have hev : (P.Ec c).card % 2 = 0 := by rw [hcard, hok.2.2.1]; exact hok.2.1
      have hn1 : ¬ D.isNSBPath c := fun h => by have h' := ((D.isNSBPath_iff c).mp h).1; rw [hk] at h'; exact h'
      have hn2 : ¬ D.isTwoBad c := fun h => by
        obtain ⟨c', hc'⟩ := (D.isTwoBad_iff c).mp h; have hb := ((D.PairsWith_iff c c').mp hc').2.2; rw [hk] at hb; exact hb
      have hn3 : ¬ D.isBadPath c := fun h => by have h' := (D.isBadPath_iff c).mp h; rw [hk] at h'; exact h'
      have hn4 : ¬ D.isOddCyc c := fun h => by have h' := (D.isOddCyc_iff c).mp h; rw [hk] at h'; exact h'
      simp [hev, hn1, hn2, hn3, hn4]
    | oddCyc vs es =>
      rw [hk] at hok
      have hcard : (P.Ec c).card = es.length := by
        rw [← List.toFinset_card_of_nodup hok.2.2.2.2.1]; congr 1; ext f; simp [hok.2.2.2.2.2.2.1 f]
      have hodd : (P.Ec c).card % 2 = 1 := by rw [hcard, hok.2.2.1]; exact hok.2.1
      have hn1 : ¬ D.isNSBPath c := fun h => by have h' := ((D.isNSBPath_iff c).mp h).1; rw [hk] at h'; exact h'
      have hn2 : ¬ D.isTwoBad c := fun h => by
        obtain ⟨c', hc'⟩ := (D.isTwoBad_iff c).mp h; have hb := ((D.PairsWith_iff c c').mp hc').2.2; rw [hk] at hb; exact hb
      have hoc : D.isOddCyc c := (D.isOddCyc_iff c).mpr (by rw [hk]; trivial)
      simp [hodd, hn1, hn2, hoc]
    | path vs es =>
      rw [hk] at hok
      have hcard : (P.Ec c).card = es.length := by
        rw [← List.toFinset_card_of_nodup hok.2.2.2.1]; congr 1; ext f; simp [hok.2.2.2.2.2.1 f]
      have hn4 : ¬ D.isOddCyc c := fun h => by have h' := (D.isOddCyc_iff c).mp h; rw [hk] at h'; exact h'
      by_cases htb : D.isTwoBad c
      · obtain ⟨q, hqc⟩ := (D.tbCover c).mp htb
        have hs := D.tbSpec q
        have hc1 : (P.Ec c).card = 1 := by
          rcases hqc with rfl | rfl
          · rw [hs.2.2.2.2.1, Finset.card_singleton]
          · rw [hs.2.2.2.2.2.1, Finset.card_singleton]
        have hn1 : ¬ D.isNSBPath c := fun h => ((D.isNSBPath_iff c).mp h).2.1 htb
        have hn3 : ¬ D.isBadPath c := fun hbp => by
          have h1 := (D.bpSpec c hbp).1; have h2 := hk.symm.trans h1
          have hes : es.length = 3 := by injection h2 with _ hes'; rw [hes']; rfl
          omega
        simp [hc1, hn1, htb, hn3, hn4]
      · by_cases hbp : D.isBadPath c
        · have hc3 : (P.Ec c).card = 3 := by
            have h1 := (D.bpSpec c hbp).1; have h2 := hk.symm.trans h1
            have hes : es.length = 3 := by injection h2 with _ hes'; rw [hes']; rfl
            omega
          have hn1 : ¬ D.isNSBPath c := fun h => ((D.isNSBPath_iff c).mp h).2.2 hbp
          simp [hc3, hn1, htb, hbp]
        · have hnsb : D.isNSBPath c := (D.isNSBPath_iff c).mpr ⟨by rw [hk]; trivial, htb, hbp⟩
          simp [hnsb, htb, hbp, hn4]
  have hsum_mod : ∀ (s : Finset P.Comp) (f g : P.Comp → ℕ),
      (∀ c ∈ s, f c % 2 = g c % 2) → (∑ c ∈ s, f c) % 2 = (∑ c ∈ s, g c) % 2 := by
    intro s f g hfg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      calc (∑ c ∈ insert a s, f c) % 2
          = (f a % 2 + (∑ c ∈ s, f c) % 2) % 2 := by rw [Finset.sum_insert ha, Nat.add_mod]
        _ = (g a % 2 + (∑ c ∈ s, g c) % 2) % 2 := by
            rw [hfg a (Finset.mem_insert_self a s), ih (fun c hc => hfg c (Finset.mem_insert_of_mem hc))]
        _ = (∑ c ∈ insert a s, g c) % 2 := by rw [← Nat.add_mod, ← Finset.sum_insert ha]
  have hHplus_mod : P.H_plus.card % 2 =
      (D.E_NSB.card + (Finset.univ.filter D.isTwoBad).card + D.badAll.card) % 2 := by
    rw [hHplus_sum, hsum_mod Finset.univ _ _ fun c _ => hmod_comp c]
    simp only [Finset.sum_add_distrib, ← Finset.sum_filter, hENSB_sum, Finset.sum_const, smul_eq_mul, mul_one,
      D.badAll_eq]
  have hAuxE_card : Fintype.card (AuxE D) =
      P.H_minus.card + D.E_NSB.card + 4 * D.TwoBadPairFin.card + 2 * D.UnmarkedBPFin.card +
      (if D.markedComp.isSome then 1 else 0) := by
    dsimp only [AuxE]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
    have hmark_c : Fintype.card { _u : Unit // D.markedComp.isSome } = if D.markedComp.isSome then 1 else 0 := by
      by_cases hm : D.markedComp.isSome <;> simp [hm, Fintype.card_subtype]
    rw [hmark_c]; omega
  obtain ⟨kEH, hkEH⟩ := hEH_even
  have htbC := D.tbCount
  rw [Nat.even_iff, hAuxE_card, D.marked_par]
  omega

private lemma aux_conn {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P)
    (hS_closed : ∀ e : E, e ∉ π → ∀ u v, G.ends e = s(u, v) → (u ∈ S ↔ v ∈ S))
    (hS_conn : ∀ u ∈ S, ∀ v ∈ S,
      ((G.restrictEdges (G.cutEdges V₁ \ π)).toSimpleGraph (fun e => hloop e.1)).Reachable u v) :
    ∀ x y : AuxV D, (auxGraph D).underlyingSimpleGraph.Reachable x y := by
  classical
  have hinl_reach : ∀ a b : S, (auxGraph D).underlyingSimpleGraph.Reachable (Sum.inl a) (Sum.inl b) := by
    intro a b
    obtain ⟨p⟩ := hS_conn a.1 a.2 b.1 b.2
    have hlift : ∀ {u w : V} (q : ((G.restrictEdges (G.cutEdges V₁ \ π)).toSimpleGraph (fun e => hloop e.1)).Walk u w)
        (hu : u ∈ S) (hw : w ∈ S),
        (auxGraph D).underlyingSimpleGraph.Reachable (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨w, hw⟩) := by
      intro u w q
      induction q with
      | nil => intro hu _; exact SimpleGraph.Reachable.refl _
      | @cons u v w huv _ ih =>
        intro hu hw
        obtain ⟨⟨e, he⟩, hends⟩ := huv
        change G.ends e = s(u, v) at hends
        have he_cut : e ∈ G.cutEdges V₁ := (Finset.mem_sdiff.mp he).1
        have he_npi : e ∉ π := (Finset.mem_sdiff.mp he).2
        have hv : v ∈ S := (hS_closed e he_npi u v hends).mp hu
        have he_Hm : e ∈ P.H_minus := by
          rw [P.H_minus_eq, P.E_H_eq]
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_npi, fun z hz => ?_⟩, he_cut⟩
          rw [hends, Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
        have huv_ne : u ≠ v := fun h => hloop e (by rw [hends, h]; exact Sym2.mk_isDiag_iff.mpr rfl)
        have hadj : (auxGraph D).underlyingSimpleGraph.Adj (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨v, hv⟩) := by
          refine ⟨fun h => huv_ne (congrArg Subtype.val (Sum.inl.inj h)), Sum.inl ⟨e, he_Hm⟩, ?_⟩
          change (sym2Subtype (G.ends e) (aux_Hm_S D ⟨e, he_Hm⟩)).map Sum.inl = s(Sum.inl ⟨u, hu⟩, Sum.inl ⟨v, hv⟩)
          have hsub : sym2Subtype (G.ends e) (aux_Hm_S D ⟨e, he_Hm⟩) = s(⟨u, hu⟩, ⟨v, hv⟩) := by
            apply Sym2.map.injective Subtype.val_injective
            rw [sym2Subtype_map_val (G.ends e) (aux_Hm_S D ⟨e, he_Hm⟩), hends]; rfl
          rw [hsub]; rfl
        exact hadj.reachable.trans (ih hv hw)
    exact hlift p a.2 b.2
  have hto_inl : ∀ x : AuxV D, ∃ v : S, (auxGraph D).underlyingSimpleGraph.Reachable x (Sum.inl v) := by
    intro x
    cases x with
    | inl v => exact ⟨v, SimpleGraph.Reachable.refl _⟩
    | inr x' => cases x' with
      | inl qb =>
        exact ⟨auxTbEnd D qb.1 qb.2 false,
          SimpleGraph.Adj.reachable ⟨by simp, Sum.inr (Sum.inr (Sum.inl (qb.1, qb.2, false))), rfl⟩⟩
      | inr x'' => cases x'' with
        | inl p =>
          exact ⟨auxBpEnd D p.1 (aux_unmarkedBP_prop D p).1 false,
            SimpleGraph.Adj.reachable ⟨by simp, Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, false)))), rfl⟩⟩
        | inr u =>
          have huS : u.1 ∈ S := (aux_midNSB_prop D u).1
          let c := P.compOf ⟨u.1, huS⟩
          have hu_in_c : u.1 ∈ P.Vc c := (P.mem_Vc_iff ⟨u.1, huS⟩ c).mpr rfl
          have hdeg_u2 : (D.E_NSB.filter fun e => u.1 ∈ G.ends e).card = 2 :=
            (aux_midNSB_prop D u).2
          obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < (D.E_NSB.filter fun e => u.1 ∈ G.ends e).card)
          obtain ⟨he₀N, hu_e₀⟩ := Finset.mem_filter.mp he₀
          rw [D.E_NSB_eq] at he₀N
          obtain ⟨he₀P, c', hc'N, he₀c'⟩ := Finset.mem_filter.mp he₀N
          have hcc' : c = c' := (P.H_plus_cover e₀ he₀P).unique
            ((P.Ec_mem_iff e₀ he₀P c).mpr ⟨u.1, hu_e₀, hu_in_c⟩) he₀c'
          have hcN : D.isNSBPath c := hcc' ▸ hc'N
          have hok := P.kind_ok c
          cases hk : P.kind c
          all_goals try (have h := ((D.isNSBPath_iff c).mp hcN).1; rw [hk] at h; exact False.elim h)
          case path vs es =>
            rw [hk] at hok
            have hlen2 : 2 ≤ vs.length := hok.1
            have helen : es.length + 1 = vs.length := hok.2.1
            have hdeg_c := lifted_comp_deg G (hk ▸ P.kind_ok c)
            obtain ⟨idx, hidx, hu_eq⟩ := List.mem_iff_getElem.mp ((hok.2.2.2.2.1 u.1).mp hu_in_c)
            have hv_S : ∀ (i : ℕ) (hi : i < vs.length), vs[i] ∈ S := fun i hi =>
              P.Vc_sub c ((hok.2.2.2.2.1 _).mpr (List.getElem_mem hi))
            have hstep : ∀ (i : ℕ) (hi : i + 1 < vs.length),
                (auxGraph D).underlyingSimpleGraph.Adj (auxMapNSB D ⟨vs[i]'(by omega), hv_S i (by omega)⟩)
                  (auxMapNSB D ⟨vs[i + 1]'hi, hv_S (i + 1) hi⟩) := by
              intro i hi
              have hei_ec : es[i]'(by omega) ∈ P.Ec c := (hok.2.2.2.2.2.1 _).mpr (List.getElem_mem _)
              have hei_N : es[i]'(by omega) ∈ D.E_NSB := by
                rw [D.E_NSB_eq]
                exact Finset.mem_filter.mpr ⟨by have h := hei_ec; rw [P.Ec_eq] at h; exact (Finset.mem_filter.mp h).1, c, hcN, hei_ec⟩
              have hei_ends : G.ends (es[i]'(by omega)) = s(vs[i]'(by omega), vs[i + 1]'hi) :=
                hok.2.2.2.2.2.2 i (by omega) (by omega) hi
              have hne_v : (⟨vs[i]'(by omega), hv_S i (by omega)⟩ : S) ≠ ⟨vs[i + 1]'hi, hv_S (i + 1) hi⟩ := by
                intro h; have h' : vs[i]'(by omega) = vs[i + 1]'hi := congrArg Subtype.val h
                exact hloop (es[i]'(by omega)) (by rw [hei_ends, h']; exact Sym2.mk_isDiag_iff.mpr rfl)
              refine ⟨(auxMapNSB_inj D).ne hne_v, Sum.inr (Sum.inl ⟨es[i]'(by omega), hei_N⟩), ?_⟩
              change (sym2Subtype (G.ends (es[i]'(by omega))) (aux_NSB_S D ⟨es[i]'(by omega), hei_N⟩)).map (auxMapNSB D) = _
              have hsub : sym2Subtype (G.ends (es[i]'(by omega))) (aux_NSB_S D ⟨es[i]'(by omega), hei_N⟩) =
                  s(⟨vs[i]'(by omega), hv_S i (by omega)⟩, ⟨vs[i + 1]'hi, hv_S (i + 1) hi⟩) := by
                apply Sym2.map.injective Subtype.val_injective
                rw [sym2Subtype_map_val (G.ends (es[i]'(by omega))) (aux_NSB_S D ⟨es[i]'(by omega), hei_N⟩), hei_ends]; rfl
              rw [hsub]; rfl
            have hreach0 : ∀ (i : ℕ) (hi : i < vs.length),
                (auxGraph D).underlyingSimpleGraph.Reachable (auxMapNSB D ⟨vs[i]'hi, hv_S i hi⟩)
                  (auxMapNSB D ⟨vs[0]'(by omega), hv_S 0 (by omega)⟩) := by
              intro i; induction i with
              | zero => intro _; exact SimpleGraph.Reachable.refl _
              | succ i ih => intro hi; exact (hstep i hi).symm.reachable.trans (ih (by omega))
            have hv0_nM : vs[0]'(by omega) ∉ D.MidNSB := by
              intro hM
              have h2 := (aux_midNSB_prop D ⟨vs[0]'(by omega), hM⟩).2
              have h1 : (D.E_NSB.filter fun e => vs[0]'(by omega) ∈ G.ends e).card =
                  ((P.Ec c).filter fun e => vs[0]'(by omega) ∈ G.ends e).card := by
                congr 1; ext e; simp only [Finset.mem_filter, D.E_NSB_eq]
                constructor
                · rintro ⟨⟨heP, _, _, _⟩, hv⟩
                  exact ⟨(P.Ec_mem_iff e heP c).mpr ⟨_, hv, (hok.2.2.2.2.1 _).mpr (List.getElem_mem _)⟩, hv⟩
                · rintro ⟨hec, hv⟩
                  exact ⟨⟨by rw [P.Ec_eq] at hec; exact (Finset.mem_filter.mp hec).1, c, hcN, hec⟩, hv⟩
              have hd0 := hdeg_c 0 (by omega); simp only [true_or, ↓reduceIte] at hd0
              rw [h1, hd0] at h2; omega
            have h0_inl : auxMapNSB D ⟨vs[0]'(by omega), hv_S 0 (by omega)⟩ =
                Sum.inl ⟨vs[0]'(by omega), hv_S 0 (by omega)⟩ := by
              dsimp only [auxMapNSB]; rw [dite_eq_right_of_eq_false (eq_false hv0_nM)]
            have hu_inr : auxMapNSB D ⟨vs[idx]'hidx, hv_S idx hidx⟩ = Sum.inr (Sum.inr (Sum.inr u)) := by
              dsimp only [auxMapNSB]
              have hM : vs[idx]'hidx ∈ D.MidNSB := hu_eq.symm ▸ u.2
              rw [dite_eq_left_of_eq_true (eq_true hM)]
              congr 3; exact Subtype.ext hu_eq
            refine ⟨⟨vs[0]'(by omega), hv_S 0 (by omega)⟩, ?_⟩
            rw [← hu_inr, ← h0_inl]; exact hreach0 idx hidx
  intro x y
  obtain ⟨vx, hvx⟩ := hto_inl x; obtain ⟨vy, hvy⟩ := hto_inl y
  exact hvx.trans ((hinl_reach vx vy).trans hvy.symm)

private theorem buildBalancedAux {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P)
    (hS_closed : ∀ e : E, e ∉ π → ∀ u v, G.ends e = s(u, v) → (u ∈ S ↔ v ∈ S))
    (hS_conn : ∀ u ∈ S, ∀ v ∈ S,
      ((G.restrictEdges (G.cutEdges V₁ \ π)).toSimpleGraph (fun e => hloop e.1)).Reachable u v) :
    Nonempty (BalancedAuxOutput G hloop π V₁ S P D) := by
  classical
  obtain ⟨A₁_raw, A₂_raw, hA_raw_disj, hA_raw_cov, hA_raw_bal⟩ :=
    (auxGraph D).exists_balanced_edge_partition (aux_even_deg D) (aux_even_edges D)
      (fun _ _ u _ v _ => aux_conn D hS_closed hS_conn u v)
  let swapMark : Bool :=
    if hm : D.markedComp.isSome then
      let c_m := D.markedComp.get hm
      let e_m : AuxE D := Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(), hm⟩)))
      if P.sideC c_m then decide (e_m ∈ A₁_raw) else decide (e_m ∈ A₂_raw)
    else false
  let A₁ : Finset (AuxE D) := if swapMark then A₂_raw else A₁_raw
  let A₂ : Finset (AuxE D) := if swapMark then A₁_raw else A₂_raw
  have hA_disj : Disjoint A₁ A₂ := by
    dsimp only [A₁, A₂]; split_ifs; exact hA_raw_disj.symm; exact hA_raw_disj
  have hA_cov : A₁ ∪ A₂ = Finset.univ := by
    dsimp only [A₁, A₂]; split_ifs; rw [Finset.union_comm]; exact hA_raw_cov; exact hA_raw_cov
  have hA_bal : ∀ x : AuxV D, (auxGraph D).subLoopDegree A₁ x = (auxGraph D).subLoopDegree A₂ x := by
    intro x; dsimp only [A₁, A₂]; split_ifs; exact (hA_raw_bal x).symm; exact hA_raw_bal x
  have hA_mem_iff : ∀ e : AuxE D, e ∈ A₂ ↔ e ∉ A₁ := fun e =>
    ⟨fun h2 h1 => Finset.disjoint_left.mp hA_disj h1 h2,
     fun h1 => (Finset.mem_union.mp (hA_cov ▸ Finset.mem_univ e)).resolve_left h1⟩
  have hA_mark_side : ∀ (hm : D.markedComp.isSome),
      let c_m := D.markedComp.get hm
      let e_m : AuxE D := Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(), hm⟩)))
      if P.sideC c_m then e_m ∈ A₂ else e_m ∈ A₁ := by
    intro hm; simp only [A₁, A₂, swapMark, hm, ↓reduceDIte]
    set c_m := D.markedComp.get hm
    set e_m : AuxE D := Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(), hm⟩)))
    have hor : e_m ∈ A₁_raw ∨ e_m ∈ A₂_raw := Finset.mem_union.mp (hA_raw_cov ▸ Finset.mem_univ e_m)
    cases hs : P.sideC c_m <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · by_cases h2 : e_m ∈ A₂_raw <;> simp [h2, hor.resolve_right]
    · by_cases h1 : e_m ∈ A₁_raw <;> simp [h1, hor.resolve_left]
  let F₁_cut : Finset E := P.H_minus.filter fun e => ∃ h : e ∈ P.H_minus, Sum.inl ⟨e, h⟩ ∈ A₁
  let F₂_cut : Finset E := P.H_minus \ F₁_cut
  let F₁_nsb : Finset E := D.E_NSB.filter fun e => ∃ h : e ∈ D.E_NSB, Sum.inr (Sum.inl ⟨e, h⟩) ∈ A₁
  let F₂_nsb : Finset E := D.E_NSB \ F₁_nsb
  let tbB1 (q : D.TwoBadPairFin) : Bool := decide (Sum.inr (Sum.inr (Sum.inl (q, false, false))) ∈ A₁)
  let tbB2 (q : D.TwoBadPairFin) : Bool := decide (Sum.inr (Sum.inr (Sum.inl (q, true, false))) ∈ A₁)
  let bpB (p : D.UnmarkedBPFin) : Bool := decide (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, false)))) ∈ A₁)
  -- Helper bridges: `F₁_cut/F₂_cut` and `F₁_nsb/F₂_nsb` cardinalities match `A₁/A₂` filter cardinalities!
  have hcut1 : ∀ v : V, (Finset.univ.filter fun e : P.H_minus => Sum.inl e ∈ A₁ ∧ v ∈ G.ends e.1).card =
      (F₁_cut.filter fun e => v ∈ G.ends e).card := fun v =>
    Finset.card_bij (fun e _ => e.1)
      (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨e.2, e.2, (Finset.mem_filter.mp he).2.1⟩, (Finset.mem_filter.mp he).2.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun e he => by
        obtain ⟨he1, hve⟩ := Finset.mem_filter.mp he
        obtain ⟨heH, _, hA⟩ := Finset.mem_filter.mp he1
        exact ⟨⟨e, heH⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, hve⟩, rfl⟩)
  have hcut2 : ∀ v : V, (Finset.univ.filter fun e : P.H_minus => Sum.inl e ∈ A₂ ∧ v ∈ G.ends e.1).card =
      (F₂_cut.filter fun e => v ∈ G.ends e).card := fun v =>
    Finset.card_bij (fun e _ => e.1)
      (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨e.2, fun h1 =>
        (hA_mem_iff _).mp (Finset.mem_filter.mp he).2.1 (Finset.mem_filter.mp h1).2.choose_spec⟩, (Finset.mem_filter.mp he).2.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun e he => by
        obtain ⟨he2, hve⟩ := Finset.mem_filter.mp he
        obtain ⟨heH, hn1⟩ := Finset.mem_sdiff.mp he2
        have hA2 : Sum.inl ⟨e, heH⟩ ∈ A₂ := (hA_mem_iff _).mpr fun hA1 =>
          hn1 (Finset.mem_filter.mpr ⟨heH, heH, hA1⟩)
        exact ⟨⟨e, heH⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA2, hve⟩, rfl⟩)
  have hcut_sum : ∀ v : V, (F₁_cut.filter fun e => v ∈ G.ends e).card + (F₂_cut.filter fun e => v ∈ G.ends e).card =
      (P.H_minus.filter fun e => v ∈ G.ends e).card := fun v => by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (Finset.disjoint_sdiff))]
    congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun h => by rcases h with ⟨h1, hv⟩ | ⟨⟨hH, _⟩, hv⟩; exact ⟨Finset.filter_subset _ _ h1, hv⟩; exact ⟨hH, hv⟩,
      fun ⟨hH, hv⟩ => by by_cases h1 : e ∈ F₁_cut; exact Or.inl ⟨h1, hv⟩; exact Or.inr ⟨⟨hH, h1⟩, hv⟩⟩
  have hnsb1 : ∀ v : V, (Finset.univ.filter fun e : D.E_NSB => Sum.inr (Sum.inl e) ∈ A₁ ∧ v ∈ G.ends e.1).card =
      (F₁_nsb.filter fun e => v ∈ G.ends e).card := fun v =>
    Finset.card_bij (fun e _ => e.1)
      (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨e.2, e.2, (Finset.mem_filter.mp he).2.1⟩, (Finset.mem_filter.mp he).2.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun e he => by
        obtain ⟨he1, hve⟩ := Finset.mem_filter.mp he
        obtain ⟨heN, _, hA⟩ := Finset.mem_filter.mp he1
        exact ⟨⟨e, heN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, hve⟩, rfl⟩)
  have hnsb2 : ∀ v : V, (Finset.univ.filter fun e : D.E_NSB => Sum.inr (Sum.inl e) ∈ A₂ ∧ v ∈ G.ends e.1).card =
      (F₂_nsb.filter fun e => v ∈ G.ends e).card := fun v =>
    Finset.card_bij (fun e _ => e.1)
      (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨e.2, fun h1 =>
        (hA_mem_iff _).mp (Finset.mem_filter.mp he).2.1 (Finset.mem_filter.mp h1).2.choose_spec⟩, (Finset.mem_filter.mp he).2.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun e he => by
        obtain ⟨he2, hve⟩ := Finset.mem_filter.mp he
        obtain ⟨heN, hn1⟩ := Finset.mem_sdiff.mp he2
        have hA2 : Sum.inr (Sum.inl ⟨e, heN⟩) ∈ A₂ := (hA_mem_iff _).mpr fun hA1 =>
          hn1 (Finset.mem_filter.mpr ⟨heN, heN, hA1⟩)
        exact ⟨⟨e, heN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA2, hve⟩, rfl⟩)
  have hnsb_sum : ∀ v : V, (F₁_nsb.filter fun e => v ∈ G.ends e).card + (F₂_nsb.filter fun e => v ∈ G.ends e).card =
      (D.E_NSB.filter fun e => v ∈ G.ends e).card := fun v => by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (Finset.disjoint_sdiff))]
    congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun h => by rcases h with ⟨h1, hv⟩ | ⟨⟨hN, _⟩, hv⟩; exact ⟨Finset.filter_subset _ _ h1, hv⟩; exact ⟨hN, hv⟩,
      fun ⟨hN, hv⟩ => by by_cases h1 : e ∈ F₁_nsb; exact Or.inl ⟨h1, hv⟩; exact Or.inr ⟨⟨hN, h1⟩, hv⟩⟩
  have htb_opp : ∀ (q : D.TwoBadPairFin) (b : Bool),
      (Sum.inr (Sum.inr (Sum.inl (q, b, true))) ∈ A₁) ↔
      (Sum.inr (Sum.inr (Sum.inl (q, b, false))) ∉ A₁) := by
    intro q b
    have hb := hA_bal (Sum.inr (Sum.inl (q, b)))
    rw [aux_deg_tb D A₁ q b, aux_deg_tb D A₂ q b] at hb
    simp only [hA_mem_iff] at hb
    by_cases h0 : Sum.inr (Sum.inr (Sum.inl (q, b, false))) ∈ A₁ <;>
      by_cases h1 : Sum.inr (Sum.inr (Sum.inl (q, b, true))) ∈ A₁ <;> simp [h0, h1] at hb ⊢
  have hbp_opp : ∀ p : D.UnmarkedBPFin,
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, true)))) ∈ A₁) ↔
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, false)))) ∉ A₁) := by
    intro p
    have hb := hA_bal (Sum.inr (Sum.inr (Sum.inl p)))
    rw [aux_deg_bp D A₁ p, aux_deg_bp D A₂ p] at hb
    simp only [hA_mem_iff] at hb
    by_cases h0 : Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, false)))) ∈ A₁ <;>
      by_cases h1 : Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, true)))) ∈ A₁ <;> simp [h0, h1] at hb ⊢
  have hmid_bal : ∀ v ∈ D.MidNSB,
      (F₁_nsb.filter fun e => v ∈ G.ends e).card = 1 ∧ (F₂_nsb.filter fun e => v ∈ G.ends e).card = 1 := by
    intro v hv
    have hb := hA_bal (Sum.inr (Sum.inr (Sum.inr ⟨v, hv⟩)))
    rw [aux_deg_mid D A₁ ⟨v, hv⟩, aux_deg_mid D A₂ ⟨v, hv⟩, hnsb1 v, hnsb2 v] at hb
    have hsum := hnsb_sum v
    have h2 : (D.E_NSB.filter fun e => v ∈ G.ends e).card = 2 := (aux_midNSB_prop D ⟨v, hv⟩).2
    omega
  -- Common helper for vertices with 0 extra aux edges (`iso`, `twoCyc`, `evenCyc`, `unmarkedOC`, internal `BP`):
  have hcut_pure : ∀ (v : S),
      ¬ D.isNSBPath (P.compOf v) → ¬ D.isTwoBad (P.compOf v) →
      ¬ (D.isBadPath (P.compOf v) ∧ some (P.compOf v) ≠ D.markedComp) →
      some (P.compOf v) ≠ D.markedComp →
      (F₁_cut.filter fun e => v.1 ∈ G.ends e).card = (F₂_cut.filter fun e => v.1 ∈ G.ends e).card := by
    intro v hn1 hn2 hn3 hnm
    have hb := hA_bal (Sum.inl v)
    rw [aux_deg_inl D A₁ v, aux_deg_inl D A₂ v, hcut1 v.1, hcut2 v.1] at hb
    have hz1 := aux_zero_terms D A₁ v; have hz2 := aux_zero_terms D A₂ v
    rw [hz1.1 hn1, hz1.2.1 hn2, hz1.2.2.1 hn3, hz1.2.2.2 hnm,
        hz2.1 hn1, hz2.2.1 hn2, hz2.2.2.1 hn3, hz2.2.2.2 hnm] at hb
    simp only [ite_self, add_zero] at hb; exact hb
  refine ⟨{
    F₁_cut := F₁_cut, F₂_cut := F₂_cut, F₁_nsb := F₁_nsb, F₂_nsb := F₂_nsb,
    tbB1 := tbB1, tbB2 := tbB2, bpB := bpB,
    F1_cut_sub := Finset.filter_subset _ _, F2_cut_eq := rfl,
    F1_nsb_sub := Finset.filter_subset _ _, F2_nsb_eq := rfl,
    mid_bal := hmid_bal,
    deg_iso := ?_, deg_twoCyc := ?_, deg_evenCyc := ?_,
    deg_unmarkedOC := ?_, deg_markedOC := ?_,
    deg_twoBad := ?_, deg_unmarkedBP := ?_, deg_markedBP := ?_, deg_nsb := ?_ }⟩
  · intro v hk_iso
    set c := P.compOf v
    cases hk : P.kind c <;> rw [hk] at hk_iso <;> try exact False.elim hk_iso
    case iso w =>
      have hok := hk ▸ P.kind_ok c
      have hdeg_c := lifted_comp_deg G hok
      have hd0 : ((P.Ec c).filter fun e => v.1 ∈ G.ends e).card = 0 :=
        (Finset.mem_singleton.mp (hok.1 ▸ (P.mem_Vc_iff v c).mpr rfl)) ▸ hdeg_c
      have h4 : (P.H_minus.filter fun e => v.1 ∈ G.ends e).card + ((P.Ec c).filter fun e => v.1 ∈ G.ends e).card = 4 := P.deg_sum4 v
      have hsum := hcut_sum v.1
      have hn1 : ¬ D.isNSBPath c := fun h => by have h' := ((D.isNSBPath_iff c).mp h).1; rw [hk] at h'; exact h'
      have hn2 : ¬ D.isTwoBad c := fun h => by
        obtain ⟨c', hc'⟩ := (D.isTwoBad_iff c).mp h; have hb := ((D.PairsWith_iff c c').mp hc').2.2; rw [hk] at hb; exact hb
      have hn3 : ¬ D.isBadPath c := fun h => by have h' := (D.isBadPath_iff c).mp h; rw [hk] at h'; exact h'
      have hn4 : ¬ D.isOddCyc c := fun h => by have h' := (D.isOddCyc_iff c).mp h; rw [hk] at h'; exact h'
      have hnm : some c ≠ D.markedComp := fun h => by rcases D.marked_mem c h.symm with h' | h'; exact hn3 h'; exact hn4 h'
      have heq := hcut_pure v hn1 hn2 (fun h => hn3 h.1) hnm; omega
  · intro v hk_tc
    set c := P.compOf v
    cases hk : P.kind c <;> rw [hk] at hk_tc <;> try exact False.elim hk_tc
    case twoCyc u w e₁ e₂ =>
      have hok := hk ▸ P.kind_ok c
      have hdeg_c := lifted_comp_deg G hok
      have hd2 := hdeg_c v.1 ((P.mem_Vc_iff v c).mpr rfl)
      have h4 : (P.H_minus.filter fun e => v.1 ∈ G.ends e).card + ((P.Ec c).filter fun e => v.1 ∈ G.ends e).card = 4 := P.deg_sum4 v
      have hsum := hcut_sum v.1
      have hn1 : ¬ D.isNSBPath c := fun h => by have h' := ((D.isNSBPath_iff c).mp h).1; rw [hk] at h'; exact h'
      have hn2 : ¬ D.isTwoBad c := fun h => by
        obtain ⟨c', hc'⟩ := (D.isTwoBad_iff c).mp h; have hb := ((D.PairsWith_iff c c').mp hc').2.2; rw [hk] at hb; exact hb
      have hn3 : ¬ D.isBadPath c := fun h => by have h' := (D.isBadPath_iff c).mp h; rw [hk] at h'; exact h'
      have hn4 : ¬ D.isOddCyc c := fun h => by have h' := (D.isOddCyc_iff c).mp h; rw [hk] at h'; exact h'
      have hnm : some c ≠ D.markedComp := fun h => by rcases D.marked_mem c h.symm with h' | h'; exact hn3 h'; exact hn4 h'
      have heq := hcut_pure v hn1 hn2 (fun h => hn3 h.1) hnm; omega
  · intro v hk_ec
    set c := P.compOf v
    cases hk : P.kind c <;> rw [hk] at hk_ec <;> try exact False.elim hk_ec
    case evenCyc vs es =>
      have hok := hk ▸ P.kind_ok c
      have hdeg_c := lifted_comp_deg G hok
      have hd2 := hdeg_c v.1 ((P.mem_Vc_iff v c).mpr rfl)
      have h4 : (P.H_minus.filter fun e => v.1 ∈ G.ends e).card + ((P.Ec c).filter fun e => v.1 ∈ G.ends e).card = 4 := P.deg_sum4 v
      have hsum := hcut_sum v.1
      have hn1 : ¬ D.isNSBPath c := fun h => by have h' := ((D.isNSBPath_iff c).mp h).1; rw [hk] at h'; exact h'
      have hn2 : ¬ D.isTwoBad c := fun h => by
        obtain ⟨c', hc'⟩ := (D.isTwoBad_iff c).mp h; have hb := ((D.PairsWith_iff c c').mp hc').2.2; rw [hk] at hb; exact hb
      have hn3 : ¬ D.isBadPath c := fun h => by have h' := (D.isBadPath_iff c).mp h; rw [hk] at h'; exact h'
      have hn4 : ¬ D.isOddCyc c := fun h => by have h' := (D.isOddCyc_iff c).mp h; rw [hk] at h'; exact h'
      have hnm : some c ≠ D.markedComp := fun h => by rcases D.marked_mem c h.symm with h' | h'; exact hn3 h'; exact hn4 h'
      have heq := hcut_pure v hn1 hn2 (fun h => hn3 h.1) hnm; omega
  · intro v hoc hnm
    set c := P.compOf v
    have hk := D.ocSpec c hoc
    have hdeg_c := lifted_comp_deg G (hk ▸ P.kind_ok c)
    have hd2 := hdeg_c v.1 ((P.mem_Vc_iff v c).mpr rfl)
    have h4 : (P.H_minus.filter fun e => v.1 ∈ G.ends e).card + ((P.Ec c).filter fun e => v.1 ∈ G.ends e).card = 4 := P.deg_sum4 v
    have hsum := hcut_sum v.1
    have hn1 : ¬ D.isNSBPath c := fun h => by have h' := ((D.isNSBPath_iff c).mp h).1; rw [hk] at h'; exact h'
    have hn2 : ¬ D.isTwoBad c := fun h => by
      obtain ⟨c', hc'⟩ := (D.isTwoBad_iff c).mp h; have hb := ((D.PairsWith_iff c c').mp hc').2.2; rw [hk] at hb; exact hb
    have hn3 : ¬ D.isBadPath c := fun h => by have h' := (D.isBadPath_iff c).mp h; rw [hk] at h'; exact h'
    have heq := hcut_pure v hn1 hn2 (fun h => hn3 h.1) hnm; omega
  · intro v hoc hmk
    set c := P.compOf v
    have hk := D.ocSpec c hoc
    have hdeg_c := lifted_comp_deg G (hk ▸ P.kind_ok c)
    have hd2 := hdeg_c v.1 ((P.mem_Vc_iff v c).mpr rfl)
    have h4 : (P.H_minus.filter fun e => v.1 ∈ G.ends e).card + ((P.Ec c).filter fun e => v.1 ∈ G.ends e).card = 4 := P.deg_sum4 v
    have hsum := hcut_sum v.1
    have hn1 : ¬ D.isNSBPath c := fun h => by have h' := ((D.isNSBPath_iff c).mp h).1; rw [hk] at h'; exact h'
    have hn2 : ¬ D.isTwoBad c := fun h => by
      obtain ⟨c', hc'⟩ := (D.isTwoBad_iff c).mp h; have hb := ((D.PairsWith_iff c c').mp hc').2.2; rw [hk] at hb; exact hb
    have hn3 : ¬ D.isBadPath c := fun h => by have h' := (D.isBadPath_iff c).mp h; rw [hk] at h'; exact h'
    have hm : D.markedComp.isSome := by rw [← hmk]; rfl
    have hcm_eq : D.markedComp.get hm = c := Option.some.inj ((Option.some_get hm).trans hmk.symm)
    have hnbp_m : ¬ D.isBadPath (D.markedComp.get hm) := hcm_eq ▸ hn3
    have hb := hA_bal (Sum.inl v)
    rw [aux_deg_inl D A₁ v, aux_deg_inl D A₂ v, hcut1 v.1, hcut2 v.1] at hb
    have hz1 := aux_zero_terms D A₁ v; have hz2 := aux_zero_terms D A₂ v
    rw [hz1.1 hn1, hz1.2.1 hn2, hz1.2.2.1 (fun h => hn3 h.1),
        hz2.1 hn1, hz2.2.1 hn2, hz2.2.2.1 (fun h => hn3 h.1)] at hb
    have huniv_eq : (Finset.univ : Finset { _u : Unit // D.markedComp.isSome }) = {⟨(), hm⟩} := by
      ext ⟨⟨⟩, _⟩; simp
    rw [huniv_eq, Finset.sum_singleton, Finset.sum_singleton] at hb
    simp only [ite_self, add_zero] at hb
    set e_m : AuxE D := Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(), hm⟩)))
    have he : (auxGraph D).ends e_m = auxMarkedEnds D hm := rfl
    dsimp only [auxMarkedEnds] at he; rw [dite_eq_right_of_eq_false (eq_false hnbp_m)] at he
    rw [(auxGraph D).incCount_eq_ends _ _ _ _ he] at hb
    have hlen_oc : 0 < (D.ocData c hoc).1.length := by
      have hok := P.kind_ok c; rw [hk] at hok; have h3 : 3 ≤ (D.ocData c hoc).1.length := hok.1; omega
    have hstart : (auxOcStart D (D.markedComp.get hm) ((D.marked_mem _ (Option.some_get hm).symm).resolve_left hnbp_m)).1 =
        (D.ocData c hoc).1[0]'hlen_oc := by
      have haux : ∀ (c' : P.Comp) (hc' : D.isOddCyc c'), c' = c → (auxOcStart D c' hc').1 = (auxOcStart D c hoc).1 := by
        rintro c' hc' rfl; rfl
      rw [haux _ _ hcm_eq]; rfl
    have hms := hA_mark_side hm; dsimp only at hms
    rw [hcm_eq] at hms
    dsimp only [e_m] at hb
    dsimp only
    split_ifs with hv0 hs
    · have hveq : (Sum.inl (auxOcStart D (D.markedComp.get hm)
          ((D.marked_mem _ (Option.some_get hm).symm).resolve_left hnbp_m)) : AuxV D) = Sum.inl v := by
        congr 1; apply Subtype.ext; exact hstart.trans hv0.symm
      simp only [hveq, ↓reduceIte] at hb
      dsimp only [c] at hms; simp only [hs, ↓reduceIte] at hms
      have hnA1 : e_m ∉ A₁ := fun h1 => Finset.disjoint_left.mp hA_disj h1 hms
      dsimp only [e_m] at hms hnA1
      simp only [hnA1, hms, ↓reduceIte] at hb; omega
    · have hveq : (Sum.inl (auxOcStart D (D.markedComp.get hm)
          ((D.marked_mem _ (Option.some_get hm).symm).resolve_left hnbp_m)) : AuxV D) = Sum.inl v := by
        congr 1; apply Subtype.ext; exact hstart.trans hv0.symm
      simp only [hveq, ↓reduceIte] at hb
      have hsf : P.sideC (P.compOf v) = false := Bool.eq_false_iff.mpr hs
      dsimp only [c] at hms; simp only [hsf, Bool.false_eq_true, ↓reduceIte] at hms
      have hnA2 : e_m ∉ A₂ := fun h2 => Finset.disjoint_left.mp hA_disj hms h2
      dsimp only [e_m] at hms hnA2
      simp only [hms, hnA2, ↓reduceIte] at hb; omega
    · have hvne : (Sum.inl (auxOcStart D (D.markedComp.get hm)
          ((D.marked_mem _ (Option.some_get hm).symm).resolve_left hnbp_m)) : AuxV D) ≠ Sum.inl v := fun h =>
        hv0 ((congrArg Subtype.val (Sum.inl.inj h)).symm.trans hstart)
      simp only [hvne, ↓reduceIte, add_zero, ite_self] at hb; omega
  · intro q
    have haux_one : ∀ (b₁ b₂ : Bool),
        let v := auxTbEnd D q b₁ b₂
        let b : Bool := if b₂ then !(if b₁ then tbB2 q else tbB1 q) else (if b₁ then tbB2 q else tbB1 q)
        (F₁_cut.filter fun e => v.1 ∈ G.ends e).card = (if b then 1 else 2) ∧
        (F₂_cut.filter fun e => v.1 ∈ G.ends e).card = (if b then 2 else 1) := by
      intro b₁ b₂
      set v := auxTbEnd D q b₁ b₂
      set c := P.compOf v
      rcases D.tbSpec q with ⟨_, _, hVc1, hVc2, hEc1, hEc2, _, _, _, _, _, _, _, _, he12_e, he34_e⟩
      have hcv : c = (if b₂ then q.1.2 else q.1.1) := by
        apply (P.mem_Vc_iff v _).mp
        cases b₁ <;> cases b₂ <;> simp [v, auxTbEnd, hVc1, hVc2]
      have htb : D.isTwoBad c := (D.tbCover c).mpr ⟨q, by cases b₂ <;> simp [hcv]⟩
      have hn1 : ¬ D.isNSBPath c := fun h => ((D.isNSBPath_iff c).mp h).2.1 htb
      have hcard_Ec1 : (P.Ec c).card = 1 := by
        cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcv <;> rw [hcv]
        · rw [hEc1, Finset.card_singleton]
        · rw [hEc2, Finset.card_singleton]
      have hdv1 : ((P.Ec c).filter fun e => v.1 ∈ G.ends e).card = 1 := by
        cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcv <;> rw [hcv]
        · rw [hEc1, Finset.filter_singleton]; simp [v, auxTbEnd, he12_e]
        · rw [hEc2, Finset.filter_singleton]; simp [v, auxTbEnd, he34_e]
        · rw [hEc1, Finset.filter_singleton]; simp [v, auxTbEnd, he12_e]
        · rw [hEc2, Finset.filter_singleton]; simp [v, auxTbEnd, he34_e]
      have hn3 : ¬ D.isBadPath c := fun hbp => by
        have hok := P.kind_ok c; rw [(D.bpSpec c hbp).1] at hok
        have h3 : (P.Ec c).card = 3 := by
          have hEq : [(D.bpData c hbp).2.1, (D.bpData c hbp).2.2.1, (D.bpData c hbp).2.2.2.1].toFinset = P.Ec c := by
            ext f; simp [hok.2.2.2.2.2.1 f]
          rw [← hEq, List.toFinset_card_of_nodup hok.2.2.2.1]; rfl
        omega
      have hn4 : ¬ D.isOddCyc c := fun hoc => by
        have hok := P.kind_ok c; rw [D.ocSpec c hoc] at hok
        have hge3 : 3 ≤ (P.Ec c).card := by
          have hEq : (D.ocData c hoc).2.toFinset = P.Ec c := by
            ext f; simp [hok.2.2.2.2.2.2.1 f]
          rw [← hEq, List.toFinset_card_of_nodup hok.2.2.2.2.1]
          have := hok.1; have := hok.2.2.1; omega
        omega
      have hnm : some c ≠ D.markedComp := fun h => by rcases D.marked_mem c h.symm with h' | h'; exact hn3 h'; exact hn4 h'
      have hb := hA_bal (Sum.inl v)
      rw [aux_deg_inl D A₁ v, aux_deg_inl D A₂ v, hcut1 v.1, hcut2 v.1] at hb
      have hz1 := aux_zero_terms D A₁ v; have hz2 := aux_zero_terms D A₂ v
      rw [hz1.1 hn1, hz1.2.2.1 (fun h => hn3 h.1), hz1.2.2.2 hnm,
          hz2.1 hn1, hz2.2.2.1 (fun h => hn3 h.1), hz2.2.2.2 hnm] at hb
      have hcnt : ∀ A : Finset (AuxE D),
          (Finset.univ.filter fun t : D.TwoBadPairFin × Bool × Bool =>
            Sum.inr (Sum.inr (Sum.inl t)) ∈ A ∧ auxTbEnd D t.1 t.2.1 t.2.2 = v).card =
          if Sum.inr (Sum.inr (Sum.inl (q, b₁, b₂))) ∈ A then 1 else 0 := fun A => by
        by_cases hA : Sum.inr (Sum.inr (Sum.inl (q, b₁, b₂))) ∈ A
        · simp only [hA, ↓reduceIte]
          have hflt : (Finset.univ.filter fun t : D.TwoBadPairFin × Bool × Bool =>
              Sum.inr (Sum.inr (Sum.inl t)) ∈ A ∧ auxTbEnd D t.1 t.2.1 t.2.2 = v) = {(q, b₁, b₂)} := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun ⟨_, ht⟩ => auxTbEnd_inj D (a₁ := t) (a₂ := (q, b₁, b₂)) ht, fun h => h ▸ ⟨hA, rfl⟩⟩
          rw [hflt, Finset.card_singleton]
        · simp only [hA, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro t ht; have heq := auxTbEnd_inj D (a₁ := t) (a₂ := (q, b₁, b₂)) (Finset.mem_filter.mp ht).2.2
          exact hA (heq ▸ (Finset.mem_filter.mp ht).2.1)
      rw [hcnt A₁, hcnt A₂] at hb
      simp only [hA_mem_iff] at hb
      have h4 : (P.H_minus.filter fun e => v.1 ∈ G.ends e).card + ((P.Ec c).filter fun e => v.1 ∈ G.ends e).card = 4 := P.deg_sum4 v
      have hsum := hcut_sum v.1
      have hmem_b : (Sum.inr (Sum.inr (Sum.inl (q, b₁, b₂))) ∈ A₁) ↔
          ((if b₂ then !(if b₁ then tbB2 q else tbB1 q) else (if b₁ then tbB2 q else tbB1 q)) = true) := by
        cases b₁ <;> cases b₂ <;> simp [tbB1, tbB2, htb_opp]
      by_cases hA1 : Sum.inr (Sum.inr (Sum.inl (q, b₁, b₂))) ∈ A₁
      · have hbt := hmem_b.mp hA1
        simp only [hA1, not_true_eq_false, ↓reduceIte, ite_self, add_zero] at hb
        simp only [hbt, ↓reduceIte]; omega
      · have hbf : (if b₂ then !(if b₁ then tbB2 q else tbB1 q) else (if b₁ then tbB2 q else tbB1 q)) = false :=
          Bool.eq_false_iff.mpr fun ht => hA1 (hmem_b.mpr ht)
        simp only [hA1, not_false_eq_true, ↓reduceIte, ite_self, add_zero] at hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact haux_one false false
    · cases hb : tbB1 q <;> (have h := haux_one false true; simp only [auxTbEnd, hb, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h)
    · exact haux_one true false
    · cases hb : tbB2 q <;> (have h := haux_one true true; simp only [auxTbEnd, hb, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h)
  · intro p
    have hp := aux_unmarkedBP_prop D p
    have hbp : D.isBadPath p.1 := hp.1
    have hnm : some p.1 ≠ D.markedComp := hp.2
    have hk := (D.bpSpec p.1 hbp).1
    have hok := P.kind_ok p.1; rw [hk] at hok
    have hdeg_c := lifted_comp_deg G (hk ▸ P.kind_ok p.1)
    set d := D.bpData p.1 hbp
    have hvs_mem : ∀ w ∈ [d.1.1, d.1.2.1, d.1.2.2.1, d.1.2.2.2], w ∈ P.Vc p.1 :=
      fun w hw => (hok.2.2.2.2.1 w).mpr hw
    have hn1 : ¬ D.isNSBPath p.1 := fun h => ((D.isNSBPath_iff p.1).mp h).2.2 hbp
    have hn2 : ¬ D.isTwoBad p.1 := fun h => by
      obtain ⟨c', hc'⟩ := (D.isTwoBad_iff p.1).mp h
      have hb := ((D.PairsWith_iff p.1 c').mp hc').2.2; rw [hk] at hb; exact hb
    have hbp_vert : ∀ (idx : ℕ) (hidx : idx < 4),
        let v : S := ⟨[d.1.1, d.1.2.1, d.1.2.2.1, d.1.2.2.2][idx]'hidx, P.Vc_sub p.1 (hvs_mem _ (List.getElem_mem _))⟩
        if idx = 0 then
          (F₁_cut.filter fun e => v.1 ∈ G.ends e).card = (if bpB p then 1 else 2) ∧
          (F₂_cut.filter fun e => v.1 ∈ G.ends e).card = (if bpB p then 2 else 1)
        else if idx = 3 then
          (F₁_cut.filter fun e => v.1 ∈ G.ends e).card = (if bpB p then 2 else 1) ∧
          (F₂_cut.filter fun e => v.1 ∈ G.ends e).card = (if bpB p then 1 else 2)
        else
          (F₁_cut.filter fun e => v.1 ∈ G.ends e).card = 1 ∧
          (F₂_cut.filter fun e => v.1 ∈ G.ends e).card = 1 := by
      intro idx hidx
      set v : S := ⟨[d.1.1, d.1.2.1, d.1.2.2.1, d.1.2.2.2][idx]'hidx, P.Vc_sub p.1 (hvs_mem _ (List.getElem_mem _))⟩
      have hcp : P.compOf v = p.1 := (P.mem_Vc_iff v p.1).mp (hvs_mem _ (List.getElem_mem _))
      have hdv := hdeg_c idx hidx
      change ((P.Ec p.1).filter fun e => v.1 ∈ G.ends e).card = _ at hdv
      simp only [List.length_cons, List.length_nil] at hdv
      have h4 : (P.H_minus.filter fun e => v.1 ∈ G.ends e).card + ((P.Ec p.1).filter fun e => v.1 ∈ G.ends e).card = 4 := by
        simpa [hcp] using P.deg_sum4 v
      have hsum := hcut_sum v.1
      have hb := hA_bal (Sum.inl v)
      rw [aux_deg_inl D A₁ v, aux_deg_inl D A₂ v, hcut1 v.1, hcut2 v.1] at hb
      have hz1 := aux_zero_terms D A₁ v; have hz2 := aux_zero_terms D A₂ v
      rw [hcp] at hz1 hz2
      rw [hz1.1 hn1, hz1.2.1 hn2, hz1.2.2.2 hnm, hz2.1 hn1, hz2.2.1 hn2, hz2.2.2.2 hnm] at hb
      have hnd := hok.2.2.1
      have hv0 : (auxBpEnd D p.1 (aux_unmarkedBP_prop D p).1 false).1 = d.1.1 := by dsimp only [auxBpEnd, d]; simp
      have hv3 : (auxBpEnd D p.1 (aux_unmarkedBP_prop D p).1 true).1 = d.1.2.2.2 := by dsimp only [auxBpEnd, d]; simp
      by_cases h0 : idx = 0
      · subst h0; simp only [↓reduceIte, true_or] at hdv ⊢
        have hv_eq : auxBpEnd D p.1 (aux_unmarkedBP_prop D p).1 false = v := Subtype.ext hv0
        have hcnt : ∀ A : Finset (AuxE D),
            (Finset.univ.filter fun t : D.UnmarkedBPFin × Bool =>
              Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) ∈ A ∧
              auxBpEnd D t.1.1 (aux_unmarkedBP_prop D t.1).1 t.2 = v).card =
            if Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, false)))) ∈ A then 1 else 0 := fun A => by
          by_cases hA : Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, false)))) ∈ A
          · simp only [hA, ↓reduceIte]
            have hflt : (Finset.univ.filter fun t : D.UnmarkedBPFin × Bool =>
                Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) ∈ A ∧
                auxBpEnd D t.1.1 (aux_unmarkedBP_prop D t.1).1 t.2 = v) = {(p, false)} := by
              ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun ⟨_, ht⟩ => auxBpEnd_inj D (a₁ := t) (a₂ := (p, false)) (ht.trans hv_eq.symm), fun h => h ▸ ⟨hA, hv_eq⟩⟩
            rw [hflt, Finset.card_singleton]
          · simp only [hA, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro t ht; have heq := auxBpEnd_inj D (a₁ := t) (a₂ := (p, false)) ((Finset.mem_filter.mp ht).2.2.trans hv_eq.symm)
            exact hA (heq ▸ (Finset.mem_filter.mp ht).2.1)
        rw [hcnt A₁, hcnt A₂] at hb; simp only [hA_mem_iff] at hb
        by_cases hA1 : Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, false)))) ∈ A₁
        · simp only [hA1, not_true_eq_false, ↓reduceIte, ite_self, add_zero] at hb
          simp only [bpB, hA1, decide_true, ↓reduceIte]; omega
        · simp only [hA1, not_false_eq_true, ↓reduceIte, ite_self, add_zero] at hb
          simp only [bpB, hA1, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      · by_cases h3 : idx = 3
        · subst h3; simp only [h0, ↓reduceIte, or_true] at hdv ⊢
          have hv_eq : auxBpEnd D p.1 (aux_unmarkedBP_prop D p).1 true = v := Subtype.ext hv3
          have hcnt : ∀ A : Finset (AuxE D),
              (Finset.univ.filter fun t : D.UnmarkedBPFin × Bool =>
                Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) ∈ A ∧
                auxBpEnd D t.1.1 (aux_unmarkedBP_prop D t.1).1 t.2 = v).card =
              if Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, true)))) ∈ A then 1 else 0 := fun A => by
            by_cases hA : Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, true)))) ∈ A
            · simp only [hA, ↓reduceIte]
              have hflt : (Finset.univ.filter fun t : D.UnmarkedBPFin × Bool =>
                  Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) ∈ A ∧
                  auxBpEnd D t.1.1 (aux_unmarkedBP_prop D t.1).1 t.2 = v) = {(p, true)} := by
                ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                exact ⟨fun ⟨_, ht⟩ => auxBpEnd_inj D (a₁ := t) (a₂ := (p, true)) (ht.trans hv_eq.symm), fun h => h ▸ ⟨hA, hv_eq⟩⟩
              rw [hflt, Finset.card_singleton]
            · simp only [hA, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro t ht; have heq := auxBpEnd_inj D (a₁ := t) (a₂ := (p, true)) ((Finset.mem_filter.mp ht).2.2.trans hv_eq.symm)
              exact hA (heq ▸ (Finset.mem_filter.mp ht).2.1)
          rw [hcnt A₁, hcnt A₂] at hb; simp only [hA_mem_iff, hbp_opp p] at hb
          by_cases hA1 : Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, false)))) ∈ A₁
          · simp only [hA1, not_true_eq_false, not_false_eq_true, ↓reduceIte, ite_self, add_zero] at hb
            simp only [bpB, hA1, decide_true, ↓reduceIte]; omega
          · simp only [hA1, not_false_eq_true, not_true_eq_false, ↓reduceIte, ite_self, add_zero] at hb
            simp only [bpB, hA1, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [h0, h3, ↓reduceIte]
          have hdv2 : ((P.Ec p.1).filter fun e => v.1 ∈ G.ends e).card = 2 := by rw [hdv]; split_ifs <;> omega
          have hlen4 : [d.1.1, d.1.2.1, d.1.2.2.1, d.1.2.2.2].length = 4 := rfl
          have hcnt0 : ∀ A : Finset (AuxE D),
              (Finset.univ.filter fun t : D.UnmarkedBPFin × Bool =>
                Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) ∈ A ∧
                auxBpEnd D t.1.1 (aux_unmarkedBP_prop D t.1).1 t.2 = v).card = 0 := fun A => by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            rintro ⟨p', b⟩ ht
            have heq := (Finset.mem_filter.mp ht).2.2
            have hp_eq : p' = p := by
              apply Subtype.ext; by_contra hne
              have hv_p' : v.1 ∈ P.Vc p'.1 := by
                rw [← congrArg Subtype.val heq]; dsimp only [auxBpEnd]
                have hok' := P.kind_ok p'.1; rw [(D.bpSpec p'.1 (aux_unmarkedBP_prop D p').1).1] at hok'
                split_ifs <;> exact (hok'.2.2.2.2.1 _).mpr (by simp)
              exact hne (hcp.symm.trans ((P.mem_Vc_iff v p'.1).mp hv_p')).symm
            subst hp_eq
            have hval := congrArg Subtype.val heq
            cases b
            · rw [hv0] at hval
              have hf := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd
                (a₁ := ⟨0, by omega⟩) (a₂ := ⟨idx, by omega⟩) hval); dsimp at hf; exact h0 hf.symm
            · rw [hv3] at hval
              have hf := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd
                (a₁ := ⟨3, by omega⟩) (a₂ := ⟨idx, by omega⟩) hval); dsimp at hf; exact h3 hf.symm
          rw [hcnt0 A₁, hcnt0 A₂] at hb; simp only [ite_self, add_zero] at hb; omega
    exact ⟨by have h := hbp_vert 0 (by omega); simp only [↓reduceIte] at h; exact h,
           by have h := hbp_vert 1 (by omega); simp only [(by decide : (1 : ℕ) ≠ 0), (by decide : (1 : ℕ) ≠ 3), ↓reduceIte] at h; exact h,
           by have h := hbp_vert 2 (by omega); simp only [(by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 3), ↓reduceIte] at h; exact h,
           by have h := hbp_vert 3 (by omega); simp only [(by decide : (3 : ℕ) ≠ 0), ↓reduceIte] at h; exact h⟩
  · intro c hbp hmk
    have hk := (D.bpSpec c hbp).1
    have hok := P.kind_ok c; rw [hk] at hok
    have hdeg_c := lifted_comp_deg G (hk ▸ P.kind_ok c)
    set d := D.bpData c hbp
    have hvs_mem : ∀ w ∈ [d.1.1, d.1.2.1, d.1.2.2.1, d.1.2.2.2], w ∈ P.Vc c :=
      fun w hw => (hok.2.2.2.2.1 w).mpr hw
    have hn1 : ¬ D.isNSBPath c := fun h => ((D.isNSBPath_iff c).mp h).2.2 hbp
    have hn2 : ¬ D.isTwoBad c := fun h => by
      obtain ⟨c', hc'⟩ := (D.isTwoBad_iff c).mp h
      have hb := ((D.PairsWith_iff c c').mp hc').2.2; rw [hk] at hb; exact hb
    have hm : D.markedComp.isSome := by rw [← hmk]; rfl
    have hcm_eq : D.markedComp.get hm = c := Option.some.inj ((Option.some_get hm).trans hmk.symm)
    have hbp_m : D.isBadPath (D.markedComp.get hm) := hcm_eq ▸ hbp
    have hms := hA_mark_side hm; dsimp only at hms; rw [hcm_eq] at hms
    set e_m : AuxE D := Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(), hm⟩)))
    have he : (auxGraph D).ends e_m = auxMarkedEnds D hm := rfl
    dsimp only [auxMarkedEnds] at he; rw [dite_eq_left_of_eq_true (eq_true hbp_m)] at he
    have haux_bp : ∀ (c' : P.Comp) (hc' : D.isBadPath c') (b : Bool), c' = c →
        (auxBpEnd D c' hc' b).1 = (auxBpEnd D c hbp b).1 := by
      rintro c' hc' b rfl; rfl
    have hv0 : (auxBpEnd D (D.markedComp.get hm) hbp_m false).1 = d.1.1 := by
      rw [haux_bp _ _ _ hcm_eq]; dsimp only [auxBpEnd, d]; simp
    have hv3 : (auxBpEnd D (D.markedComp.get hm) hbp_m true).1 = d.1.2.2.2 := by
      rw [haux_bp _ _ _ hcm_eq]; dsimp only [auxBpEnd, d]; simp
    have hlen4 : [d.1.1, d.1.2.1, d.1.2.2.1, d.1.2.2.2].length = 4 := rfl
    have hmbp_vert : ∀ (idx : ℕ) (hidx : idx < 4),
        let v : S := ⟨[d.1.1, d.1.2.1, d.1.2.2.1, d.1.2.2.2][idx]'hidx, P.Vc_sub c (hvs_mem _ (List.getElem_mem _))⟩
        if idx = 0 ∨ idx = 3 then
          (F₁_cut.filter fun e => v.1 ∈ G.ends e).card = (if P.sideC c then 2 else 1) ∧
          (F₂_cut.filter fun e => v.1 ∈ G.ends e).card = (if P.sideC c then 1 else 2)
        else
          (F₁_cut.filter fun e => v.1 ∈ G.ends e).card = 1 ∧
          (F₂_cut.filter fun e => v.1 ∈ G.ends e).card = 1 := by
      intro idx hidx
      set v : S := ⟨[d.1.1, d.1.2.1, d.1.2.2.1, d.1.2.2.2][idx]'hidx, P.Vc_sub c (hvs_mem _ (List.getElem_mem _))⟩
      have hcp : P.compOf v = c := (P.mem_Vc_iff v c).mp (hvs_mem _ (List.getElem_mem _))
      have hdv := hdeg_c idx hidx
      change ((P.Ec c).filter fun e => v.1 ∈ G.ends e).card = _ at hdv
      simp only [List.length_cons, List.length_nil] at hdv
      have h4 : (P.H_minus.filter fun e => v.1 ∈ G.ends e).card + ((P.Ec c).filter fun e => v.1 ∈ G.ends e).card = 4 := by
        simpa [hcp] using P.deg_sum4 v
      have hsum := hcut_sum v.1
      have hb := hA_bal (Sum.inl v)
      rw [aux_deg_inl D A₁ v, aux_deg_inl D A₂ v, hcut1 v.1, hcut2 v.1] at hb
      have hz1 := aux_zero_terms D A₁ v; have hz2 := aux_zero_terms D A₂ v
      rw [hcp] at hz1 hz2
      rw [hz1.1 hn1, hz1.2.1 hn2, hz1.2.2.1 (fun h => h.2 hmk),
          hz2.1 hn1, hz2.2.1 hn2, hz2.2.2.1 (fun h => h.2 hmk)] at hb
      have huniv_eq : (Finset.univ : Finset { _u : Unit // D.markedComp.isSome }) = {⟨(), hm⟩} := by
        ext ⟨⟨⟩, _⟩; simp
      rw [huniv_eq, Finset.sum_singleton, Finset.sum_singleton] at hb
      simp only [ite_self, add_zero] at hb
      rw [(auxGraph D).incCount_eq_ends _ _ _ _ he] at hb
      have hnd := hok.2.2.1
      have heq0 : (Sum.inl (auxBpEnd D (D.markedComp.get hm) hbp_m false) : AuxV D) = Sum.inl v ↔ idx = 0 := by
        constructor
        · intro h; have h' := hv0.symm.trans (congrArg Subtype.val (Sum.inl.inj h))
          have hf := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd
            (a₁ := ⟨0, by omega⟩) (a₂ := ⟨idx, by omega⟩) h'); dsimp at hf; omega
        · intro h; subst h; congr 1; apply Subtype.ext; exact hv0
      have heq3 : (Sum.inl (auxBpEnd D (D.markedComp.get hm) hbp_m true) : AuxV D) = Sum.inl v ↔ idx = 3 := by
        constructor
        · intro h; have h' := hv3.symm.trans (congrArg Subtype.val (Sum.inl.inj h))
          have hf := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd
            (a₁ := ⟨3, by omega⟩) (a₂ := ⟨idx, by omega⟩) h'); dsimp at hf; omega
        · intro h; subst h; congr 1; apply Subtype.ext; exact hv3
      by_cases h0 : idx = 0
      · have h3 : idx ≠ 3 := by omega
        have hne3 : (Sum.inl (auxBpEnd D (D.markedComp.get hm) hbp_m true) : AuxV D) ≠ Sum.inl v := fun h => h3 (heq3.mp h)
        simp only [h0, true_or, ↓reduceIte] at hdv ⊢
        simp only [heq0.mpr h0, hne3, ↓reduceIte, add_zero] at hb
        cases hs : P.sideC c <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hms ⊢
        · have hnA2 : e_m ∉ A₂ := fun h2 => Finset.disjoint_left.mp hA_disj hms h2
          dsimp only [e_m] at hms hnA2
          simp only [hms, hnA2, ↓reduceIte] at hb; omega
        · have hnA1 : e_m ∉ A₁ := fun h1 => Finset.disjoint_left.mp hA_disj h1 hms
          dsimp only [e_m] at hms hnA1
          simp only [hnA1, hms, ↓reduceIte] at hb; omega
      · by_cases h3 : idx = 3
        · have hne0 : (Sum.inl (auxBpEnd D (D.markedComp.get hm) hbp_m false) : AuxV D) ≠ Sum.inl v := fun h => h0 (heq0.mp h)
          simp only [h3, or_true, ↓reduceIte] at hdv ⊢
          simp only [hne0, heq3.mpr h3, ↓reduceIte, zero_add] at hb
          cases hs : P.sideC c <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hms ⊢
          · have hnA2 : e_m ∉ A₂ := fun h2 => Finset.disjoint_left.mp hA_disj hms h2
            dsimp only [e_m] at hms hnA2
            simp only [hms, hnA2, ↓reduceIte] at hb; omega
          · have hnA1 : e_m ∉ A₁ := fun h1 => Finset.disjoint_left.mp hA_disj h1 hms
            dsimp only [e_m] at hms hnA1
            simp only [hnA1, hms, ↓reduceIte] at hb; omega
        · have hne0 : (Sum.inl (auxBpEnd D (D.markedComp.get hm) hbp_m false) : AuxV D) ≠ Sum.inl v := fun h => h0 (heq0.mp h)
          have hne3 : (Sum.inl (auxBpEnd D (D.markedComp.get hm) hbp_m true) : AuxV D) ≠ Sum.inl v := fun h => h3 (heq3.mp h)
          simp only [h0, h3, or_self, ↓reduceIte]
          have hdv2 : ((P.Ec c).filter fun e => v.1 ∈ G.ends e).card = 2 := by rw [hdv]; split_ifs <;> omega
          simp only [hne0, hne3, ↓reduceIte, add_zero, ite_self] at hb; omega
    exact ⟨by have h := hmbp_vert 0 (by omega); simp only [true_or, ↓reduceIte] at h; exact h,
           by have h := hmbp_vert 1 (by omega); simp only [(by decide : ¬((1 : ℕ) = 0 ∨ 1 = 3)), ↓reduceIte] at h; exact h,
           by have h := hmbp_vert 2 (by omega); simp only [(by decide : ¬((2 : ℕ) = 0 ∨ 2 = 3)), ↓reduceIte] at h; exact h,
           by have h := hmbp_vert 3 (by omega); simp only [or_true, ↓reduceIte] at h; exact h⟩
  · intro v hnsb
    set c := P.compOf v
    have hnsb' := (D.isNSBPath_iff c).mp hnsb
    have htb : ¬ D.isTwoBad c := hnsb'.2.1
    have hbp : ¬ D.isBadPath c := hnsb'.2.2
    cases hk : P.kind c <;> rw [hk] at hnsb' <;> try exact False.elim hnsb'.1
    case path vs es =>
      have hn4 : ¬ D.isOddCyc c := fun h => by have h' := (D.isOddCyc_iff c).mp h; rw [hk] at h'; exact h'
      have hnm : some c ≠ D.markedComp := fun h => by rcases D.marked_mem c h.symm with h' | h'; exact hbp h'; exact hn4 h'
      have hv_in_c : v.1 ∈ P.Vc c := (P.mem_Vc_iff v c).mpr rfl
      have hNSB_eq : (D.E_NSB.filter fun e => v.1 ∈ G.ends e).card = ((P.Ec c).filter fun e => v.1 ∈ G.ends e).card := by
        congr 1; ext e; simp only [Finset.mem_filter, D.E_NSB_eq]
        constructor
        · rintro ⟨⟨heP, _, _, _⟩, hv⟩; exact ⟨(P.Ec_mem_iff e heP c).mpr ⟨v.1, hv, hv_in_c⟩, hv⟩
        · rintro ⟨hec, hv⟩; exact ⟨⟨by rw [P.Ec_eq] at hec; exact (Finset.mem_filter.mp hec).1, c, hnsb, hec⟩, hv⟩
      have hb := hA_bal (Sum.inl v)
      rw [aux_deg_inl D A₁ v, aux_deg_inl D A₂ v, hcut1 v.1, hcut2 v.1, hnsb1 v.1, hnsb2 v.1] at hb
      have hz1 := aux_zero_terms D A₁ v; have hz2 := aux_zero_terms D A₂ v
      rw [hz1.2.1 htb, hz1.2.2.1 (fun h => hbp h.1), hz1.2.2.2 hnm,
          hz2.2.1 htb, hz2.2.2.1 (fun h => hbp h.1), hz2.2.2.2 hnm] at hb
      have h4 : (P.H_minus.filter fun e => v.1 ∈ G.ends e).card + ((P.Ec c).filter fun e => v.1 ∈ G.ends e).card = 4 := P.deg_sum4 v
      rw [← hNSB_eq] at h4
      have hcsum := hcut_sum v.1; have hnsum := hnsb_sum v.1
      by_cases hvM : v.1 ∈ D.MidNSB
      · have h2 : (D.E_NSB.filter fun e => v.1 ∈ G.ends e).card = 2 := (aux_midNSB_prop D ⟨v.1, hvM⟩).2
        simp only [hvM, not_true_eq_false, ↓reduceIte, add_zero] at hb ⊢; omega
      · simp only [hvM, not_false_eq_true, ↓reduceIte, add_zero] at hb ⊢; omega

end BuildBalancedAux
section SingleCompAssembly

open scoped Classical

private def scTbSwap {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E} {V₁ S : Finset V}
    {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) (q : D.TwoBadPairFin) : Bool :=
  decide (B.tbB1 q ≠ B.tbB2 q)

private def scTbPiOut {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E} {V₁ S : Finset V}
    {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) (q : D.TwoBadPairFin) : Finset E :=
  if scTbSwap B q then {D.tbM1 q, D.tbM2 q} else ∅

private def scTbPiIn {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E} {V₁ S : Finset V}
    {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) (q : D.TwoBadPairFin) : Finset E :=
  if scTbSwap B q then {D.tbE12 q, D.tbE34 q} else ∅

private def scTbF1 {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E} {V₁ S : Finset V}
    {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) (q : D.TwoBadPairFin) : Finset E :=
  if scTbSwap B q then (if B.tbB1 q then {D.tbM1 q} else {D.tbM2 q})
  else (if B.tbB1 q then {D.tbE12 q} else {D.tbE34 q})

private def scTbF2 {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E} {V₁ S : Finset V}
    {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) (q : D.TwoBadPairFin) : Finset E :=
  if scTbSwap B q then (if B.tbB1 q then {D.tbM2 q} else {D.tbM1 q})
  else (if B.tbB1 q then {D.tbE34 q} else {D.tbE12 q})

private def scTwoCycF1 {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E} {V₁ S : Finset V}
    (P : HPlusPartition G hloop π V₁ S) (c : P.Comp) : Finset E :=
  match P.kind c with | .twoCyc _ _ e₁ _ => {e₁} | _ => ∅

private def scTwoCycF2 {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E} {V₁ S : Finset V}
    (P : HPlusPartition G hloop π V₁ S) (c : P.Comp) : Finset E :=
  match P.kind c with | .twoCyc _ _ _ e₂ => {e₂} | _ => ∅

private def scFcutSide {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E} {V₁ S : Finset V}
    {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) (s : Bool) : Finset E :=
  if s then B.F₁_cut else B.F₂_cut

private def scIsSpec4 {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E} {V₁ S : Finset V}
    {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) (c : P.Comp) : Prop :=
  match P.kind c with
  | .evenCyc [v₁, v₂, v₃, v₄] [_, _, _, _] =>
      ∃ (x y : V) (ex₁ ex₃ ey₂ ey₄ : E),
        x ∉ [v₁, v₂, v₃, v₄] ∧ y ∉ [v₁, v₂, v₃, v₄] ∧
        ex₁ ∈ scFcutSide B (P.sideC c) ∧ ex₃ ∈ scFcutSide B (P.sideC c) ∧
        ey₂ ∈ scFcutSide B (P.sideC c) ∧ ey₄ ∈ scFcutSide B (P.sideC c) ∧
        G.ends ex₁ = s(x, v₁) ∧ G.ends ex₃ = s(x, v₃) ∧
        G.ends ey₂ = s(y, v₂) ∧ G.ends ey₄ = s(y, v₄)
  | _ => False

private noncomputable def scEvenCycF1 {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) (c : P.Comp) : Finset E :=
  match P.kind c with
  | .evenCyc _ es => if scIsSpec4 B c then ∅ else evenIdxSet es
  | _ => ∅

private noncomputable def scEvenCycF2 {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) (c : P.Comp) : Finset E :=
  match P.kind c with
  | .evenCyc _ es => if scIsSpec4 B c then ∅ else oddIdxSet es
  | _ => ∅

private noncomputable def scSpec4F3 {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) (c : P.Comp) : Finset E :=
  if scIsSpec4 B c then P.Ec c else ∅

private def scMarkedF1 {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P) : Finset E :=
  match D.markedComp with
  | none => ∅
  | some c_m =>
    match P.kind c_m with
    | .path [_, _, _, _] [e₁₂, e₂₃, e₃₄] => if P.sideC c_m then {e₂₃} else {e₁₂, e₃₄}
    | .oddCyc _ es => if P.sideC c_m then oddIdxSet es else evenIdxSet es
    | _ => ∅

private def scMarkedF2 {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P) : Finset E :=
  match D.markedComp with
  | none => ∅
  | some c_m =>
    match P.kind c_m with
    | .path [_, _, _, _] [e₁₂, e₂₃, e₃₄] => if P.sideC c_m then {e₁₂, e₃₄} else {e₂₃}
    | .oddCyc _ es => if P.sideC c_m then evenIdxSet es else oddIdxSet es
    | _ => ∅

private noncomputable def scPiSwapOut {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) : Finset E :=
  Finset.univ.biUnion (scTbPiOut B)

private noncomputable def scPiSwapIn {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) : Finset E :=
  Finset.univ.biUnion (scTbPiIn B)

private noncomputable def scF1_int {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) : Finset E :=
  B.F₁_nsb ∪ (Finset.univ.biUnion (scTbF1 B)) ∪ (Finset.univ.biUnion (scTwoCycF1 P)) ∪
  (Finset.univ.biUnion (scEvenCycF1 B)) ∪ scMarkedF1 D

private noncomputable def scF2_int {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) : Finset E :=
  B.F₂_nsb ∪ (Finset.univ.biUnion (scTbF2 B)) ∪ (Finset.univ.biUnion (scTwoCycF2 P)) ∪
  (Finset.univ.biUnion (scEvenCycF2 B)) ∪ scMarkedF2 D

private noncomputable def scF1 {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) : Finset E :=
  B.F₁_cut ∪ scF1_int B

private noncomputable def scF2 {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) : Finset E :=
  B.F₂_cut ∪ scF2_int B

private noncomputable def scF3 {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) : Finset E :=
  (Finset.univ.biUnion (scSpec4F3 B)) ∪ (D.UnmarkedBPFin.biUnion P.Ec) ∪ (D.UnmarkedOCFin.biUnion P.Ec)

-- Basic properties of `P.H_minus`, `P.H_plus`, `P.Ec`, `tbM1/2`:
private lemma sc_Hminus_props {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {e : E} (he : e ∈ P.H_minus) :
    e ∉ π ∧ e ∈ G.cutEdges V₁ ∧ ∀ w ∈ G.ends e, w ∈ S := by
  rw [P.H_minus_eq, P.E_H_eq] at he
  obtain ⟨h1, hcut⟩ := Finset.mem_filter.mp he
  obtain ⟨_, hnpi, hS⟩ := Finset.mem_filter.mp h1
  exact ⟨hnpi, hcut, hS⟩

private lemma sc_Hplus_props {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {e : E} (he : e ∈ P.H_plus) :
    e ∉ π ∧ e ∉ G.cutEdges V₁ ∧ ∀ w ∈ G.ends e, w ∈ S := by
  rw [P.H_plus_eq, P.E_H_eq] at he
  obtain ⟨h1, hnc⟩ := Finset.mem_filter.mp he
  obtain ⟨_, hnpi, hS⟩ := Finset.mem_filter.mp h1
  exact ⟨hnpi, hnc, hS⟩

private lemma sc_Ec_Hplus {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (c : P.Comp) {e : E} (he : e ∈ P.Ec c) :
    e ∈ P.H_plus := by
  rw [P.Ec_eq] at he; exact (Finset.mem_filter.mp he).1

private lemma sc_Ec_in_Vc {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (c : P.Comp) {e : E} (he : e ∈ P.Ec c) :
    ∀ w ∈ G.ends e, w ∈ P.Vc c := by
  rw [P.Ec_eq] at he; exact (Finset.mem_filter.mp he).2

private lemma sc_tbM_props {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P)
    (q : D.TwoBadPairFin) :
    D.tbM1 q ∈ π ∧ D.tbM2 q ∈ π ∧
    (∀ w ∈ G.ends (D.tbM1 q), w ∈ S) ∧ (∀ w ∈ G.ends (D.tbM2 q), w ∈ S) ∧
    D.tbM1 q ∉ G.cutEdges V₁ ∧ D.tbM2 q ∉ G.cutEdges V₁ := by
  rcases D.tbSpec q with ⟨_, _, hVc1, hVc2, _, _, hside, _, hm1, hm2, _, _, hm1_e, hm2_e, _, _⟩
  have h1S : D.tbV1 q ∈ S := P.Vc_sub q.1.1 (hVc1 ▸ by simp)
  have h2S : D.tbV2 q ∈ S := P.Vc_sub q.1.1 (hVc1 ▸ by simp)
  have h3S : D.tbV3 q ∈ S := P.Vc_sub q.1.2 (hVc2 ▸ by simp)
  have h4S : D.tbV4 q ∈ S := P.Vc_sub q.1.2 (hVc2 ▸ by simp)
  have hs1 : (D.tbV1 q ∈ V₁) ↔ P.sideC q.1.1 = true := P.side_const q.1.1 _ (hVc1 ▸ by simp)
  have hs2 : (D.tbV2 q ∈ V₁) ↔ P.sideC q.1.1 = true := P.side_const q.1.1 _ (hVc1 ▸ by simp)
  have hs3 : (D.tbV3 q ∈ V₁) ↔ P.sideC q.1.1 = true := hside ▸ P.side_const q.1.2 _ (hVc2 ▸ by simp)
  have hs4 : (D.tbV4 q ∈ V₁) ↔ P.sideC q.1.1 = true := hside ▸ P.side_const q.1.2 _ (hVc2 ▸ by simp)
  refine ⟨hm1, hm2, ?_, ?_, ?_, ?_⟩
  · intro w hw; rw [hm1_e, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
  · intro w hw; rw [hm2_e, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
  · intro hcut; obtain ⟨a, b, hab, ha, hb⟩ := (G.mem_cutEdges V₁ _).mp hcut; rw [hm1_e] at hab
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hb (hs4.mpr (hs1.mp ha))
    · exact hb (hs1.mpr (hs4.mp ha))
  · intro hcut; obtain ⟨a, b, hab, ha, hb⟩ := (G.mem_cutEdges V₁ _).mp hcut; rw [hm2_e] at hab
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hb (hs3.mpr (hs2.mp ha))
    · exact hb (hs2.mpr (hs3.mp ha))

private lemma sc_tb_edge_disj {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P)
    (q₁ q₂ : D.TwoBadPairFin) (hne : q₁ ≠ q₂) :
    Disjoint ({D.tbM1 q₁, D.tbM2 q₁, D.tbE12 q₁, D.tbE34 q₁} : Finset E)
             ({D.tbM1 q₂, D.tbM2 q₂, D.tbE12 q₂, D.tbE34 q₂} : Finset E) := by
  have hdV := D.tbDisj q₁ q₂ hne
  have hv_in : ∀ (q : D.TwoBadPairFin) (e : E),
      e ∈ ({D.tbM1 q, D.tbM2 q, D.tbE12 q, D.tbE34 q} : Finset E) →
      ∃ v ∈ P.Vc q.1.1 ∪ P.Vc q.1.2, v ∈ G.ends e := by
    intro q e he
    rcases D.tbSpec q with ⟨_, _, hVc1, hVc2, _, _, _, _, _, _, _, _, hm1_e, hm2_e, he12_e, he34_e⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨D.tbV1 q, Finset.mem_union_left _ (hVc1 ▸ by simp), hm1_e ▸ Sym2.mem_mk_left _ _⟩
    · exact ⟨D.tbV2 q, Finset.mem_union_left _ (hVc1 ▸ by simp), hm2_e ▸ Sym2.mem_mk_left _ _⟩
    · exact ⟨D.tbV1 q, Finset.mem_union_left _ (hVc1 ▸ by simp), he12_e ▸ Sym2.mem_mk_left _ _⟩
    · exact ⟨D.tbV3 q, Finset.mem_union_right _ (hVc2 ▸ by simp), he34_e ▸ Sym2.mem_mk_left _ _⟩
  have hall_in : ∀ (q : D.TwoBadPairFin) (e : E),
      e ∈ ({D.tbM1 q, D.tbM2 q, D.tbE12 q, D.tbE34 q} : Finset E) →
      ∀ v ∈ G.ends e, v ∈ P.Vc q.1.1 ∪ P.Vc q.1.2 := by
    intro q e he v hv
    rcases D.tbSpec q with ⟨_, _, hVc1, hVc2, _, _, _, _, _, _, _, _, hm1_e, hm2_e, he12_e, he34_e⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · rw [hm1_e, Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp [hVc1, hVc2]
    · rw [hm2_e, Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp [hVc1, hVc2]
    · rw [he12_e, Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp [hVc1, hVc2]
    · rw [he34_e, Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp [hVc1, hVc2]
  rw [Finset.disjoint_left]; intro e h1 h2
  obtain ⟨v, hv1, hve⟩ := hv_in q₁ e h1
  exact Finset.disjoint_left.mp hdV hv1 (hall_in q₂ e h2 v hve)

private lemma sc_swap_props {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) :
    scPiSwapOut B ⊆ π ∧
    (∀ e ∈ scPiSwapOut B, ∀ w ∈ G.ends e, w ∈ S) ∧
    (∀ e ∈ scPiSwapOut B, e ∉ G.cutEdges V₁) ∧
    (∀ e ∈ scPiSwapIn B, e ∉ π) ∧
    (∀ e ∈ scPiSwapIn B, ∀ w ∈ G.ends e, w ∈ S) ∧
    (∀ e ∈ scPiSwapIn B, e ∉ G.cutEdges V₁) ∧
    (∀ v : V, ((scPiSwapIn B).filter fun e => v ∈ G.ends e).card =
              ((scPiSwapOut B).filter fun e => v ∈ G.ends e).card) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he; obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp he
    dsimp only [scTbPiOut] at hq; split_ifs at hq
    · rcases Finset.mem_insert.mp hq with rfl | h2
      · exact (sc_tbM_props D q).1
      · rw [Finset.mem_singleton.mp h2]; exact (sc_tbM_props D q).2.1
    · exact absurd hq (Finset.notMem_empty _)
  · intro e he w hw; obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp he
    dsimp only [scTbPiOut] at hq; split_ifs at hq
    · rcases Finset.mem_insert.mp hq with rfl | h2
      · exact (sc_tbM_props D q).2.2.1 w hw
      · rw [Finset.mem_singleton.mp h2] at hw; exact (sc_tbM_props D q).2.2.2.1 w hw
    · exact absurd hq (Finset.notMem_empty _)
  · intro e he; obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp he
    dsimp only [scTbPiOut] at hq; split_ifs at hq
    · rcases Finset.mem_insert.mp hq with rfl | h2
      · exact (sc_tbM_props D q).2.2.2.2.1
      · rw [Finset.mem_singleton.mp h2]; exact (sc_tbM_props D q).2.2.2.2.2
    · exact absurd hq (Finset.notMem_empty _)
  · intro e he; obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp he
    dsimp only [scTbPiIn] at hq; split_ifs at hq
    · rcases D.tbSpec q with ⟨_, _, _, _, _, _, _, _, _, _, he12, he34, _, _, _, _⟩
      rcases Finset.mem_insert.mp hq with rfl | h2
      · exact (sc_Hplus_props he12).1
      · rw [Finset.mem_singleton.mp h2]; exact (sc_Hplus_props he34).1
    · exact absurd hq (Finset.notMem_empty _)
  · intro e he w hw; obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp he
    dsimp only [scTbPiIn] at hq; split_ifs at hq
    · rcases D.tbSpec q with ⟨_, _, _, _, _, _, _, _, _, _, he12, he34, _, _, _, _⟩
      rcases Finset.mem_insert.mp hq with rfl | h2
      · exact (sc_Hplus_props he12).2.2 w hw
      · rw [Finset.mem_singleton.mp h2] at hw; exact (sc_Hplus_props he34).2.2 w hw
    · exact absurd hq (Finset.notMem_empty _)
  · intro e he; obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp he
    dsimp only [scTbPiIn] at hq; split_ifs at hq
    · rcases D.tbSpec q with ⟨_, _, _, _, _, _, _, _, _, _, he12, he34, _, _, _, _⟩
      rcases Finset.mem_insert.mp hq with rfl | h2
      · exact (sc_Hplus_props he12).2.1
      · rw [Finset.mem_singleton.mp h2]; exact (sc_Hplus_props he34).2.1
    · exact absurd hq (Finset.notMem_empty _)
  · intro v
    have hdisj_in : ∀ q₁ ∈ (Finset.univ : Finset D.TwoBadPairFin),
        ∀ q₂ ∈ (Finset.univ : Finset D.TwoBadPairFin), q₁ ≠ q₂ →
        Disjoint ((scTbPiIn B q₁).filter fun e => v ∈ G.ends e)
                 ((scTbPiIn B q₂).filter fun e => v ∈ G.ends e) := by
      intro q₁ _ q₂ _ hne
      refine Finset.disjoint_filter_filter ((sc_tb_edge_disj D q₁ q₂ hne).mono ?_ ?_)
      · intro e he; dsimp only [scTbPiIn] at he
        split_ifs at he
        · simp at he ⊢; tauto
        · exact absurd he (Finset.notMem_empty _)
      · intro e he; dsimp only [scTbPiIn] at he
        split_ifs at he
        · simp at he ⊢; tauto
        · exact absurd he (Finset.notMem_empty _)
    have hdisj_out : ∀ q₁ ∈ (Finset.univ : Finset D.TwoBadPairFin),
        ∀ q₂ ∈ (Finset.univ : Finset D.TwoBadPairFin), q₁ ≠ q₂ →
        Disjoint ((scTbPiOut B q₁).filter fun e => v ∈ G.ends e)
                 ((scTbPiOut B q₂).filter fun e => v ∈ G.ends e) := by
      intro q₁ _ q₂ _ hne
      refine Finset.disjoint_filter_filter ((sc_tb_edge_disj D q₁ q₂ hne).mono ?_ ?_)
      · intro e he; dsimp only [scTbPiOut] at he
        split_ifs at he
        · simp at he ⊢; tauto
        · exact absurd he (Finset.notMem_empty _)
      · intro e he; dsimp only [scTbPiOut] at he
        split_ifs at he
        · simp at he ⊢; tauto
        · exact absurd he (Finset.notMem_empty _)
    rw [scPiSwapIn, Finset.filter_biUnion, Finset.card_biUnion hdisj_in,
        scPiSwapOut, Finset.filter_biUnion, Finset.card_biUnion hdisj_out]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [scTbPiIn, scTbPiOut]; split_ifs
    · rcases D.tbSpec q with ⟨hndV, _, _, _, _, _, _, _, _, _, _, _, hm1_e, hm2_e, he12_e, he34_e⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndV
      by_cases h1 : v = D.tbV1 q
      · subst h1
        have hL : ({D.tbE12 q, D.tbE34 q} : Finset E).filter (fun e => D.tbV1 q ∈ G.ends e) = {D.tbE12 q} := by
          rw [Finset.filter_insert, Finset.filter_singleton]; simp [he12_e, he34_e, hndV.1.2.1, hndV.1.2.2]
        have hR : ({D.tbM1 q, D.tbM2 q} : Finset E).filter (fun e => D.tbV1 q ∈ G.ends e) = {D.tbM1 q} := by
          rw [Finset.filter_insert, Finset.filter_singleton]; simp [hm1_e, hm2_e, hndV.1.1, hndV.1.2.1]
        rw [hL, hR, Finset.card_singleton, Finset.card_singleton]
      · by_cases h2 : v = D.tbV2 q
        · subst h2
          have hL : ({D.tbE12 q, D.tbE34 q} : Finset E).filter (fun e => D.tbV2 q ∈ G.ends e) = {D.tbE12 q} := by
            rw [Finset.filter_insert, Finset.filter_singleton]; simp [he12_e, he34_e, hndV.2.1.1, hndV.2.1.2]
          have hR : ({D.tbM1 q, D.tbM2 q} : Finset E).filter (fun e => D.tbV2 q ∈ G.ends e) = {D.tbM2 q} := by
            rw [Finset.filter_insert, Finset.filter_singleton]; simp [hm1_e, hm2_e, Ne.symm hndV.1.1, hndV.2.1.2]
          rw [hL, hR, Finset.card_singleton, Finset.card_singleton]
        · by_cases h3 : v = D.tbV3 q
          · subst h3
            have hL : ({D.tbE12 q, D.tbE34 q} : Finset E).filter (fun e => D.tbV3 q ∈ G.ends e) = {D.tbE34 q} := by
              rw [Finset.filter_insert, Finset.filter_singleton]; simp [he12_e, he34_e, Ne.symm hndV.1.2.1, Ne.symm hndV.2.1.1]
            have hR : ({D.tbM1 q, D.tbM2 q} : Finset E).filter (fun e => D.tbV3 q ∈ G.ends e) = {D.tbM2 q} := by
              rw [Finset.filter_insert, Finset.filter_singleton]; simp [hm1_e, hm2_e, Ne.symm hndV.1.2.1, hndV.2.2.1]
            rw [hL, hR, Finset.card_singleton, Finset.card_singleton]
          · by_cases h4 : v = D.tbV4 q
            · subst h4
              have hL : ({D.tbE12 q, D.tbE34 q} : Finset E).filter (fun e => D.tbV4 q ∈ G.ends e) = {D.tbE34 q} := by
                rw [Finset.filter_insert, Finset.filter_singleton]; simp [he12_e, he34_e, Ne.symm hndV.1.2.2, Ne.symm hndV.2.1.2]
              have hR : ({D.tbM1 q, D.tbM2 q} : Finset E).filter (fun e => D.tbV4 q ∈ G.ends e) = {D.tbM1 q} := by
                rw [Finset.filter_insert, Finset.filter_singleton]; simp [hm1_e, hm2_e, Ne.symm hndV.2.1.2, Ne.symm hndV.2.2.1]
              rw [hL, hR, Finset.card_singleton, Finset.card_singleton]
            · have hL : ({D.tbE12 q, D.tbE34 q} : Finset E).filter (fun e => v ∈ G.ends e) = ∅ := by
                rw [Finset.filter_insert, Finset.filter_singleton]; simp [he12_e, he34_e, h1, h2, h3, h4]
              have hR : ({D.tbM1 q, D.tbM2 q} : Finset E).filter (fun e => v ∈ G.ends e) = ∅ := by
                rw [Finset.filter_insert, Finset.filter_singleton]; simp [hm1_e, hm2_e, h1, h2, h3, h4]
              rw [hL, hR]
    · rfl

-- Helper: exact component-ownership for every sub-bucket of `scF1_int`, `scF2_int`, `scF3`, `scPiSwapIn`:
private lemma sc_twoCyc_sub {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} (P : HPlusPartition G hloop π V₁ S) (c : P.Comp) :
    scTwoCycF1 P c ⊆ P.Ec c ∧ scTwoCycF2 P c ⊆ P.Ec c ∧
    Disjoint (scTwoCycF1 P c) (scTwoCycF2 P c) ∧
    ((match P.kind c with | .twoCyc _ _ _ _ => True | _ => False) →
      scTwoCycF1 P c ∪ scTwoCycF2 P c = P.Ec c) := by
  dsimp only [scTwoCycF1, scTwoCycF2]
  cases hk : P.kind c <;> simp only [Finset.empty_subset, Finset.disjoint_empty_left, true_and]
  · intro h; exact False.elim h
  · case twoCyc u v e₁ e₂ =>
    have hok := hk ▸ P.kind_ok c
    have hEc : P.Ec c = {e₁, e₂} := hok.2.2.2.2.2
    refine ⟨by rw [hEc]; intro x hx; simp_all, by rw [hEc]; intro x hx; simp_all,
      Finset.disjoint_singleton.mpr hok.2.1, fun _ => by rw [hEc]; ext x; simp⟩
  · intro h; exact False.elim h
  · intro h; exact False.elim h
  · intro h; exact False.elim h

private lemma sc_evenCyc_sub {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) (c : P.Comp) :
    scEvenCycF1 B c ⊆ P.Ec c ∧ scEvenCycF2 B c ⊆ P.Ec c ∧
    Disjoint (scEvenCycF1 B c) (scEvenCycF2 B c) ∧
    ((match P.kind c with | .evenCyc _ _ => True | _ => False) →
      scEvenCycF1 B c ∪ scEvenCycF2 B c ∪ scSpec4F3 B c = P.Ec c ∧
      Disjoint (scEvenCycF1 B c ∪ scEvenCycF2 B c) (scSpec4F3 B c)) := by
  dsimp only [scEvenCycF1, scEvenCycF2, scSpec4F3]
  cases hk : P.kind c <;> simp only [Finset.empty_subset, Finset.disjoint_empty_left, true_and]
  · intro h; exact False.elim h
  · intro h; exact False.elim h
  · intro h; exact False.elim h
  · case evenCyc vs es =>
    have hok := hk ▸ P.kind_ok c
    have hEc : P.Ec c = es.toFinset := by ext f; simp [hok.2.2.2.2.2.2.1 f]
    have hun := evenIdxSet_union_oddIdxSet hok.2.2.2.2.1
    have hdj := evenIdxSet_disjoint_oddIdxSet hok.2.2.2.2.1
    by_cases hs : scIsSpec4 B c
    · simp only [hs, ↓reduceIte, Finset.empty_subset, Finset.disjoint_empty_left, Finset.empty_union, true_and]
      intro _; trivial
    · simp only [hs, ↓reduceIte, Finset.union_empty, Finset.disjoint_empty_right, and_true]
      refine ⟨by rw [hEc, ← hun]; exact Finset.subset_union_left,
              by rw [hEc, ← hun]; exact Finset.subset_union_right,
              hdj, fun _ => by rw [hEc, hun]⟩
  · intro h; exact False.elim h

private lemma sc_marked_sub {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P) :
    Disjoint (scMarkedF1 D) (scMarkedF2 D) ∧
    (∀ c_m, D.markedComp = some c_m →
      scMarkedF1 D ⊆ P.Ec c_m ∧ scMarkedF2 D ⊆ P.Ec c_m ∧ scMarkedF1 D ∪ scMarkedF2 D = P.Ec c_m) ∧
    (D.markedComp = none → scMarkedF1 D = ∅ ∧ scMarkedF2 D = ∅) := by
  dsimp only [scMarkedF1, scMarkedF2]
  cases hm : D.markedComp with
  | none =>
    dsimp only
    exact ⟨Finset.disjoint_empty_left _, fun _ h => (by cases h), fun _ => ⟨rfl, rfl⟩⟩
  | some c_m =>
    dsimp only
    have hmem := D.marked_mem c_m hm
    rcases hmem with hbp | hoc
    · have hk := (D.bpSpec c_m hbp).1
      rw [hk]
      have hok := hk ▸ P.kind_ok c_m
      have hnd := hok.2.2.2.1
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      have hEc : P.Ec c_m = {(D.bpData c_m hbp).2.1, (D.bpData c_m hbp).2.2.1, (D.bpData c_m hbp).2.2.2.1} := by
        ext f; simp [hok.2.2.2.2.2.1 f]
      refine ⟨?_, ?_, fun h => (by cases h)⟩
      · cases P.sideC c_m <;> simp [Finset.disjoint_left, hnd.1.1, hnd.2.1,
          Ne.symm hnd.1.1, Ne.symm hnd.2.1]
      · intro c' hc'; cases hc'; cases P.sideC c_m <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · refine ⟨by rw [hEc]; intro x hx; simp at hx ⊢; tauto, by rw [hEc]; intro x hx; simp at hx ⊢; tauto,
            by rw [hEc]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto⟩
        · refine ⟨by rw [hEc]; intro x hx; simp at hx ⊢; tauto, by rw [hEc]; intro x hx; simp at hx ⊢; tauto,
            by rw [hEc]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    · have hk := D.ocSpec c_m hoc
      rw [hk]
      have hok := hk ▸ P.kind_ok c_m
      have hEc : P.Ec c_m = (D.ocData c_m hoc).2.toFinset := by ext f; simp [hok.2.2.2.2.2.2.1 f]
      have hun := evenIdxSet_union_oddIdxSet hok.2.2.2.2.1
      have hdj := evenIdxSet_disjoint_oddIdxSet hok.2.2.2.2.1
      refine ⟨?_, ?_, fun h => (by cases h)⟩
      · cases P.sideC c_m; exact hdj; exact hdj.symm
      · intro c' hc'; cases hc'; cases P.sideC c_m <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact ⟨by rw [hEc, ← hun]; exact Finset.subset_union_left,
                 by rw [hEc, ← hun]; exact Finset.subset_union_right, by rw [hEc, hun]⟩
        · exact ⟨by rw [hEc, ← hun]; exact Finset.subset_union_right,
                 by rw [hEc, ← hun]; exact Finset.subset_union_left, by rw [hEc, Finset.union_comm, hun]⟩

private lemma sc_tb_part {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) (q : D.TwoBadPairFin) :
    Disjoint (scTbF1 B q) (scTbF2 B q) ∧
    Disjoint (scTbPiIn B q) (scTbF1 B q ∪ scTbF2 B q) ∧
    scTbPiIn B q ∪ scTbF1 B q ∪ scTbF2 B q = P.Ec q.1.1 ∪ P.Ec q.1.2 ∪ scTbPiOut B q := by
  rcases D.tbSpec q with ⟨_, hndE, _, _, hEc1, hEc2, _, _, _, _, _, _, _, _, _, _⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndE
  rw [hEc1, hEc2]
  dsimp only [scTbPiIn, scTbPiOut, scTbF1, scTbF2]
  cases hsw : scTbSwap B q <;> cases hb1 : B.tbB1 q <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.empty_union, Finset.union_empty,
      Finset.disjoint_empty_left, Finset.disjoint_singleton]
  · refine ⟨Ne.symm hndE.2.2.1, trivial, by ext x; simp; tauto⟩
  · refine ⟨hndE.2.2.1, trivial, trivial⟩
  · refine ⟨Ne.symm hndE.1.1, ?_, by ext x; simp; tauto⟩
    simp [Finset.disjoint_left,
      Ne.symm hndE.1.2.1, Ne.symm hndE.1.2.2, Ne.symm hndE.2.1.1, Ne.symm hndE.2.1.2]
  · refine ⟨hndE.1.1, ?_, by ext x; simp; tauto⟩
    simp [Finset.disjoint_left,
      Ne.symm hndE.1.2.1, Ne.symm hndE.1.2.2, Ne.symm hndE.2.1.1, Ne.symm hndE.2.1.2]

-- Helper: every edge of `scF1_int ∪ scF2_int ∪ scF3 ∪ scPiSwapIn` is non-cut and in `S`, and belongs to `P.H_plus ∪ scPiSwapOut`!
private lemma sc_int_in_Hplus_or_out {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) :
    (∀ e ∈ scF1_int B, e ∈ P.H_plus ∨ e ∈ scPiSwapOut B) ∧
    (∀ e ∈ scF2_int B, e ∈ P.H_plus ∨ e ∈ scPiSwapOut B) ∧
    (∀ e ∈ scF3 B, e ∈ P.H_plus) ∧
    (∀ e ∈ scPiSwapIn B, e ∈ P.H_plus) := by
  have hNSB_sub : D.E_NSB ⊆ P.H_plus := fun e he => by
    rw [D.E_NSB_eq] at he; exact (Finset.mem_filter.mp he).1
  have hmk := sc_marked_sub D
  have hF1_mk : scMarkedF1 D ⊆ P.H_plus := by
    cases hm : D.markedComp with
    | none => rw [(hmk.2.2 hm).1]; exact Finset.empty_subset _
    | some c_m => exact fun e he => sc_Ec_Hplus c_m ((hmk.2.1 c_m hm).1 he)
  have hF2_mk : scMarkedF2 D ⊆ P.H_plus := by
    cases hm : D.markedComp with
    | none => rw [(hmk.2.2 hm).2]; exact Finset.empty_subset _
    | some c_m => exact fun e he => sc_Ec_Hplus c_m ((hmk.2.1 c_m hm).2.1 he)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [scF1_int, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at he
    rcases he with ((((h | ⟨q, h⟩) | ⟨c, h⟩) | ⟨c, h⟩) | h)
    · exact Or.inl (hNSB_sub (B.F1_nsb_sub h))
    · dsimp only [scTbF1] at h; split_ifs at h with hsw hb1
      · right; exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, by simp [scTbPiOut, hsw, Finset.mem_singleton.mp h]⟩
      · right; exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, by simp [scTbPiOut, hsw, Finset.mem_singleton.mp h]⟩
      · left; rw [Finset.mem_singleton.mp h]; exact (D.tbSpec q).2.2.2.2.2.2.2.2.2.2.1
      · left; rw [Finset.mem_singleton.mp h]; exact (D.tbSpec q).2.2.2.2.2.2.2.2.2.2.2.1
    · exact Or.inl (sc_Ec_Hplus c ((sc_twoCyc_sub P c).1 h))
    · exact Or.inl (sc_Ec_Hplus c ((sc_evenCyc_sub B c).1 h))
    · exact Or.inl (hF1_mk h)
  · intro e he
    simp only [scF2_int, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at he
    rcases he with ((((h | ⟨q, h⟩) | ⟨c, h⟩) | ⟨c, h⟩) | h)
    · exact Or.inl (hNSB_sub (by rw [B.F2_nsb_eq] at h; exact (Finset.mem_sdiff.mp h).1))
    · dsimp only [scTbF2] at h; split_ifs at h with hsw hb1
      · right; exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, by simp [scTbPiOut, hsw, Finset.mem_singleton.mp h]⟩
      · right; exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, by simp [scTbPiOut, hsw, Finset.mem_singleton.mp h]⟩
      · left; rw [Finset.mem_singleton.mp h]; exact (D.tbSpec q).2.2.2.2.2.2.2.2.2.2.2.1
      · left; rw [Finset.mem_singleton.mp h]; exact (D.tbSpec q).2.2.2.2.2.2.2.2.2.2.1
    · exact Or.inl (sc_Ec_Hplus c ((sc_twoCyc_sub P c).2.1 h))
    · exact Or.inl (sc_Ec_Hplus c ((sc_evenCyc_sub B c).2.1 h))
    · exact Or.inl (hF2_mk h)
  · intro e he
    simp only [scF3, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at he
    rcases he with ((⟨c, h⟩ | ⟨c, _, h⟩) | ⟨c, _, h⟩)
    · dsimp only [scSpec4F3] at h; split_ifs at h
      · exact sc_Ec_Hplus c h
      · exact absurd h (Finset.notMem_empty _)
    · exact sc_Ec_Hplus c h
    · exact sc_Ec_Hplus c h
  · intro e he
    obtain ⟨q, _, h⟩ := Finset.mem_biUnion.mp he
    dsimp only [scTbPiIn] at h; split_ifs at h
    · rcases Finset.mem_insert.mp h with rfl | h2
      · exact (D.tbSpec q).2.2.2.2.2.2.2.2.2.2.1
      · rw [Finset.mem_singleton.mp h2]; exact (D.tbSpec q).2.2.2.2.2.2.2.2.2.2.2.1
    · exact absurd h (Finset.notMem_empty _)

-- Ownership lemma: given `c : P.Comp` and `e ∈ P.Ec c`, EXACT characterization of `e ∈ scPiSwapIn / scF1_int / scF2_int / scF3`!
private lemma sc_comp_owner {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) (c : P.Comp) {e : E} (hec : e ∈ P.Ec c) :
    (e ∈ B.F₁_nsb → D.isNSBPath c) ∧
    (e ∈ B.F₂_nsb → D.isNSBPath c) ∧
    (∀ q, e ∈ scTbF1 B q ∨ e ∈ scTbF2 B q ∨ e ∈ scTbPiIn B q → (c = q.1.1 ∨ c = q.1.2) ∧ D.isTwoBad c) ∧
    (∀ c', e ∈ scTwoCycF1 P c' ∨ e ∈ scTwoCycF2 P c' →
      c' = c ∧ (match P.kind c with | .twoCyc _ _ _ _ => True | _ => False)) ∧
    (∀ c', e ∈ scEvenCycF1 B c' ∨ e ∈ scEvenCycF2 B c' ∨ e ∈ scSpec4F3 B c' →
      c' = c ∧ (match P.kind c with | .evenCyc _ _ => True | _ => False)) ∧
    (e ∈ scMarkedF1 D ∨ e ∈ scMarkedF2 D → some c = D.markedComp) ∧
    (∀ c' ∈ D.UnmarkedBPFin, e ∈ P.Ec c' → c' = c) ∧
    (∀ c' ∈ D.UnmarkedOCFin, e ∈ P.Ec c' → c' = c) := by
  have heP : e ∈ P.H_plus := sc_Ec_Hplus c hec
  have huniq : ∀ c', e ∈ P.Ec c' → c' = c := fun c' hc' => (P.H_plus_cover e heP).unique hc' hec
  have hnpi : e ∉ π := (sc_Hplus_props heP).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun c' _ hc' => huniq c' hc', fun c' _ hc' => huniq c' hc'⟩
  · intro h1; have hN := B.F1_nsb_sub h1; rw [D.E_NSB_eq] at hN
    obtain ⟨_, c', hc'N, hec'⟩ := Finset.mem_filter.mp hN
    exact huniq c' hec' ▸ hc'N
  · intro h2; rw [B.F2_nsb_eq] at h2; have hN := (Finset.mem_sdiff.mp h2).1; rw [D.E_NSB_eq] at hN
    obtain ⟨_, c', hc'N, hec'⟩ := Finset.mem_filter.mp hN
    exact huniq c' hec' ▸ hc'N
  · intro q hq
    rcases D.tbSpec q with ⟨_, _, _, _, hEc1, hEc2, _, _, hm1, hm2, _, _, _, _, _, _⟩
    have hor : e = D.tbE12 q ∨ e = D.tbE34 q := by
      rcases hq with h | h | h
      · dsimp only [scTbF1] at h; split_ifs at h
        · exact absurd (Finset.mem_singleton.mp h ▸ hm1) hnpi
        · exact absurd (Finset.mem_singleton.mp h ▸ hm2) hnpi
        · exact Or.inl (Finset.mem_singleton.mp h)
        · exact Or.inr (Finset.mem_singleton.mp h)
      · dsimp only [scTbF2] at h; split_ifs at h
        · exact absurd (Finset.mem_singleton.mp h ▸ hm2) hnpi
        · exact absurd (Finset.mem_singleton.mp h ▸ hm1) hnpi
        · exact Or.inr (Finset.mem_singleton.mp h)
        · exact Or.inl (Finset.mem_singleton.mp h)
      · dsimp only [scTbPiIn] at h; split_ifs at h
        · rcases Finset.mem_insert.mp h with rfl | h2
          · exact Or.inl rfl
          · exact Or.inr (Finset.mem_singleton.mp h2)
        · exact absurd h (Finset.notMem_empty _)
    rcases hor with rfl | rfl
    · have h1 := (huniq q.1.1 (hEc1 ▸ Finset.mem_singleton_self _)).symm
      exact ⟨Or.inl h1, (D.tbCover c).mpr ⟨q, Or.inl h1⟩⟩
    · have h2 := (huniq q.1.2 (hEc2 ▸ Finset.mem_singleton_self _)).symm
      exact ⟨Or.inr h2, (D.tbCover c).mpr ⟨q, Or.inr h2⟩⟩
  · intro c' h
    have hec' : e ∈ P.Ec c' := by rcases h with h | h; exact (sc_twoCyc_sub P c').1 h; exact (sc_twoCyc_sub P c').2.1 h
    have heq := huniq c' hec'; subst heq
    refine ⟨rfl, ?_⟩
    cases hk : P.kind c' <;> dsimp only [scTwoCycF1, scTwoCycF2] at h <;> rw [hk] at h
    all_goals try rcases h with h | h <;> exact absurd h (Finset.notMem_empty _)
    trivial
  · intro c' h
    have hec' : e ∈ P.Ec c' := by
      rcases h with h | h | h
      · exact (sc_evenCyc_sub B c').1 h
      · exact (sc_evenCyc_sub B c').2.1 h
      · dsimp only [scSpec4F3] at h; split_ifs at h; exact h; exact absurd h (Finset.notMem_empty _)
    have heq := huniq c' hec'; subst heq
    refine ⟨rfl, ?_⟩
    cases hk : P.kind c' with
    | evenCyc vs es => trivial
    | iso _ => simp [scEvenCycF1, scEvenCycF2, scSpec4F3, scIsSpec4, hk] at h
    | twoCyc _ _ _ _ => simp [scEvenCycF1, scEvenCycF2, scSpec4F3, scIsSpec4, hk] at h
    | path _ _ => simp [scEvenCycF1, scEvenCycF2, scSpec4F3, scIsSpec4, hk] at h
    | oddCyc _ _ => simp [scEvenCycF1, scEvenCycF2, scSpec4F3, scIsSpec4, hk] at h
  · intro h
    cases hm : D.markedComp with
    | none =>
      have hmk := (sc_marked_sub D).2.2 hm
      rcases h with h | h <;> rw [hmk.1] at * <;> try exact absurd h (Finset.notMem_empty _)
      rw [hmk.2] at h; exact absurd h (Finset.notMem_empty _)
    | some c_m =>
      have hmk := (sc_marked_sub D).2.1 c_m hm
      have hecm : e ∈ P.Ec c_m := by rcases h with h | h; exact hmk.1 h; exact hmk.2.1 h
      rw [huniq c_m hecm]

-- Helper: `sc_Hplus_excl` on `path` components (split out to keep heartbeats low).
private lemma sc_Hplus_excl_path {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) (e : E) (heP : e ∈ P.H_plus)
    (c : P.Comp) (hec : e ∈ P.Ec c) (vs : List V) (es : List E) (hk : P.kind c = .path vs es) :
    ¬ (e ∈ scF1_int B ∧ e ∈ scF2_int B) ∧
    ¬ (e ∈ scF1_int B ∧ e ∈ scF3 B) ∧
    ¬ (e ∈ scF2_int B ∧ e ∈ scF3 B) ∧
    ¬ (e ∈ scPiSwapIn B ∧ (e ∈ scF1_int B ∨ e ∈ scF2_int B ∨ e ∈ scF3 B)) ∧
    (e ∈ scPiSwapIn B ∨ e ∈ scF1_int B ∨ e ∈ scF2_int B ∨ e ∈ scF3 B) := by
  have hnsb12 : Disjoint B.F₁_nsb B.F₂_nsb := by rw [B.F2_nsb_eq]; exact Finset.disjoint_sdiff
  have how := sc_comp_owner B c hec
  have hnot_nsb_of : ∀ (h : ¬ D.isNSBPath c), e ∉ B.F₁_nsb ∧ e ∉ B.F₂_nsb := fun h =>
    ⟨fun h1 => h (how.1 h1), fun h2 => h (how.2.1 h2)⟩
  have hnot_tb_of : ∀ (h : ¬ D.isTwoBad c),
      e ∉ Finset.univ.biUnion (scTbF1 B) ∧ e ∉ Finset.univ.biUnion (scTbF2 B) ∧ e ∉ scPiSwapIn B := by
    intro h; refine ⟨?_, ?_, ?_⟩
    · intro hx; obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hx; exact h (how.2.2.1 q (Or.inl hq)).2
    · intro hx; obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hx; exact h (how.2.2.1 q (Or.inr (Or.inl hq))).2
    · intro hx; obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hx; exact h (how.2.2.1 q (Or.inr (Or.inr hq))).2
  have hn_tc : ¬ match P.kind c with | .twoCyc _ _ _ _ => True | _ => False := by rw [hk]; exact id
  have hn_ec : ¬ match P.kind c with | .evenCyc _ _ => True | _ => False := by rw [hk]; exact id
  have hn_oc : ¬ D.isOddCyc c := fun h => by have := (D.isOddCyc_iff c).mp h; rw [hk] at this; exact this
  have hn_uoc : c ∉ D.UnmarkedOCFin := fun h => by rw [D.UnmarkedOCFin_eq] at h; exact hn_oc (Finset.mem_filter.mp h).2.1
  have hntc1 : e ∉ Finset.univ.biUnion (scTwoCycF1 P) := fun hx => by
    obtain ⟨c', _, hc'⟩ := Finset.mem_biUnion.mp hx; exact hn_tc (how.2.2.2.1 c' (Or.inl hc')).2
  have hntc2 : e ∉ Finset.univ.biUnion (scTwoCycF2 P) := fun hx => by
    obtain ⟨c', _, hc'⟩ := Finset.mem_biUnion.mp hx; exact hn_tc (how.2.2.2.1 c' (Or.inr hc')).2
  have hnec1 : e ∉ Finset.univ.biUnion (scEvenCycF1 B) := fun hx => by
    obtain ⟨c', _, hc'⟩ := Finset.mem_biUnion.mp hx; exact hn_ec (how.2.2.2.2.1 c' (Or.inl hc')).2
  have hnec2 : e ∉ Finset.univ.biUnion (scEvenCycF2 B) := fun hx => by
    obtain ⟨c', _, hc'⟩ := Finset.mem_biUnion.mp hx; exact hn_ec (how.2.2.2.2.1 c' (Or.inr (Or.inl hc'))).2
  have hnec3 : e ∉ Finset.univ.biUnion (scSpec4F3 B) := fun hx => by
    obtain ⟨c', _, hc'⟩ := Finset.mem_biUnion.mp hx; exact hn_ec (how.2.2.2.2.1 c' (Or.inr (Or.inr hc'))).2
  have hnot_mk_of : ∀ (h : some c ≠ D.markedComp), e ∉ scMarkedF1 D ∧ e ∉ scMarkedF2 D := fun h =>
    ⟨fun h1 => h (how.2.2.2.2.2.1 (Or.inl h1)), fun h2 => h (how.2.2.2.2.2.1 (Or.inr h2))⟩
  have hnot_ubp_of : ∀ (h : c ∉ D.UnmarkedBPFin), e ∉ D.UnmarkedBPFin.biUnion P.Ec := fun h hx => by
    obtain ⟨c', hc', hec'⟩ := Finset.mem_biUnion.mp hx
    have hcc' := how.2.2.2.2.2.2.1 c' hc' hec'; subst hcc'; exact h hc'
  have hnuoc : e ∉ D.UnmarkedOCFin.biUnion P.Ec := fun hx => by
    obtain ⟨c', hc', hec'⟩ := Finset.mem_biUnion.mp hx
    have hcc' := how.2.2.2.2.2.2.2 c' hc' hec'; subst hcc'; exact hn_uoc hc'
  by_cases htb : D.isTwoBad c
  · obtain ⟨q, hqc⟩ := (D.tbCover c).mp htb
    have hn_nsb : ¬ D.isNSBPath c := fun h => ((D.isNSBPath_iff c).mp h).2.1 htb
    have hn_bp : ¬ D.isBadPath c := fun hbp => by
      have hok := P.kind_ok c; rw [(D.bpSpec c hbp).1] at hok
      have h3 : (P.Ec c).card = 3 := by
        have hEq : [(D.bpData c hbp).2.1, (D.bpData c hbp).2.2.1, (D.bpData c hbp).2.2.2.1].toFinset = P.Ec c := by
          ext f; simp [hok.2.2.2.2.2.1 f]
        rw [← hEq, List.toFinset_card_of_nodup hok.2.2.2.1]; rfl
      have hs := D.tbSpec q
      rcases hqc with rfl | rfl <;> [rw [hs.2.2.2.2.1] at h3; rw [hs.2.2.2.2.2.1] at h3] <;> simp at h3
    have hn_mk : some c ≠ D.markedComp := fun h => by rcases D.marked_mem c h.symm with h' | h'; exact hn_bp h'; exact hn_oc h'
    have hn_ubp : c ∉ D.UnmarkedBPFin := fun h => hn_bp (D.mem_UnmarkedBP ⟨c, h⟩).1
    have hq_uniq : ∀ q', e ∈ scTbF1 B q' ∨ e ∈ scTbF2 B q' ∨ e ∈ scTbPiIn B q' → q' = q := fun q' hq' => by
      by_contra hne
      have h1 : c = q'.1.1 ∨ c = q'.1.2 := (how.2.2.1 q' hq').1
      have hdisj := D.tbDisj q' q hne
      obtain ⟨v, hv⟩ := P.Vc_ne c
      have hv1 : v ∈ P.Vc q'.1.1 ∪ P.Vc q'.1.2 := by rcases h1 with rfl | rfl <;> simp [hv]
      have hv2 : v ∈ P.Vc q.1.1 ∪ P.Vc q.1.2 := by rcases hqc with rfl | rfl <;> simp [hv]
      exact Finset.disjoint_left.mp hdisj hv1 hv2
    have h1_iff : e ∈ scF1_int B ↔ e ∈ scTbF1 B q := by
      simp only [scF1_int, Finset.mem_union, (hnot_nsb_of hn_nsb).1, hntc1, hnec1,
        (hnot_mk_of hn_mk).1, false_or, or_false, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨q', hq'⟩ => by have hqq' := hq_uniq q' (Or.inl hq'); subst hqq'; exact hq', fun h => ⟨q, h⟩⟩
    have h2_iff : e ∈ scF2_int B ↔ e ∈ scTbF2 B q := by
      simp only [scF2_int, Finset.mem_union, (hnot_nsb_of hn_nsb).2, hntc2, hnec2,
        (hnot_mk_of hn_mk).2, false_or, or_false, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨q', hq'⟩ => by have hqq' := hq_uniq q' (Or.inr (Or.inl hq')); subst hqq'; exact hq', fun h => ⟨q, h⟩⟩
    have hin_iff : e ∈ scPiSwapIn B ↔ e ∈ scTbPiIn B q := by
      simp only [scPiSwapIn, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨q', hq'⟩ => by have hqq' := hq_uniq q' (Or.inr (Or.inr hq')); subst hqq'; exact hq', fun h => ⟨q, h⟩⟩
    have h3_no : e ∉ scF3 B := by
      simp only [scF3, Finset.mem_union, hnec3, hnot_ubp_of hn_ubp, hnuoc, or_self, not_false_eq_true]
    have htp := sc_tb_part B q
    have hcov : e ∈ scTbPiIn B q ∨ e ∈ scTbF1 B q ∨ e ∈ scTbF2 B q := by
      have heu : e ∈ P.Ec q.1.1 ∪ P.Ec q.1.2 ∪ scTbPiOut B q := by
        rcases hqc with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hec)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hec)
      rw [← htp.2.2] at heu
      rcases Finset.mem_union.mp heu with hi1 | h2
      · rcases Finset.mem_union.mp hi1 with hi | h1
        · exact Or.inl hi
        · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    refine ⟨fun ⟨h1, h2⟩ => Finset.disjoint_left.mp htp.1 (h1_iff.mp h1) (h2_iff.mp h2),
      fun ⟨_, h3⟩ => h3_no h3, fun ⟨_, h3⟩ => h3_no h3,
      fun ⟨hin, hrest⟩ => by
        rcases hrest with h1 | h2 | h3
        · exact Finset.disjoint_left.mp htp.2.1 (hin_iff.mp hin) (Finset.mem_union_left _ (h1_iff.mp h1))
        · exact Finset.disjoint_left.mp htp.2.1 (hin_iff.mp hin) (Finset.mem_union_right _ (h2_iff.mp h2))
        · exact h3_no h3,
      by rcases hcov with hi | h1 | h2
         · exact Or.inl (hin_iff.mpr hi)
         · exact Or.inr (Or.inl (h1_iff.mpr h1))
         · exact Or.inr (Or.inr (Or.inl (h2_iff.mpr h2)))⟩
  · by_cases hbp : D.isBadPath c
    · have hn_nsb : ¬ D.isNSBPath c := fun h => ((D.isNSBPath_iff c).mp h).2.2 hbp
      by_cases hmk : some c = D.markedComp
      · have hn_ubp : c ∉ D.UnmarkedBPFin := fun h => (D.mem_UnmarkedBP ⟨c, h⟩).2 hmk
        have h1_iff : e ∈ scF1_int B ↔ e ∈ scMarkedF1 D := by
          simp only [scF1_int, Finset.mem_union, (hnot_nsb_of hn_nsb).1, (hnot_tb_of htb).1,
            hntc1, hnec1, false_or]
        have h2_iff : e ∈ scF2_int B ↔ e ∈ scMarkedF2 D := by
          simp only [scF2_int, Finset.mem_union, (hnot_nsb_of hn_nsb).2, (hnot_tb_of htb).2.1,
            hntc2, hnec2, false_or]
        have h3_no : e ∉ scF3 B := by
          simp only [scF3, Finset.mem_union, hnec3, hnot_ubp_of hn_ubp, hnuoc, or_self, not_false_eq_true]
        have hms := sc_marked_sub D
        have hcov : e ∈ scMarkedF1 D ∨ e ∈ scMarkedF2 D :=
          Finset.mem_union.mp ((hms.2.1 c hmk.symm).2.2.symm ▸ hec)
        refine ⟨fun ⟨h1, h2⟩ => Finset.disjoint_left.mp hms.1 (h1_iff.mp h1) (h2_iff.mp h2),
          fun ⟨_, h3⟩ => h3_no h3, fun ⟨_, h3⟩ => h3_no h3, fun ⟨hin, _⟩ => (hnot_tb_of htb).2.2 hin,
          by rcases hcov with h1 | h2; exact Or.inr (Or.inl (h1_iff.mpr h1)); exact Or.inr (Or.inr (Or.inl (h2_iff.mpr h2)))⟩
      · have hubp : c ∈ D.UnmarkedBPFin := by rw [D.UnmarkedBPFin_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbp, hmk⟩
        have h1_no : e ∉ scF1_int B := by
          simp only [scF1_int, Finset.mem_union, (hnot_nsb_of hn_nsb).1, (hnot_tb_of htb).1,
            hntc1, hnec1, (hnot_mk_of hmk).1, or_self, not_false_eq_true]
        have h2_no : e ∉ scF2_int B := by
          simp only [scF2_int, Finset.mem_union, (hnot_nsb_of hn_nsb).2, (hnot_tb_of htb).2.1,
            hntc2, hnec2, (hnot_mk_of hmk).2, or_self, not_false_eq_true]
        have h3_yes : e ∈ scF3 B := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hubp, hec⟩))
        exact ⟨fun ⟨h1, _⟩ => h1_no h1, fun ⟨h1, _⟩ => h1_no h1, fun ⟨h2, _⟩ => h2_no h2,
          fun ⟨hin, _⟩ => (hnot_tb_of htb).2.2 hin, Or.inr (Or.inr (Or.inr h3_yes))⟩
    · have hnsb : D.isNSBPath c := (D.isNSBPath_iff c).mpr ⟨by rw [hk]; trivial, htb, hbp⟩
      have hn_mk : some c ≠ D.markedComp := fun h => by rcases D.marked_mem c h.symm with h' | h'; exact hbp h'; exact hn_oc h'
      have hn_ubp : c ∉ D.UnmarkedBPFin := fun h => hbp (D.mem_UnmarkedBP ⟨c, h⟩).1
      have h1_iff : e ∈ scF1_int B ↔ e ∈ B.F₁_nsb := by
        simp only [scF1_int, Finset.mem_union, (hnot_tb_of htb).1, hntc1, hnec1, (hnot_mk_of hn_mk).1, or_false]
      have h2_iff : e ∈ scF2_int B ↔ e ∈ B.F₂_nsb := by
        simp only [scF2_int, Finset.mem_union, (hnot_tb_of htb).2.1, hntc2, hnec2, (hnot_mk_of hn_mk).2, or_false]
      have h3_no : e ∉ scF3 B := by
        simp only [scF3, Finset.mem_union, hnec3, hnot_ubp_of hn_ubp, hnuoc, or_self, not_false_eq_true]
      have heN : e ∈ D.E_NSB := by rw [D.E_NSB_eq]; exact Finset.mem_filter.mpr ⟨heP, c, hnsb, hec⟩
      refine ⟨fun ⟨h1, h2⟩ => Finset.disjoint_left.mp hnsb12 (h1_iff.mp h1) (h2_iff.mp h2),
        fun ⟨_, h3⟩ => h3_no h3, fun ⟨_, h3⟩ => h3_no h3, fun ⟨hin, _⟩ => (hnot_tb_of htb).2.2 hin,
        by by_cases h1 : e ∈ B.F₁_nsb
           · exact Or.inr (Or.inl (h1_iff.mpr h1))
           · exact Or.inr (Or.inr (Or.inl (h2_iff.mpr (by rw [B.F2_nsb_eq]; exact Finset.mem_sdiff.mpr ⟨heN, h1⟩))))⟩

-- Helper: on any `e ∈ P.H_plus`, classify disjointness across `(scPiSwapIn, scF1_int, scF2_int, scF3)` via `c`!
private lemma sc_Hplus_excl {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) (e : E) (heP : e ∈ P.H_plus) :
    ¬ (e ∈ scF1_int B ∧ e ∈ scF2_int B) ∧
    ¬ (e ∈ scF1_int B ∧ e ∈ scF3 B) ∧
    ¬ (e ∈ scF2_int B ∧ e ∈ scF3 B) ∧
    ¬ (e ∈ scPiSwapIn B ∧ (e ∈ scF1_int B ∨ e ∈ scF2_int B ∨ e ∈ scF3 B)) ∧
    (e ∈ scPiSwapIn B ∨ e ∈ scF1_int B ∨ e ∈ scF2_int B ∨ e ∈ scF3 B) := by
  obtain ⟨c, hec, _⟩ := P.H_plus_cover e heP
  have how := sc_comp_owner B c hec
  have hnot_nsb_of : ∀ (h : ¬ D.isNSBPath c), e ∉ B.F₁_nsb ∧ e ∉ B.F₂_nsb := fun h =>
    ⟨fun h1 => h (how.1 h1), fun h2 => h (how.2.1 h2)⟩
  have hnot_tb_of : ∀ (h : ¬ D.isTwoBad c),
      e ∉ Finset.univ.biUnion (scTbF1 B) ∧ e ∉ Finset.univ.biUnion (scTbF2 B) ∧ e ∉ scPiSwapIn B := by
    intro h; refine ⟨?_, ?_, ?_⟩
    · intro hx; obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hx; exact h (how.2.2.1 q (Or.inl hq)).2
    · intro hx; obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hx; exact h (how.2.2.1 q (Or.inr (Or.inl hq))).2
    · intro hx; obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hx; exact h (how.2.2.1 q (Or.inr (Or.inr hq))).2
  have hnot_tc_of : ∀ (h : ¬ match P.kind c with | .twoCyc _ _ _ _ => True | _ => False),
      e ∉ Finset.univ.biUnion (scTwoCycF1 P) ∧ e ∉ Finset.univ.biUnion (scTwoCycF2 P) := by
    intro h; refine ⟨?_, ?_⟩
    · intro hx; obtain ⟨c', _, hc'⟩ := Finset.mem_biUnion.mp hx; exact h (how.2.2.2.1 c' (Or.inl hc')).2
    · intro hx; obtain ⟨c', _, hc'⟩ := Finset.mem_biUnion.mp hx; exact h (how.2.2.2.1 c' (Or.inr hc')).2
  have hnot_ec_of : ∀ (h : ¬ match P.kind c with | .evenCyc _ _ => True | _ => False),
      e ∉ Finset.univ.biUnion (scEvenCycF1 B) ∧ e ∉ Finset.univ.biUnion (scEvenCycF2 B) ∧
      e ∉ Finset.univ.biUnion (scSpec4F3 B) := by
    intro h; refine ⟨?_, ?_, ?_⟩
    · intro hx; obtain ⟨c', _, hc'⟩ := Finset.mem_biUnion.mp hx; exact h (how.2.2.2.2.1 c' (Or.inl hc')).2
    · intro hx; obtain ⟨c', _, hc'⟩ := Finset.mem_biUnion.mp hx; exact h (how.2.2.2.2.1 c' (Or.inr (Or.inl hc'))).2
    · intro hx; obtain ⟨c', _, hc'⟩ := Finset.mem_biUnion.mp hx; exact h (how.2.2.2.2.1 c' (Or.inr (Or.inr hc'))).2
  have hnot_mk_of : ∀ (h : some c ≠ D.markedComp), e ∉ scMarkedF1 D ∧ e ∉ scMarkedF2 D := fun h =>
    ⟨fun h1 => h (how.2.2.2.2.2.1 (Or.inl h1)), fun h2 => h (how.2.2.2.2.2.1 (Or.inr h2))⟩
  have hnot_ubp_of : ∀ (h : c ∉ D.UnmarkedBPFin), e ∉ D.UnmarkedBPFin.biUnion P.Ec := fun h hx => by
    obtain ⟨c', hc', hec'⟩ := Finset.mem_biUnion.mp hx
    have hcc' := how.2.2.2.2.2.2.1 c' hc' hec'; subst hcc'; exact h hc'
  have hnot_uoc_of : ∀ (h : c ∉ D.UnmarkedOCFin), e ∉ D.UnmarkedOCFin.biUnion P.Ec := fun h hx => by
    obtain ⟨c', hc', hec'⟩ := Finset.mem_biUnion.mp hx
    have hcc' := how.2.2.2.2.2.2.2 c' hc' hec'; subst hcc'; exact h hc'
  -- Split by `P.kind c`!
  cases hk : P.kind c with
  | iso v =>
    have hok := hk ▸ P.kind_ok c; rw [hok.2] at hec; exact absurd hec (Finset.notMem_empty _)
  | twoCyc u v e₁ e₂ =>
    have hn_nsb : ¬ D.isNSBPath c := fun h => by have := ((D.isNSBPath_iff c).mp h).1; rw [hk] at this; exact this
    have hn_tb : ¬ D.isTwoBad c := fun h => by
      obtain ⟨c', hc'⟩ := (D.isTwoBad_iff c).mp h; have := ((D.PairsWith_iff c c').mp hc').2.2; rw [hk] at this; exact this
    have hn_ec : ¬ match P.kind c with | .evenCyc _ _ => True | _ => False := by rw [hk]; exact id
    have hn_bp : ¬ D.isBadPath c := fun h => by have := (D.isBadPath_iff c).mp h; rw [hk] at this; exact this
    have hn_oc : ¬ D.isOddCyc c := fun h => by have := (D.isOddCyc_iff c).mp h; rw [hk] at this; exact this
    have hn_mk : some c ≠ D.markedComp := fun h => by rcases D.marked_mem c h.symm with h' | h'; exact hn_bp h'; exact hn_oc h'
    have hn_ubp : c ∉ D.UnmarkedBPFin := fun h => hn_bp (D.mem_UnmarkedBP ⟨c, h⟩).1
    have hn_uoc : c ∉ D.UnmarkedOCFin := fun h => by
      rw [D.UnmarkedOCFin_eq] at h; exact hn_oc (Finset.mem_filter.mp h).2.1
    have htc := sc_twoCyc_sub P c
    have hcov : e ∈ scTwoCycF1 P c ∨ e ∈ scTwoCycF2 P c :=
      Finset.mem_union.mp ((htc.2.2.2 (by rw [hk]; trivial)).symm ▸ hec)
    have h1_iff : e ∈ scF1_int B ↔ e ∈ scTwoCycF1 P c := by
      simp only [scF1_int, Finset.mem_union, (hnot_nsb_of hn_nsb).1, (hnot_tb_of hn_tb).1,
        (hnot_ec_of hn_ec).1, (hnot_mk_of hn_mk).1, false_or, or_false, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨c', hc'⟩ => by have hcc' := (how.2.2.2.1 c' (Or.inl hc')).1; subst hcc'; exact hc', fun h => ⟨c, h⟩⟩
    have h2_iff : e ∈ scF2_int B ↔ e ∈ scTwoCycF2 P c := by
      simp only [scF2_int, Finset.mem_union, (hnot_nsb_of hn_nsb).2, (hnot_tb_of hn_tb).2.1,
        (hnot_ec_of hn_ec).2.1, (hnot_mk_of hn_mk).2, false_or, or_false, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨c', hc'⟩ => by have hcc' := (how.2.2.2.1 c' (Or.inr hc')).1; subst hcc'; exact hc', fun h => ⟨c, h⟩⟩
    have h3_no : e ∉ scF3 B := by
      simp only [scF3, Finset.mem_union, (hnot_ec_of hn_ec).2.2, hnot_ubp_of hn_ubp, hnot_uoc_of hn_uoc, or_self, not_false_eq_true]
    refine ⟨fun ⟨h1, h2⟩ => Finset.disjoint_left.mp htc.2.2.1 (h1_iff.mp h1) (h2_iff.mp h2),
      fun ⟨_, h3⟩ => h3_no h3, fun ⟨_, h3⟩ => h3_no h3, fun ⟨hin, _⟩ => (hnot_tb_of hn_tb).2.2 hin,
      by rcases hcov with h1 | h2; exact Or.inr (Or.inl (h1_iff.mpr h1)); exact Or.inr (Or.inr (Or.inl (h2_iff.mpr h2)))⟩
  | evenCyc vs es =>
    have hn_nsb : ¬ D.isNSBPath c := fun h => by have := ((D.isNSBPath_iff c).mp h).1; rw [hk] at this; exact this
    have hn_tb : ¬ D.isTwoBad c := fun h => by
      obtain ⟨c', hc'⟩ := (D.isTwoBad_iff c).mp h; have := ((D.PairsWith_iff c c').mp hc').2.2; rw [hk] at this; exact this
    have hn_tc : ¬ match P.kind c with | .twoCyc _ _ _ _ => True | _ => False := by rw [hk]; exact id
    have hn_bp : ¬ D.isBadPath c := fun h => by have := (D.isBadPath_iff c).mp h; rw [hk] at this; exact this
    have hn_oc : ¬ D.isOddCyc c := fun h => by have := (D.isOddCyc_iff c).mp h; rw [hk] at this; exact this
    have hn_mk : some c ≠ D.markedComp := fun h => by rcases D.marked_mem c h.symm with h' | h'; exact hn_bp h'; exact hn_oc h'
    have hn_ubp : c ∉ D.UnmarkedBPFin := fun h => hn_bp (D.mem_UnmarkedBP ⟨c, h⟩).1
    have hn_uoc : c ∉ D.UnmarkedOCFin := fun h => by
      rw [D.UnmarkedOCFin_eq] at h; exact hn_oc (Finset.mem_filter.mp h).2.1
    have hev := sc_evenCyc_sub B c
    have hev2 := hev.2.2.2 (by rw [hk]; trivial)
    have h1_iff : e ∈ scF1_int B ↔ e ∈ scEvenCycF1 B c := by
      simp only [scF1_int, Finset.mem_union, (hnot_nsb_of hn_nsb).1, (hnot_tb_of hn_tb).1,
        (hnot_tc_of hn_tc).1, (hnot_mk_of hn_mk).1, false_or, or_false, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨c', hc'⟩ => by have hcc' := (how.2.2.2.2.1 c' (Or.inl hc')).1; subst hcc'; exact hc', fun h => ⟨c, h⟩⟩
    have h2_iff : e ∈ scF2_int B ↔ e ∈ scEvenCycF2 B c := by
      simp only [scF2_int, Finset.mem_union, (hnot_nsb_of hn_nsb).2, (hnot_tb_of hn_tb).2.1,
        (hnot_tc_of hn_tc).2, (hnot_mk_of hn_mk).2, false_or, or_false, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨c', hc'⟩ => by have hcc' := (how.2.2.2.2.1 c' (Or.inr (Or.inl hc'))).1; subst hcc'; exact hc', fun h => ⟨c, h⟩⟩
    have h3_iff : e ∈ scF3 B ↔ e ∈ scSpec4F3 B c := by
      simp only [scF3, Finset.mem_union, hnot_ubp_of hn_ubp, hnot_uoc_of hn_uoc, or_false,
        Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨c', hc'⟩ => by have hcc' := (how.2.2.2.2.1 c' (Or.inr (Or.inr hc'))).1; subst hcc'; exact hc', fun h => ⟨c, h⟩⟩
    have hcov : e ∈ scEvenCycF1 B c ∨ e ∈ scEvenCycF2 B c ∨ e ∈ scSpec4F3 B c := by
      have h := hev2.1.symm ▸ hec
      rcases Finset.mem_union.mp h with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    refine ⟨fun ⟨h1, h2⟩ => Finset.disjoint_left.mp hev.2.2.1 (h1_iff.mp h1) (h2_iff.mp h2),
      fun ⟨h1, h3⟩ => Finset.disjoint_left.mp hev2.2 (Finset.mem_union_left _ (h1_iff.mp h1)) (h3_iff.mp h3),
      fun ⟨h2, h3⟩ => Finset.disjoint_left.mp hev2.2 (Finset.mem_union_right _ (h2_iff.mp h2)) (h3_iff.mp h3),
      fun ⟨hin, _⟩ => (hnot_tb_of hn_tb).2.2 hin,
      by rcases hcov with h1 | h2 | h3
         · exact Or.inr (Or.inl (h1_iff.mpr h1))
         · exact Or.inr (Or.inr (Or.inl (h2_iff.mpr h2)))
         · exact Or.inr (Or.inr (Or.inr (h3_iff.mpr h3)))⟩
  | oddCyc vs es =>
    have hn_nsb : ¬ D.isNSBPath c := fun h => by have := ((D.isNSBPath_iff c).mp h).1; rw [hk] at this; exact this
    have hn_tb : ¬ D.isTwoBad c := fun h => by
      obtain ⟨c', hc'⟩ := (D.isTwoBad_iff c).mp h; have := ((D.PairsWith_iff c c').mp hc').2.2; rw [hk] at this; exact this
    have hn_tc : ¬ match P.kind c with | .twoCyc _ _ _ _ => True | _ => False := by rw [hk]; exact id
    have hn_ec : ¬ match P.kind c with | .evenCyc _ _ => True | _ => False := by rw [hk]; exact id
    have hn_bp : ¬ D.isBadPath c := fun h => by have := (D.isBadPath_iff c).mp h; rw [hk] at this; exact this
    have hn_ubp : c ∉ D.UnmarkedBPFin := fun h => hn_bp (D.mem_UnmarkedBP ⟨c, h⟩).1
    have hoc : D.isOddCyc c := (D.isOddCyc_iff c).mpr (by rw [hk]; trivial)
    by_cases hmk : some c = D.markedComp
    · have hn_uoc : c ∉ D.UnmarkedOCFin := fun h => by rw [D.UnmarkedOCFin_eq] at h; exact (Finset.mem_filter.mp h).2.2 hmk
      have h1_iff : e ∈ scF1_int B ↔ e ∈ scMarkedF1 D := by
        simp only [scF1_int, Finset.mem_union, (hnot_nsb_of hn_nsb).1, (hnot_tb_of hn_tb).1,
          (hnot_tc_of hn_tc).1, (hnot_ec_of hn_ec).1, false_or]
      have h2_iff : e ∈ scF2_int B ↔ e ∈ scMarkedF2 D := by
        simp only [scF2_int, Finset.mem_union, (hnot_nsb_of hn_nsb).2, (hnot_tb_of hn_tb).2.1,
          (hnot_tc_of hn_tc).2, (hnot_ec_of hn_ec).2.1, false_or]
      have h3_no : e ∉ scF3 B := by
        simp only [scF3, Finset.mem_union, (hnot_ec_of hn_ec).2.2, hnot_ubp_of hn_ubp, hnot_uoc_of hn_uoc, or_self, not_false_eq_true]
      have hms := sc_marked_sub D
      have hcov : e ∈ scMarkedF1 D ∨ e ∈ scMarkedF2 D :=
        Finset.mem_union.mp ((hms.2.1 c hmk.symm).2.2.symm ▸ hec)
      refine ⟨fun ⟨h1, h2⟩ => Finset.disjoint_left.mp hms.1 (h1_iff.mp h1) (h2_iff.mp h2),
        fun ⟨_, h3⟩ => h3_no h3, fun ⟨_, h3⟩ => h3_no h3, fun ⟨hin, _⟩ => (hnot_tb_of hn_tb).2.2 hin,
        by rcases hcov with h1 | h2; exact Or.inr (Or.inl (h1_iff.mpr h1)); exact Or.inr (Or.inr (Or.inl (h2_iff.mpr h2)))⟩
    · have huoc : c ∈ D.UnmarkedOCFin := by rw [D.UnmarkedOCFin_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hoc, hmk⟩
      have h1_no : e ∉ scF1_int B := by
        simp only [scF1_int, Finset.mem_union, (hnot_nsb_of hn_nsb).1, (hnot_tb_of hn_tb).1,
          (hnot_tc_of hn_tc).1, (hnot_ec_of hn_ec).1, (hnot_mk_of hmk).1, or_self, not_false_eq_true]
      have h2_no : e ∉ scF2_int B := by
        simp only [scF2_int, Finset.mem_union, (hnot_nsb_of hn_nsb).2, (hnot_tb_of hn_tb).2.1,
          (hnot_tc_of hn_tc).2, (hnot_ec_of hn_ec).2.1, (hnot_mk_of hmk).2, or_self, not_false_eq_true]
      have h3_yes : e ∈ scF3 B := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, huoc, hec⟩)
      exact ⟨fun ⟨h1, _⟩ => h1_no h1, fun ⟨h1, _⟩ => h1_no h1, fun ⟨h2, _⟩ => h2_no h2,
        fun ⟨hin, _⟩ => (hnot_tb_of hn_tb).2.2 hin, Or.inr (Or.inr (Or.inr h3_yes))⟩
  | path vs es => exact sc_Hplus_excl_path B e heP c hec vs es hk
-- Helper: on any `e ∈ scPiSwapOut B`, `e` belongs to EXACTLY one of `scF1_int B` or `scF2_int B` (and neither `scF3 B` nor `scPiSwapIn B`)!
private lemma sc_Out_excl {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) (e : E) (heO : e ∈ scPiSwapOut B) :
    ¬ (e ∈ scF1_int B ∧ e ∈ scF2_int B) ∧ e ∉ scF3 B ∧ e ∉ scPiSwapIn B ∧
    (e ∈ scF1_int B ∨ e ∈ scF2_int B) := by
  have hsw := sc_swap_props B
  have hio := sc_int_in_Hplus_or_out B
  obtain ⟨q, _, hqO⟩ := Finset.mem_biUnion.mp heO
  have he_pi : e ∈ π := hsw.1 heO
  have hnot_Hp : e ∉ P.H_plus := fun h => (sc_Hplus_props h).1 he_pi
  have hF3_no : e ∉ scF3 B := fun h => hnot_Hp (hio.2.2.1 e h)
  have hIn_no : e ∉ scPiSwapIn B := fun h => hnot_Hp (hio.2.2.2 e h)
  have hq_uniq : ∀ q', e ∈ scTbF1 B q' ∨ e ∈ scTbF2 B q' → q' = q := fun q' hq' => by
    by_contra hne
    have h1 : e ∈ ({D.tbM1 q', D.tbM2 q', D.tbE12 q', D.tbE34 q'} : Finset E) := by
      rcases hq' with h | h <;> [dsimp only [scTbF1] at h; dsimp only [scTbF2] at h] <;>
        split_ifs at h <;> simp [Finset.mem_singleton.mp h]
    have h2 : e ∈ ({D.tbM1 q, D.tbM2 q, D.tbE12 q, D.tbE34 q} : Finset E) := by
      dsimp only [scTbPiOut] at hqO; split_ifs at hqO
      · rcases Finset.mem_insert.mp hqO with rfl | h2 <;> simp_all
      · exact absurd hqO (Finset.notMem_empty _)
    exact Finset.disjoint_left.mp (sc_tb_edge_disj D q' q hne) h1 h2
  have h1_iff : e ∈ scF1_int B ↔ e ∈ scTbF1 B q := by
    have hnsb : e ∉ B.F₁_nsb := fun h => hnot_Hp (by have := B.F1_nsb_sub h; rw [D.E_NSB_eq] at this; exact (Finset.mem_filter.mp this).1)
    have htc : e ∉ Finset.univ.biUnion (scTwoCycF1 P) := fun h => by
      obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp h; exact hnot_Hp (sc_Ec_Hplus c ((sc_twoCyc_sub P c).1 hc))
    have hec : e ∉ Finset.univ.biUnion (scEvenCycF1 B) := fun h => by
      obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp h; exact hnot_Hp (sc_Ec_Hplus c ((sc_evenCyc_sub B c).1 hc))
    have hmk : e ∉ scMarkedF1 D := fun h => by
      cases hm : D.markedComp with
      | none => rw [(sc_marked_sub D).2.2 hm |>.1] at h; exact Finset.notMem_empty _ h
      | some c_m => exact hnot_Hp (sc_Ec_Hplus c_m ((sc_marked_sub D).2.1 c_m hm |>.1 h))
    simp only [scF1_int, Finset.mem_union, hnsb, htc, hec, hmk, false_or, or_false, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨q', hq'⟩ => hq_uniq q' (Or.inl hq') ▸ hq', fun h => ⟨q, h⟩⟩
  have h2_iff : e ∈ scF2_int B ↔ e ∈ scTbF2 B q := by
    have hnsb : e ∉ B.F₂_nsb := fun h => hnot_Hp (by rw [B.F2_nsb_eq] at h; have := (Finset.mem_sdiff.mp h).1; rw [D.E_NSB_eq] at this; exact (Finset.mem_filter.mp this).1)
    have htc : e ∉ Finset.univ.biUnion (scTwoCycF2 P) := fun h => by
      obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp h; exact hnot_Hp (sc_Ec_Hplus c ((sc_twoCyc_sub P c).2.1 hc))
    have hec : e ∉ Finset.univ.biUnion (scEvenCycF2 B) := fun h => by
      obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp h; exact hnot_Hp (sc_Ec_Hplus c ((sc_evenCyc_sub B c).2.1 hc))
    have hmk : e ∉ scMarkedF2 D := fun h => by
      cases hm : D.markedComp with
      | none => rw [(sc_marked_sub D).2.2 hm |>.2] at h; exact Finset.notMem_empty _ h
      | some c_m => exact hnot_Hp (sc_Ec_Hplus c_m ((sc_marked_sub D).2.1 c_m hm |>.2.1 h))
    simp only [scF2_int, Finset.mem_union, hnsb, htc, hec, hmk, false_or, or_false, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨q', hq'⟩ => hq_uniq q' (Or.inr hq') ▸ hq', fun h => ⟨q, h⟩⟩
  have htp := sc_tb_part B q
  have hcov : e ∈ scTbF1 B q ∨ e ∈ scTbF2 B q := by
    have heu : e ∈ P.Ec q.1.1 ∪ P.Ec q.1.2 ∪ scTbPiOut B q := Finset.mem_union_right _ hqO
    rw [← htp.2.2] at heu; simp only [Finset.mem_union] at heu
    rcases heu with (hi | h1) | h2
    · exact absurd (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hi⟩) hIn_no
    · exact Or.inl h1
    · exact Or.inr h2
  refine ⟨fun ⟨h1, h2⟩ => Finset.disjoint_left.mp htp.1 (h1_iff.mp h1) (h2_iff.mp h2),
    hF3_no, hIn_no, by rcases hcov with h1 | h2; exact Or.inl (h1_iff.mpr h1); exact Or.inr (h2_iff.mpr h2)⟩
-- Disjointness and cover properties for `SingleCompOutput`:
private lemma sc_disj_and_cover {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
  {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
  (B : BalancedAuxOutput G hloop π V₁ S P D) :
  (∀ e ∈ scF1 B, ∀ w ∈ G.ends e, w ∈ S) ∧
  (∀ e ∈ scF2 B, ∀ w ∈ G.ends e, w ∈ S) ∧
  (∀ e ∈ scF3 B, ∀ w ∈ G.ends e, w ∈ S) ∧
  Disjoint (scF1 B) (scF2 B) ∧
  Disjoint (scF1 B) (scF3 B) ∧
    Disjoint (scF2 B) (scF3 B) ∧
    Disjoint (scPiSwapIn B) (scF1 B ∪ scF2 B ∪ scF3 B) ∧
    scPiSwapIn B ∪ scF1 B ∪ scF2 B ∪ scF3 B =
      (Finset.univ.filter fun e => e ∉ π ∧ ∀ w ∈ G.ends e, w ∈ S) ∪ scPiSwapOut B ∧
    (∀ e ∈ scF1 B, e ∉ π ∨ e ∈ scPiSwapOut B) ∧
    (∀ e ∈ scF2 B, e ∉ π ∨ e ∈ scPiSwapOut B) ∧
    (∀ e ∈ scF3 B, e ∉ π) := by
  have hsw := sc_swap_props B
  have hio := sc_int_in_Hplus_or_out B
  have hcut_disj_int : ∀ X : Finset E, (∀ e ∈ X, e ∈ P.H_plus ∨ e ∈ scPiSwapOut B) → Disjoint P.H_minus X := by
    intro X hX; rw [Finset.disjoint_left]; intro e h1 h2
    have h1p := sc_Hminus_props h1
    rcases hX e h2 with hP | hO
    · exact (sc_Hplus_props hP).2.1 h1p.2.1
    · exact hsw.2.2.1 e hO h1p.2.1
  have hF1c_sub : B.F₁_cut ⊆ P.H_minus := B.F1_cut_sub
  have hF2c_sub : B.F₂_cut ⊆ P.H_minus := by rw [B.F2_cut_eq]; exact Finset.sdiff_subset
  have hcut12 : Disjoint B.F₁_cut B.F₂_cut := by rw [B.F2_cut_eq]; exact Finset.disjoint_sdiff
  have hHplus_excl := sc_Hplus_excl B
  have hOut_excl := sc_Out_excl B
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he w hw; rcases Finset.mem_union.mp he with hc | hi
    · exact (sc_Hminus_props (hF1c_sub hc)).2.2 w hw
    · rcases hio.1 e hi with hP | hO
      · exact (sc_Hplus_props hP).2.2 w hw
      · exact hsw.2.1 e hO w hw
  · intro e he w hw; rcases Finset.mem_union.mp he with hc | hi
    · exact (sc_Hminus_props (hF2c_sub hc)).2.2 w hw
    · rcases hio.2.1 e hi with hP | hO
      · exact (sc_Hplus_props hP).2.2 w hw
      · exact hsw.2.1 e hO w hw
  · intro e he w hw; exact (sc_Hplus_props (hio.2.2.1 e he)).2.2 w hw
  · rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_union.mp h1 with hc1 | hi1 <;> rcases Finset.mem_union.mp h2 with hc2 | hi2
    · exact Finset.disjoint_left.mp hcut12 hc1 hc2
    · exact Finset.disjoint_left.mp (hcut_disj_int _ hio.2.1) (hF1c_sub hc1) hi2
    · exact Finset.disjoint_left.mp (hcut_disj_int _ hio.1) (hF2c_sub hc2) hi1
    · rcases hio.1 e hi1 with hP | hO
      · exact (hHplus_excl e hP).1 ⟨hi1, hi2⟩
      · exact (hOut_excl e hO).1 ⟨hi1, hi2⟩
  · rw [Finset.disjoint_left]; intro e h1 h3
    rcases Finset.mem_union.mp h1 with hc1 | hi1
    · exact Finset.disjoint_left.mp (hcut_disj_int _ fun x hx => Or.inl (hio.2.2.1 x hx)) (hF1c_sub hc1) h3
    · exact (hHplus_excl e (hio.2.2.1 e h3)).2.1 ⟨hi1, h3⟩
  · rw [Finset.disjoint_left]; intro e h2 h3
    rcases Finset.mem_union.mp h2 with hc2 | hi2
    · exact Finset.disjoint_left.mp (hcut_disj_int _ fun x hx => Or.inl (hio.2.2.1 x hx)) (hF2c_sub hc2) h3
    · exact (hHplus_excl e (hio.2.2.1 e h3)).2.2.1 ⟨hi2, h3⟩
  · rw [Finset.disjoint_left]; intro e hin hF
    have hP := hio.2.2.2 e hin
    simp only [Finset.mem_union, scF1, scF2] at hF
    rcases hF with (((hc1 | hi1) | (hc2 | hi2)) | h3)
    · exact (sc_Hplus_props hP).2.1 (sc_Hminus_props (hF1c_sub hc1)).2.1
    · exact (hHplus_excl e hP).2.2.2.1 ⟨hin, Or.inl hi1⟩
    · exact (sc_Hplus_props hP).2.1 (sc_Hminus_props (hF2c_sub hc2)).2.1
    · exact (hHplus_excl e hP).2.2.2.1 ⟨hin, Or.inr (Or.inl hi2)⟩
    · exact (hHplus_excl e hP).2.2.2.1 ⟨hin, Or.inr (Or.inr h3)⟩
  · ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, scF1, scF2]
    constructor
    · rintro ((((hin | (hc1 | hi1)) | (hc2 | hi2)) | h3))
      · have h := sc_Hplus_props (hio.2.2.2 e hin); exact Or.inl ⟨h.1, h.2.2⟩
      · have h := sc_Hminus_props (hF1c_sub hc1); exact Or.inl ⟨h.1, h.2.2⟩
      · rcases hio.1 e hi1 with hP | hO
        · have h := sc_Hplus_props hP; exact Or.inl ⟨h.1, h.2.2⟩
        · exact Or.inr hO
      · have h := sc_Hminus_props (hF2c_sub hc2); exact Or.inl ⟨h.1, h.2.2⟩
      · rcases hio.2.1 e hi2 with hP | hO
        · have h := sc_Hplus_props hP; exact Or.inl ⟨h.1, h.2.2⟩
        · exact Or.inr hO
      · have h := sc_Hplus_props (hio.2.2.1 e h3); exact Or.inl ⟨h.1, h.2.2⟩
    · rintro (⟨hnpi, hS⟩ | hO)
      · have heH : e ∈ P.E_H := by rw [P.E_H_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnpi, hS⟩
        by_cases hcut : e ∈ G.cutEdges V₁
        · have heM : e ∈ P.H_minus := by rw [P.H_minus_eq]; exact Finset.mem_filter.mpr ⟨heH, hcut⟩
          by_cases h1 : e ∈ B.F₁_cut
          · exact Or.inl (Or.inl (Or.inr (Or.inl h1)))
          · exact Or.inl (Or.inr (Or.inl (by rw [B.F2_cut_eq]; exact Finset.mem_sdiff.mpr ⟨heM, h1⟩)))
        · have heP : e ∈ P.H_plus := by rw [P.H_plus_eq]; exact Finset.mem_filter.mpr ⟨heH, hcut⟩
          rcases (hHplus_excl e heP).2.2.2.2 with hi | h1 | h2 | h3
          · exact Or.inl (Or.inl (Or.inl hi))
          · exact Or.inl (Or.inl (Or.inr (Or.inr h1)))
          · exact Or.inl (Or.inr (Or.inr h2))
          · exact Or.inr h3
      · rcases (hOut_excl e hO).2.2.2 with h1 | h2
        · exact Or.inl (Or.inl (Or.inr (Or.inr h1)))
        · exact Or.inl (Or.inr (Or.inr h2))
  · intro e he; rcases Finset.mem_union.mp he with hc | hi
    · exact Or.inl (sc_Hminus_props (hF1c_sub hc)).1
    · rcases hio.1 e hi with hP | hO; exact Or.inl (sc_Hplus_props hP).1; exact Or.inr hO
  · intro e he; rcases Finset.mem_union.mp he with hc | hi
    · exact Or.inl (sc_Hminus_props (hF2c_sub hc)).1
    · rcases hio.2.1 e hi with hP | hO; exact Or.inl (sc_Hplus_props hP).1; exact Or.inr hO
  · intro e he; exact (sc_Hplus_props (hio.2.2.1 e he)).1
-- Continuation of `section SingleCompAssembly` (`sc_local_deg`, `sc_lists_props`, `sc_twoBad/markedBP/zeroBad_local`, `single_component_decomp`).

-- Exact local edge filter at any `v : S` for `scF1_int`, `scF2_int`, `scF3`:
private lemma sc_int_filter_v_mem {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) (v : S) :
    (∀ e ∈ scF1_int B ∪ scF2_int B ∪ scF3 B, v.1 ∈ G.ends e →
      e ∈ P.Ec (P.compOf v) ∨ ∃ q : D.TwoBadPairFin,
        (P.compOf v = q.1.1 ∨ P.compOf v = q.1.2) ∧ (e = D.tbM1 q ∨ e = D.tbM2 q)) := by
  set c := P.compOf v
  have hv_c : v.1 ∈ P.Vc c := (P.mem_Vc_iff v c).mpr rfl
  have hio := sc_int_in_Hplus_or_out B
  intro e he hve
  have hPO : e ∈ P.H_plus ∨ e ∈ scPiSwapOut B := by
    simp only [Finset.mem_union] at he
    rcases he with (h1 | h2) | h3
    · exact hio.1 e h1
    · exact hio.2.1 e h2
    · exact Or.inl (hio.2.2.1 e h3)
  rcases hPO with hP | hO
  · exact Or.inl ((P.Ec_mem_iff e hP c).mpr ⟨v.1, hve, hv_c⟩)
  · right
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hO
    dsimp only [scTbPiOut] at hq; split_ifs at hq
    · rcases D.tbSpec q with ⟨_, _, hVc1, hVc2, _, _, _, _, _, _, _, _, hm1_e, hm2_e, _, _⟩
      have hvc : v.1 ∈ P.Vc q.1.1 ∪ P.Vc q.1.2 := by
        rcases Finset.mem_insert.mp hq with rfl | h2
        · rw [hm1_e, Sym2.mem_iff] at hve; rcases hve with h1 | h1 <;> rw [h1] <;> simp [hVc1, hVc2]
        · rw [Finset.mem_singleton.mp h2, hm2_e, Sym2.mem_iff] at hve; rcases hve with h1 | h1 <;> rw [h1] <;> simp [hVc1, hVc2]
      have hcq : c = q.1.1 ∨ c = q.1.2 := by
        rcases Finset.mem_union.mp hvc with h1 | h2
        · exact Or.inl ((P.mem_Vc_iff v q.1.1).mp h1)
        · exact Or.inr ((P.mem_Vc_iff v q.1.2).mp h2)
      refine ⟨q, hcq, ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | h2
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_singleton.mp h2)
    · exact absurd hq (Finset.notMem_empty _)

private lemma sc_deg_at_v_path_twoBad {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) (v : S) (vs : List V) (es : List E)
    (hk : P.kind (P.compOf v) = .path vs es)
    (hdeg1_eq : G.subDegree (scF1 B) v.1 =
      (B.F₁_cut.filter fun e => v.1 ∈ G.ends e).card + ((scF1_int B).filter fun e => v.1 ∈ G.ends e).card)
    (hdeg2_eq : G.subDegree (scF2 B) v.1 =
      (B.F₂_cut.filter fun e => v.1 ∈ G.ends e).card + ((scF2_int B).filter fun e => v.1 ∈ G.ends e).card)
    (hdeg3_le2 : G.subDegree (scF3 B) v.1 ≤ 2)
    (hnot_spec4_of : (¬ match P.kind (P.compOf v) with | .evenCyc _ _ => True | _ => False) → ¬ scIsSpec4 B (P.compOf v))
    (htb : D.isTwoBad (P.compOf v)) :
    (G.subDegree (scF1 B) v.1 ≤ 2 ∧ G.subDegree (scF2 B) v.1 ≤ 2 ∧ G.subDegree (scF3 B) v.1 ≤ 2) ∧
    (P.sideC (P.compOf v) = true → ((scF1_int B).filter fun e => v.1 ∈ G.ends e).card ≤ 1) ∧
    (P.sideC (P.compOf v) = false → ((scF2_int B).filter fun e => v.1 ∈ G.ends e).card ≤ 1) ∧
    (P.compOf v ∈ D.UnmarkedOCFin → G.subDegree (scF1 B) v.1 = 1 ∧ G.subDegree (scF2 B) v.1 = 1) ∧
    (scIsSpec4 B (P.compOf v) → G.subDegree (scF1 B) v.1 = 1 ∧ G.subDegree (scF2 B) v.1 = 1) ∧
    (∀ p : D.UnmarkedBPFin, P.compOf v = p.1 →
      G.subDegree (scF1 B) v.1 = (B.F₁_cut.filter fun e => v.1 ∈ G.ends e).card ∧
      G.subDegree (scF2 B) v.1 = (B.F₂_cut.filter fun e => v.1 ∈ G.ends e).card) := by
  set c := P.compOf v
  have hv_c : v.1 ∈ P.Vc c := (P.mem_Vc_iff v c).mpr rfl
  obtain ⟨q, hqc⟩ := (D.tbCover c).mp htb
  rcases D.tbSpec q with ⟨hndV, _, hVc1, hVc2, hEc1, hEc2, _, _, _, _, _, _, hm1_e, hm2_e, he12_e, he34_e⟩
  have h1_sub : ((scF1_int B).filter fun e => v.1 ∈ G.ends e) ⊆ (scTbF1 B q).filter fun e => v.1 ∈ G.ends e := by
    intro e he; obtain ⟨h1, hve⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨?_, hve⟩
    rcases sc_int_filter_v_mem B v e (Finset.mem_union_left _ (Finset.mem_union_left _ h1)) hve with hec | ⟨q', hcq', hM⟩
    · have how := sc_comp_owner B c hec
      simp only [scF1_int, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at h1
      rcases h1 with ((((h | ⟨q', h⟩) | ⟨c', h⟩) | ⟨c', h⟩) | h)
      · exact absurd htb ((D.isNSBPath_iff c).mp (how.1 h)).2.1
      · have hqq' : q' = q := by
          by_contra hne; have hcq' := (how.2.2.1 q' (Or.inl h)).1
          have h1v : v.1 ∈ P.Vc q'.1.1 ∪ P.Vc q'.1.2 := by
            rcases hcq' with h1 | h1
            · exact Finset.mem_union_left _ (h1 ▸ hv_c)
            · exact Finset.mem_union_right _ (h1 ▸ hv_c)
          have h2v : v.1 ∈ P.Vc q.1.1 ∪ P.Vc q.1.2 := by
            rcases hqc with h1 | h1
            · exact Finset.mem_union_left _ (h1 ▸ hv_c)
            · exact Finset.mem_union_right _ (h1 ▸ hv_c)
          exact Finset.disjoint_left.mp (D.tbDisj q' q hne) h1v h2v
        exact hqq' ▸ h
      · have := (how.2.2.2.1 c' (Or.inl h)).2; rw [hk] at this; exact False.elim this
      · have := (how.2.2.2.2.1 c' (Or.inl h)).2; rw [hk] at this; exact False.elim this
      · have hmk := how.2.2.2.2.2.1 (Or.inl h)
        rcases D.marked_mem c hmk.symm with hbp | hoc
        · have hok' := (D.bpSpec c hbp).1 ▸ P.kind_ok c
          have h3 : (P.Ec c).card = 3 := by
            have hEq : [(D.bpData c hbp).2.1, (D.bpData c hbp).2.2.1, (D.bpData c hbp).2.2.2.1].toFinset = P.Ec c := by
              ext f; simp [hok'.2.2.2.2.2.1 f]
            rw [← hEq, List.toFinset_card_of_nodup hok'.2.2.2.1]; rfl
          rcases hqc with h1 | h1 <;> [rw [h1, hEc1] at h3; rw [h1, hEc2] at h3] <;> simp at h3
        · have := (D.isOddCyc_iff c).mp hoc; rw [hk] at this; exact False.elim this
    · have hqq' : q' = q := by
        by_contra hne
        have h1v : v.1 ∈ P.Vc q'.1.1 ∪ P.Vc q'.1.2 := by
          rcases hcq' with h1 | h1
          · exact Finset.mem_union_left _ (h1 ▸ hv_c)
          · exact Finset.mem_union_right _ (h1 ▸ hv_c)
        have h2v : v.1 ∈ P.Vc q.1.1 ∪ P.Vc q.1.2 := by
          rcases hqc with h1 | h1
          · exact Finset.mem_union_left _ (h1 ▸ hv_c)
          · exact Finset.mem_union_right _ (h1 ▸ hv_c)
        exact Finset.disjoint_left.mp (D.tbDisj q' q hne) h1v h2v
      subst hqq'
      have hpi : e ∈ π := by rcases hM with rfl | rfl; exact (sc_tbM_props D q').1; exact (sc_tbM_props D q').2.1
      have hnotP : e ∉ P.H_plus := fun h => (sc_Hplus_props h).1 hpi
      simp only [scF1_int, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at h1
      rcases h1 with ((((h | ⟨q'', h⟩) | ⟨c', h⟩) | ⟨c', h⟩) | h)
      · exact absurd (by have := B.F1_nsb_sub h; rw [D.E_NSB_eq] at this; exact (Finset.mem_filter.mp this).1) hnotP
      · have hqq'' : q'' = q' := by
          by_contra hne
          have hA : e ∈ ({D.tbM1 q'', D.tbM2 q'', D.tbE12 q'', D.tbE34 q''} : Finset E) := by
            dsimp only [scTbF1] at h; split_ifs at h <;> rw [Finset.mem_singleton.mp h] <;> simp
          have hB : e ∈ ({D.tbM1 q', D.tbM2 q', D.tbE12 q', D.tbE34 q'} : Finset E) := by
            rcases hM with rfl | rfl <;> simp
          exact Finset.disjoint_left.mp (sc_tb_edge_disj D q'' q' hne) hA hB
        exact hqq'' ▸ h
      · exact absurd (sc_Ec_Hplus c' ((sc_twoCyc_sub P c').1 h)) hnotP
      · exact absurd (sc_Ec_Hplus c' ((sc_evenCyc_sub B c').1 h)) hnotP
      · cases hm : D.markedComp with
        | none => rw [(sc_marked_sub D).2.2 hm |>.1] at h; exact absurd h (Finset.notMem_empty _)
        | some c_m => exact absurd (sc_Ec_Hplus c_m ((sc_marked_sub D).2.1 c_m hm |>.1 h)) hnotP
  have h2_sub : ((scF2_int B).filter fun e => v.1 ∈ G.ends e) ⊆ (scTbF2 B q).filter fun e => v.1 ∈ G.ends e := by
    intro e he; obtain ⟨h2, hve⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨?_, hve⟩
    rcases sc_int_filter_v_mem B v e (Finset.mem_union_left _ (Finset.mem_union_right _ h2)) hve with hec | ⟨q', hcq', hM⟩
    · have how := sc_comp_owner B c hec
      simp only [scF2_int, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at h2
      rcases h2 with ((((h | ⟨q', h⟩) | ⟨c', h⟩) | ⟨c', h⟩) | h)
      · exact absurd htb ((D.isNSBPath_iff c).mp (how.2.1 h)).2.1
      · have hqq' : q' = q := by
          by_contra hne; have hcq' := (how.2.2.1 q' (Or.inr (Or.inl h))).1
          have h1v : v.1 ∈ P.Vc q'.1.1 ∪ P.Vc q'.1.2 := by
            rcases hcq' with h1 | h1
            · exact Finset.mem_union_left _ (h1 ▸ hv_c)
            · exact Finset.mem_union_right _ (h1 ▸ hv_c)
          have h2v : v.1 ∈ P.Vc q.1.1 ∪ P.Vc q.1.2 := by
            rcases hqc with h1 | h1
            · exact Finset.mem_union_left _ (h1 ▸ hv_c)
            · exact Finset.mem_union_right _ (h1 ▸ hv_c)
          exact Finset.disjoint_left.mp (D.tbDisj q' q hne) h1v h2v
        exact hqq' ▸ h
      · have := (how.2.2.2.1 c' (Or.inr h)).2; rw [hk] at this; exact False.elim this
      · have := (how.2.2.2.2.1 c' (Or.inr (Or.inl h))).2; rw [hk] at this; exact False.elim this
      · have hmk := how.2.2.2.2.2.1 (Or.inr h)
        rcases D.marked_mem c hmk.symm with hbp | hoc
        · have hok' := (D.bpSpec c hbp).1 ▸ P.kind_ok c
          have h3 : (P.Ec c).card = 3 := by
            have hEq : [(D.bpData c hbp).2.1, (D.bpData c hbp).2.2.1, (D.bpData c hbp).2.2.2.1].toFinset = P.Ec c := by
              ext f; simp [hok'.2.2.2.2.2.1 f]
            rw [← hEq, List.toFinset_card_of_nodup hok'.2.2.2.1]; rfl
          rcases hqc with h1 | h1 <;> [rw [h1, hEc1] at h3; rw [h1, hEc2] at h3] <;> simp at h3
        · have := (D.isOddCyc_iff c).mp hoc; rw [hk] at this; exact False.elim this
    · have hqq' : q' = q := by
        by_contra hne
        have h1v : v.1 ∈ P.Vc q'.1.1 ∪ P.Vc q'.1.2 := by
          rcases hcq' with h1 | h1
          · exact Finset.mem_union_left _ (h1 ▸ hv_c)
          · exact Finset.mem_union_right _ (h1 ▸ hv_c)
        have h2v : v.1 ∈ P.Vc q.1.1 ∪ P.Vc q.1.2 := by
          rcases hqc with h1 | h1
          · exact Finset.mem_union_left _ (h1 ▸ hv_c)
          · exact Finset.mem_union_right _ (h1 ▸ hv_c)
        exact Finset.disjoint_left.mp (D.tbDisj q' q hne) h1v h2v
      subst hqq'
      have hpi : e ∈ π := by rcases hM with rfl | rfl; exact (sc_tbM_props D q').1; exact (sc_tbM_props D q').2.1
      have hnotP : e ∉ P.H_plus := fun h => (sc_Hplus_props h).1 hpi
      simp only [scF2_int, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at h2
      rcases h2 with ((((h | ⟨q'', h⟩) | ⟨c', h⟩) | ⟨c', h⟩) | h)
      · exact absurd (by rw [B.F2_nsb_eq] at h; have := (Finset.mem_sdiff.mp h).1; rw [D.E_NSB_eq] at this; exact (Finset.mem_filter.mp this).1) hnotP
      · have hqq'' : q'' = q' := by
          by_contra hne
          have hA : e ∈ ({D.tbM1 q'', D.tbM2 q'', D.tbE12 q'', D.tbE34 q''} : Finset E) := by
            dsimp only [scTbF2] at h; split_ifs at h <;> rw [Finset.mem_singleton.mp h] <;> simp
          have hB : e ∈ ({D.tbM1 q', D.tbM2 q', D.tbE12 q', D.tbE34 q'} : Finset E) := by
            rcases hM with rfl | rfl <;> simp
          exact Finset.disjoint_left.mp (sc_tb_edge_disj D q'' q' hne) hA hB
        exact hqq'' ▸ h
      · exact absurd (sc_Ec_Hplus c' ((sc_twoCyc_sub P c').2.1 h)) hnotP
      · exact absurd (sc_Ec_Hplus c' ((sc_evenCyc_sub B c').2.1 h)) hnotP
      · cases hm : D.markedComp with
        | none => rw [(sc_marked_sub D).2.2 hm |>.2] at h; exact absurd h (Finset.notMem_empty _)
        | some c_m => exact absurd (sc_Ec_Hplus c_m ((sc_marked_sub D).2.1 c_m hm |>.2.1 h)) hnotP
  have h1_le1 : ((scF1_int B).filter fun e => v.1 ∈ G.ends e).card ≤ 1 := by
    refine (Finset.card_le_card h1_sub).trans ((Finset.card_filter_le _ _).trans ?_)
    dsimp only [scTbF1]; split_ifs <;> simp
  have h2_le1 : ((scF2_int B).filter fun e => v.1 ∈ G.ends e).card ≤ 1 := by
    refine (Finset.card_le_card h2_sub).trans ((Finset.card_filter_le _ _).trans ?_)
    dsimp only [scTbF2]; split_ifs <;> simp
  rcases B.deg_twoBad q with ⟨⟨ht1a, ht1b⟩, ⟨ht2a, ht2b⟩, ⟨ht3a, ht3b⟩, ⟨ht4a, ht4b⟩⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndV
  have hv_cases : v.1 = D.tbV1 q ∨ v.1 = D.tbV2 q ∨ v.1 = D.tbV3 q ∨ v.1 = D.tbV4 q := by
    rcases hqc with h1 | h1
    · rw [h1, hVc1, Finset.mem_insert, Finset.mem_singleton] at hv_c
      rcases hv_c with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    · rw [h1, hVc2, Finset.mem_insert, Finset.mem_singleton] at hv_c
      rcases hv_c with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))
  have hdeg12_le2 : G.subDegree (scF1 B) v.1 ≤ 2 ∧ G.subDegree (scF2 B) v.1 ≤ 2 := by
    have hbd1 := Finset.card_le_card h1_sub
    have hbd2 := Finset.card_le_card h2_sub
    dsimp only [scTbF1, scTbF2, scTbSwap] at hbd1 hbd2
    have heq0 : ∀ {a : V} {e : E}, a ∉ G.ends e → (({e} : Finset E).filter fun x => a ∈ G.ends x).card = 0 := fun h => by
      rw [Finset.filter_singleton, ite_eq_right_iff.mpr fun hm => absurd hm h]; rfl
    have h1_m2 : D.tbV1 q ∉ G.ends (D.tbM2 q) := by rw [hm2_e, Sym2.mem_iff]; exact not_or.mpr ⟨hndV.1.1, hndV.1.2.1⟩
    have h1_34 : D.tbV1 q ∉ G.ends (D.tbE34 q) := by rw [he34_e, Sym2.mem_iff]; exact not_or.mpr ⟨hndV.1.2.1, hndV.1.2.2⟩
    have h2_m1 : D.tbV2 q ∉ G.ends (D.tbM1 q) := by rw [hm1_e, Sym2.mem_iff]; exact not_or.mpr ⟨Ne.symm hndV.1.1, hndV.2.1.2⟩
    have h2_34 : D.tbV2 q ∉ G.ends (D.tbE34 q) := by rw [he34_e, Sym2.mem_iff]; exact not_or.mpr ⟨hndV.2.1.1, hndV.2.1.2⟩
    have h3_m1 : D.tbV3 q ∉ G.ends (D.tbM1 q) := by rw [hm1_e, Sym2.mem_iff]; exact not_or.mpr ⟨Ne.symm hndV.1.2.1, hndV.2.2.1⟩
    have h3_12 : D.tbV3 q ∉ G.ends (D.tbE12 q) := by rw [he12_e, Sym2.mem_iff]; exact not_or.mpr ⟨Ne.symm hndV.1.2.1, Ne.symm hndV.2.1.1⟩
    have h4_m2 : D.tbV4 q ∉ G.ends (D.tbM2 q) := by rw [hm2_e, Sym2.mem_iff]; exact not_or.mpr ⟨Ne.symm hndV.2.1.2, Ne.symm hndV.2.2.1⟩
    have h4_12 : D.tbV4 q ∉ G.ends (D.tbE12 q) := by rw [he12_e, Sym2.mem_iff]; exact not_or.mpr ⟨Ne.symm hndV.1.2.2, Ne.symm hndV.2.1.2⟩
    have h_1m2 := heq0 h1_m2; have h_134 := heq0 h1_34
    have h_2m1 := heq0 h2_m1; have h_234 := heq0 h2_34
    have h_3m1 := heq0 h3_m1; have h_312 := heq0 h3_12
    have h_4m2 := heq0 h4_m2; have h_412 := heq0 h4_12
    have h1_0 : ∀ (a : V) (e : E), (({e} : Finset E).filter fun x => a ∈ G.ends x).card ≤ 1 := fun a e =>
      (Finset.card_filter_le _ _).trans (by simp)
    have := h1_0 (D.tbV1 q) (D.tbM1 q); have := h1_0 (D.tbV1 q) (D.tbE12 q)
    have := h1_0 (D.tbV2 q) (D.tbM2 q); have := h1_0 (D.tbV2 q) (D.tbE12 q)
    have := h1_0 (D.tbV3 q) (D.tbM2 q); have := h1_0 (D.tbV3 q) (D.tbE34 q)
    have := h1_0 (D.tbV4 q) (D.tbM1 q); have := h1_0 (D.tbV4 q) (D.tbE34 q)
    cases hb1 : B.tbB1 q <;> cases hb2 : B.tbB2 q <;>
      simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at ht1a ht1b ht2a ht2b ht3a ht3b ht4a ht4b <;>
      (rcases hv_cases with h | h | h | h <;> rw [h] at hdeg1_eq hdeg2_eq hbd1 hbd2 ⊢ <;>
        (simp only [hb1, hb2, ne_eq, Bool.false_eq_true, Bool.true_eq_false, not_true_eq_false, not_false_eq_true,
           decide_false, decide_true, ↓reduceIte] at hbd1 hbd2;
         omega))
  refine ⟨⟨hdeg12_le2.1, hdeg12_le2.2, hdeg3_le2⟩, fun _ => h1_le1, fun _ => h2_le1,
    fun h => by rw [D.UnmarkedOCFin_eq] at h; have h' := (D.isOddCyc_iff c).mp (Finset.mem_filter.mp h).2.1; rw [hk] at h'; exact False.elim h',
    fun hsp => absurd hsp (hnot_spec4_of (by rw [hk]; exact id)),
    fun p hp => by
      have hbp : D.isBadPath c := hp ▸ (D.mem_UnmarkedBP p).1
      have hok' := (D.bpSpec c hbp).1 ▸ P.kind_ok c
      have h3 : (P.Ec c).card = 3 := by
        have hEq : [(D.bpData c hbp).2.1, (D.bpData c hbp).2.2.1, (D.bpData c hbp).2.2.2.1].toFinset = P.Ec c := by
          ext f; simp [hok'.2.2.2.2.2.1 f]
        rw [← hEq, List.toFinset_card_of_nodup hok'.2.2.2.1]; rfl
      rcases hqc with h1 | h1 <;> [rw [h1, hEc1] at h3; rw [h1, hEc2] at h3] <;> simp at h3⟩

private lemma sc_deg_at_v_path_nonTB {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) (v : S) (vs : List V) (es : List E)
    (hk : P.kind (P.compOf v) = .path vs es)
    (hdeg1_eq : G.subDegree (scF1 B) v.1 =
      (B.F₁_cut.filter fun e => v.1 ∈ G.ends e).card + ((scF1_int B).filter fun e => v.1 ∈ G.ends e).card)
    (hdeg2_eq : G.subDegree (scF2 B) v.1 =
      (B.F₂_cut.filter fun e => v.1 ∈ G.ends e).card + ((scF2_int B).filter fun e => v.1 ∈ G.ends e).card)
    (hEc_le2 : ((P.Ec (P.compOf v)).filter fun e => v.1 ∈ G.ends e).card ≤ 2)
    (hdeg3_le2 : G.subDegree (scF3 B) v.1 ≤ 2)
    (hnot_tb_in_Ec : ¬ D.isTwoBad (P.compOf v) →
      ∀ e ∈ scF1_int B ∪ scF2_int B, v.1 ∈ G.ends e → e ∈ P.Ec (P.compOf v))
    (hnot_spec4_of : (¬ match P.kind (P.compOf v) with | .evenCyc _ _ => True | _ => False) → ¬ scIsSpec4 B (P.compOf v))
    (htb : ¬ D.isTwoBad (P.compOf v)) :
    (G.subDegree (scF1 B) v.1 ≤ 2 ∧ G.subDegree (scF2 B) v.1 ≤ 2 ∧ G.subDegree (scF3 B) v.1 ≤ 2) ∧
    (P.sideC (P.compOf v) = true → ((scF1_int B).filter fun e => v.1 ∈ G.ends e).card ≤ 1) ∧
    (P.sideC (P.compOf v) = false → ((scF2_int B).filter fun e => v.1 ∈ G.ends e).card ≤ 1) ∧
    (P.compOf v ∈ D.UnmarkedOCFin → G.subDegree (scF1 B) v.1 = 1 ∧ G.subDegree (scF2 B) v.1 = 1) ∧
    (scIsSpec4 B (P.compOf v) → G.subDegree (scF1 B) v.1 = 1 ∧ G.subDegree (scF2 B) v.1 = 1) ∧
    (∀ p : D.UnmarkedBPFin, P.compOf v = p.1 →
      G.subDegree (scF1 B) v.1 = (B.F₁_cut.filter fun e => v.1 ∈ G.ends e).card ∧
      G.subDegree (scF2 B) v.1 = (B.F₂_cut.filter fun e => v.1 ∈ G.ends e).card) := by
  set c := P.compOf v
  have hv_c : v.1 ∈ P.Vc c := (P.mem_Vc_iff v c).mpr rfl
  by_cases hbp : D.isBadPath c
  · have h1_sub : ((scF1_int B).filter fun e => v.1 ∈ G.ends e) ⊆
        (if some c = D.markedComp then scMarkedF1 D else ∅).filter fun e => v.1 ∈ G.ends e := by
      intro e he; obtain ⟨h1, hve⟩ := Finset.mem_filter.mp he
      have hec := hnot_tb_in_Ec htb e (Finset.mem_union_left _ h1) hve
      have how := sc_comp_owner B c hec
      refine Finset.mem_filter.mpr ⟨?_, hve⟩
      simp only [scF1_int, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at h1
      rcases h1 with ((((h | ⟨q, h⟩) | ⟨c', h⟩) | ⟨c', h⟩) | h)
      · exact absurd hbp ((D.isNSBPath_iff c).mp (how.1 h)).2.2
      · exact absurd (how.2.2.1 q (Or.inl h)).2 htb
      · have := (how.2.2.2.1 c' (Or.inl h)).2; rw [hk] at this; exact False.elim this
      · have := (how.2.2.2.2.1 c' (Or.inl h)).2; rw [hk] at this; exact False.elim this
      · simp only [how.2.2.2.2.2.1 (Or.inl h), ↓reduceIte]; exact h
    have h2_sub : ((scF2_int B).filter fun e => v.1 ∈ G.ends e) ⊆
        (if some c = D.markedComp then scMarkedF2 D else ∅).filter fun e => v.1 ∈ G.ends e := by
      intro e he; obtain ⟨h2, hve⟩ := Finset.mem_filter.mp he
      have hec := hnot_tb_in_Ec htb e (Finset.mem_union_right _ h2) hve
      have how := sc_comp_owner B c hec
      refine Finset.mem_filter.mpr ⟨?_, hve⟩
      simp only [scF2_int, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at h2
      rcases h2 with ((((h | ⟨q, h⟩) | ⟨c', h⟩) | ⟨c', h⟩) | h)
      · exact absurd hbp ((D.isNSBPath_iff c).mp (how.2.1 h)).2.2
      · exact absurd (how.2.2.1 q (Or.inr (Or.inl h))).2 htb
      · have := (how.2.2.2.1 c' (Or.inr h)).2; rw [hk] at this; exact False.elim this
      · have := (how.2.2.2.2.1 c' (Or.inr (Or.inl h))).2; rw [hk] at this; exact False.elim this
      · simp only [how.2.2.2.2.2.1 (Or.inr h), ↓reduceIte]; exact h
    by_cases hmk : some c = D.markedComp
    · set d := D.bpData c hbp
      have hbp_k := (D.bpSpec c hbp).1
      have hok' := hbp_k ▸ P.kind_ok c
      have hndV := hok'.2.2.1
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndV
      have he12_e : G.ends d.2.1 = s(d.1.1, d.1.2.1) := hok'.2.2.2.2.2.2 0 (by simp) (by simp) (by simp)
      have he23_e : G.ends d.2.2.1 = s(d.1.2.1, d.1.2.2.1) := hok'.2.2.2.2.2.2 1 (by simp) (by simp) (by simp)
      have he34_e : G.ends d.2.2.2.1 = s(d.1.2.2.1, d.1.2.2.2) := hok'.2.2.2.2.2.2 2 (by simp) (by simp) (by simp)
      have h1_eq : (if some c = D.markedComp then scMarkedF1 D else ∅) =
          if P.sideC c then {d.2.2.1} else {d.2.1, d.2.2.2.1} := by
        simp only [hmk, ↓reduceIte]; dsimp only [scMarkedF1]; rw [← hmk]; dsimp only; rw [hbp_k]
      have h2_eq : (if some c = D.markedComp then scMarkedF2 D else ∅) =
          if P.sideC c then {d.2.1, d.2.2.2.1} else {d.2.2.1} := by
        simp only [hmk, ↓reduceIte]; dsimp only [scMarkedF2]; rw [← hmk]; dsimp only; rw [hbp_k]
      have hbd1 := Finset.card_le_card h1_sub; rw [h1_eq] at hbd1
      have hbd2 := Finset.card_le_card h2_sub; rw [h2_eq] at hbd2
      rcases B.deg_markedBP c hbp hmk with ⟨⟨hm1a, hm1b⟩, ⟨hm2a, hm2b⟩, ⟨hm3a, hm3b⟩, ⟨hm4a, hm4b⟩⟩
      have hv_mem : v.1 = d.1.1 ∨ v.1 = d.1.2.1 ∨ v.1 = d.1.2.2.1 ∨ v.1 = d.1.2.2.2 := by
        have h := (hok'.2.2.2.2.1 v.1).mp hv_c; simp at h; exact h
      have hdeg12_le2 : G.subDegree (scF1 B) v.1 ≤ 2 ∧ G.subDegree (scF2 B) v.1 ≤ 2 := by
        dsimp only [d] at hbd1 hbd2 he12_e he23_e he34_e hv_mem
        have h0_s : ∀ {a : V} {e : E}, a ∉ G.ends e → (({e} : Finset E).filter fun x => a ∈ G.ends x).card = 0 := fun h => by
          rw [Finset.filter_singleton, ite_eq_right_iff.mpr fun hm => absurd hm h]; rfl
        have h1_s : ∀ (a : V) (e : E), (({e} : Finset E).filter fun x => a ∈ G.ends x).card ≤ 1 := fun a e =>
          (Finset.card_filter_le _ _).trans (by simp)
        have h1_p : ∀ {a : V} {e₁ e₂ : E}, (a ∉ G.ends e₁ ∨ a ∉ G.ends e₂) →
            (({e₁, e₂} : Finset E).filter fun x => a ∈ G.ends x).card ≤ 1 := fun {a e₁ e₂} h => by
          rw [Finset.filter_insert, Finset.filter_singleton]
          rcases h with h1 | h2
          · rw [ite_eq_right_iff.mpr fun hm => absurd hm h1]; split_ifs <;> simp
          · rw [ite_eq_right_iff.mpr fun hm => absurd hm h2]; split_ifs <;> simp
        have hv1_23 : (D.bpData c hbp).1.1 ∉ G.ends (D.bpData c hbp).2.2.1 := by
          rw [he23_e, Sym2.mem_iff]; exact not_or.mpr ⟨hndV.1.1, hndV.1.2.1⟩
        have hv1_34 : (D.bpData c hbp).1.1 ∉ G.ends (D.bpData c hbp).2.2.2.1 := by
          rw [he34_e, Sym2.mem_iff]; exact not_or.mpr ⟨hndV.1.2.1, hndV.1.2.2⟩
        have hv2_34 : (D.bpData c hbp).1.2.1 ∉ G.ends (D.bpData c hbp).2.2.2.1 := by
          rw [he34_e, Sym2.mem_iff]; exact not_or.mpr ⟨hndV.2.1.1, hndV.2.1.2⟩
        have hv3_12 : (D.bpData c hbp).1.2.2.1 ∉ G.ends (D.bpData c hbp).2.1 := by
          rw [he12_e, Sym2.mem_iff]; exact not_or.mpr ⟨Ne.symm hndV.1.2.1, Ne.symm hndV.2.1.1⟩
        have hv4_23 : (D.bpData c hbp).1.2.2.2 ∉ G.ends (D.bpData c hbp).2.2.1 := by
          rw [he23_e, Sym2.mem_iff]; exact not_or.mpr ⟨Ne.symm hndV.2.1.2, Ne.symm hndV.2.2.1⟩
        have hv4_12 : (D.bpData c hbp).1.2.2.2 ∉ G.ends (D.bpData c hbp).2.1 := by
          rw [he12_e, Sym2.mem_iff]; exact not_or.mpr ⟨Ne.symm hndV.1.2.2, Ne.symm hndV.2.1.2⟩
        have := h0_s hv1_23; have := h0_s hv4_23
        have := h1_s (D.bpData c hbp).1.2.1 (D.bpData c hbp).2.2.1
        have := h1_s (D.bpData c hbp).1.2.2.1 (D.bpData c hbp).2.2.1
        have := h1_p (e₁ := (D.bpData c hbp).2.1) (e₂ := (D.bpData c hbp).2.2.2.1) (Or.inr hv1_34)
        have := h1_p (e₁ := (D.bpData c hbp).2.1) (e₂ := (D.bpData c hbp).2.2.2.1) (Or.inr hv2_34)
        have := h1_p (e₁ := (D.bpData c hbp).2.1) (e₂ := (D.bpData c hbp).2.2.2.1) (Or.inl hv3_12)
        have := h1_p (e₁ := (D.bpData c hbp).2.1) (e₂ := (D.bpData c hbp).2.2.2.1) (Or.inl hv4_12)
        cases hs : P.sideC c <;>
          simp only [hs, Bool.false_eq_true, ↓reduceIte] at hbd1 hbd2 hm1a hm1b hm2a hm2b hm3a hm3b hm4a hm4b <;>
          (rcases hv_mem with h | h | h | h <;> rw [h] at hdeg1_eq hdeg2_eq hbd1 hbd2 ⊢ <;> omega)
      refine ⟨⟨hdeg12_le2.1, hdeg12_le2.2, hdeg3_le2⟩,
        fun hs => by simp only [hs, ↓reduceIte] at hbd1; exact hbd1.trans ((Finset.card_filter_le _ _).trans (by simp)),
        fun hs => by simp only [hs, Bool.false_eq_true, ↓reduceIte] at hbd2; exact hbd2.trans ((Finset.card_filter_le _ _).trans (by simp)),
        fun h => by rw [D.UnmarkedOCFin_eq] at h; have h' := (D.isOddCyc_iff c).mp (Finset.mem_filter.mp h).2.1; rw [hk] at h'; exact False.elim h',
        fun hsp => absurd hsp (hnot_spec4_of (by rw [hk]; exact id)),
        fun p hp => absurd (hp ▸ hmk) (D.mem_UnmarkedBP p).2⟩
    · have h10 : ((scF1_int B).filter fun e => v.1 ∈ G.ends e).card = 0 :=
        Nat.le_zero.mp ((Finset.card_le_card h1_sub).trans (by simp [hmk]))
      have h20 : ((scF2_int B).filter fun e => v.1 ∈ G.ends e).card = 0 :=
        Nat.le_zero.mp ((Finset.card_le_card h2_sub).trans (by simp [hmk]))
      let p₀ : D.UnmarkedBPFin := ⟨c, by rw [D.UnmarkedBPFin_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbp, hmk⟩⟩
      rcases B.deg_unmarkedBP p₀ with ⟨⟨hu1a, hu1b⟩, ⟨hu2a, hu2b⟩, ⟨hu3a, hu3b⟩, ⟨hu4a, hu4b⟩⟩
      have hok' := (D.bpSpec c hbp).1 ▸ P.kind_ok c
      have hv_mem : v.1 = (D.bpData c hbp).1.1 ∨ v.1 = (D.bpData c hbp).1.2.1 ∨
          v.1 = (D.bpData c hbp).1.2.2.1 ∨ v.1 = (D.bpData c hbp).1.2.2.2 := by
        have h := (hok'.2.2.2.2.1 v.1).mp hv_c; simp at h; exact h
      have hcut_le2 : (B.F₁_cut.filter fun e => v.1 ∈ G.ends e).card ≤ 2 ∧
          (B.F₂_cut.filter fun e => v.1 ∈ G.ends e).card ≤ 2 := by
        cases hb : B.bpB p₀ <;>
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hu1a hu1b hu4a hu4b <;>
          (dsimp only [p₀] at hu1a hu1b hu2a hu2b hu3a hu3b hu4a hu4b) <;>
          (rcases hv_mem with h | h | h | h <;> rw [h] <;> omega)
      refine ⟨⟨by omega, by omega, hdeg3_le2⟩, fun _ => by omega, fun _ => by omega,
        fun h => by rw [D.UnmarkedOCFin_eq] at h; have h' := (D.isOddCyc_iff c).mp (Finset.mem_filter.mp h).2.1; rw [hk] at h'; exact False.elim h',
        fun hsp => absurd hsp (hnot_spec4_of (by rw [hk]; exact id)),
        fun _ _ => by omega⟩
  · -- Not-so-bad path!
    have hnsb : D.isNSBPath c := (D.isNSBPath_iff c).mpr ⟨by rw [hk]; trivial, htb, hbp⟩
    have h1_sub : ((scF1_int B).filter fun e => v.1 ∈ G.ends e) ⊆ B.F₁_nsb.filter fun e => v.1 ∈ G.ends e := by
      intro e he; obtain ⟨h1, hve⟩ := Finset.mem_filter.mp he
      have hec := hnot_tb_in_Ec htb e (Finset.mem_union_left _ h1) hve
      have how := sc_comp_owner B c hec
      refine Finset.mem_filter.mpr ⟨?_, hve⟩
      simp only [scF1_int, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at h1
      rcases h1 with ((((h | ⟨q, h⟩) | ⟨c', h⟩) | ⟨c', h⟩) | h)
      · exact h
      · exact absurd (how.2.2.1 q (Or.inl h)).2 htb
      · have := (how.2.2.2.1 c' (Or.inl h)).2; rw [hk] at this; exact False.elim this
      · have := (how.2.2.2.2.1 c' (Or.inl h)).2; rw [hk] at this; exact False.elim this
      · have hmk := how.2.2.2.2.2.1 (Or.inl h)
        rcases D.marked_mem c hmk.symm with h' | h'
        · exact absurd h' hbp
        · have := (D.isOddCyc_iff c).mp h'; rw [hk] at this; exact False.elim this
    have h2_sub : ((scF2_int B).filter fun e => v.1 ∈ G.ends e) ⊆ B.F₂_nsb.filter fun e => v.1 ∈ G.ends e := by
      intro e he; obtain ⟨h2, hve⟩ := Finset.mem_filter.mp he
      have hec := hnot_tb_in_Ec htb e (Finset.mem_union_right _ h2) hve
      have how := sc_comp_owner B c hec
      refine Finset.mem_filter.mpr ⟨?_, hve⟩
      simp only [scF2_int, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at h2
      rcases h2 with ((((h | ⟨q, h⟩) | ⟨c', h⟩) | ⟨c', h⟩) | h)
      · exact h
      · exact absurd (how.2.2.1 q (Or.inr (Or.inl h))).2 htb
      · have := (how.2.2.2.1 c' (Or.inr h)).2; rw [hk] at this; exact False.elim this
      · have := (how.2.2.2.2.1 c' (Or.inr (Or.inl h))).2; rw [hk] at this; exact False.elim this
      · have hmk := how.2.2.2.2.2.1 (Or.inr h)
        rcases D.marked_mem c hmk.symm with h' | h'
        · exact absurd h' hbp
        · have := (D.isOddCyc_iff c).mp h'; rw [hk] at this; exact False.elim this
    have hbd1 := Finset.card_le_card h1_sub
    have hbd2 := Finset.card_le_card h2_sub
    have hdn := B.deg_nsb v hnsb
    have hnsb_le1 : (B.F₁_nsb.filter fun e => v.1 ∈ G.ends e).card ≤ 1 ∧
        (B.F₂_nsb.filter fun e => v.1 ∈ G.ends e).card ≤ 1 := by
      by_cases hvM : v.1 ∈ D.MidNSB
      · have hm := B.mid_bal v.1 hvM; omega
      · have hNSB_eq : (D.E_NSB.filter fun e => v.1 ∈ G.ends e).card = ((P.Ec c).filter fun e => v.1 ∈ G.ends e).card := by
          congr 1; ext e; simp only [Finset.mem_filter, D.E_NSB_eq]
          constructor
          · rintro ⟨⟨heP, _, _, _⟩, hv⟩; exact ⟨(P.Ec_mem_iff e heP c).mpr ⟨v.1, hv, hv_c⟩, hv⟩
          · rintro ⟨hec, hv⟩; exact ⟨⟨sc_Ec_Hplus c hec, c, hnsb, hec⟩, hv⟩
        have hne2 : (D.E_NSB.filter fun e => v.1 ∈ G.ends e).card ≠ 2 := fun h2 =>
          hvM (by rw [D.MidNSB_eq]; exact Finset.mem_filter.mpr ⟨v.2, h2⟩)
        have hle1 : (D.E_NSB.filter fun e => v.1 ∈ G.ends e).card ≤ 1 := by omega
        have h1 : (B.F₁_nsb.filter fun e => v.1 ∈ G.ends e).card ≤ (D.E_NSB.filter fun e => v.1 ∈ G.ends e).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ B.F1_nsb_sub)
        have h2 : (B.F₂_nsb.filter fun e => v.1 ∈ G.ends e).card ≤ (D.E_NSB.filter fun e => v.1 ∈ G.ends e).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (by rw [B.F2_nsb_eq]; exact Finset.sdiff_subset))
        omega
    have hdeg12_le2 : G.subDegree (scF1 B) v.1 ≤ 2 ∧ G.subDegree (scF2 B) v.1 ≤ 2 := by
      by_cases hvM : v.1 ∈ D.MidNSB
      · simp only [hvM, ↓reduceIte] at hdn
        have hm := B.mid_bal v.1 hvM; omega
      · simp only [hvM, ↓reduceIte] at hdn; omega
    refine ⟨⟨hdeg12_le2.1, hdeg12_le2.2, hdeg3_le2⟩, fun _ => by omega, fun _ => by omega,
      fun h => by rw [D.UnmarkedOCFin_eq] at h; have h' := (D.isOddCyc_iff c).mp (Finset.mem_filter.mp h).2.1; rw [hk] at h'; exact False.elim h',
      fun hsp => absurd hsp (hnot_spec4_of (by rw [hk]; exact id)),
      fun p hp => absurd (hp ▸ (D.mem_UnmarkedBP p).1) hbp⟩

-- Unified degree & internal-degree-1 theorem for every `v : S`!
private lemma sc_deg_at_v {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) (v : S) :
    (G.subDegree (scF1 B) v.1 ≤ 2 ∧ G.subDegree (scF2 B) v.1 ≤ 2 ∧ G.subDegree (scF3 B) v.1 ≤ 2) ∧
    (P.sideC (P.compOf v) = true → ((scF1_int B).filter fun e => v.1 ∈ G.ends e).card ≤ 1) ∧
    (P.sideC (P.compOf v) = false → ((scF2_int B).filter fun e => v.1 ∈ G.ends e).card ≤ 1) ∧
    (P.compOf v ∈ D.UnmarkedOCFin → G.subDegree (scF1 B) v.1 = 1 ∧ G.subDegree (scF2 B) v.1 = 1) ∧
    (scIsSpec4 B (P.compOf v) → G.subDegree (scF1 B) v.1 = 1 ∧ G.subDegree (scF2 B) v.1 = 1) ∧
    (∀ p : D.UnmarkedBPFin, P.compOf v = p.1 →
      G.subDegree (scF1 B) v.1 = (B.F₁_cut.filter fun e => v.1 ∈ G.ends e).card ∧
      G.subDegree (scF2 B) v.1 = (B.F₂_cut.filter fun e => v.1 ∈ G.ends e).card) := by
  set c := P.compOf v
  have hv_c : v.1 ∈ P.Vc c := (P.mem_Vc_iff v c).mpr rfl
  have hio := sc_int_in_Hplus_or_out B
  have hsw := sc_swap_props B
  -- Split `subDegree (scF1 B) v.1` into `F₁_cut` + `scF1_int` (and same for `scF2 B`):
  have hd_cut1 : Disjoint B.F₁_cut (scF1_int B) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have hm := sc_Hminus_props (B.F1_cut_sub h1)
    rcases hio.1 e h2 with hP | hO
    · exact (sc_Hplus_props hP).2.1 hm.2.1
    · exact hsw.2.2.1 e hO hm.2.1
  have hd_cut2 : Disjoint B.F₂_cut (scF2_int B) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have h1' : e ∈ P.H_minus := by rw [B.F2_cut_eq] at h1; exact (Finset.mem_sdiff.mp h1).1
    have hm := sc_Hminus_props h1'
    rcases hio.2.1 e h2 with hP | hO
    · exact (sc_Hplus_props hP).2.1 hm.2.1
    · exact hsw.2.2.1 e hO hm.2.1
  have hdeg1_eq : G.subDegree (scF1 B) v.1 =
      (B.F₁_cut.filter fun e => v.1 ∈ G.ends e).card + ((scF1_int B).filter fun e => v.1 ∈ G.ends e).card := by
    rw [scF1, G.subDegree_union_of_disjoint hd_cut1, G.subDegree_eq_card_filter, G.subDegree_eq_card_filter]
  have hdeg2_eq : G.subDegree (scF2 B) v.1 =
      (B.F₂_cut.filter fun e => v.1 ∈ G.ends e).card + ((scF2_int B).filter fun e => v.1 ∈ G.ends e).card := by
    rw [scF2, G.subDegree_union_of_disjoint hd_cut2, G.subDegree_eq_card_filter, G.subDegree_eq_card_filter]
  have hdeg3_eq : G.subDegree (scF3 B) v.1 = ((scF3 B).filter fun e => v.1 ∈ G.ends e).card :=
    G.subDegree_eq_card_filter _ _
  -- Helper: `scF3 B` incident to `v` is always a subset of `(P.Ec c).filter (v.1 ∈ G.ends ·)`, hence card ≤ 2!
  have hF3_sub_Ec : ((scF3 B).filter fun e => v.1 ∈ G.ends e) ⊆ (P.Ec c).filter fun e => v.1 ∈ G.ends e := by
    intro e he; obtain ⟨h3, hve⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨(P.Ec_mem_iff e (hio.2.2.1 e h3) c).mpr ⟨v.1, hve, hv_c⟩, hve⟩
  have hEc_le2 : ((P.Ec c).filter fun e => v.1 ∈ G.ends e).card ≤ 2 := by
    have hok := P.kind_ok c
    cases hk : P.kind c with
    | iso w =>
      have hd := lifted_comp_deg G (hk ▸ hok)
      have hvw : v.1 = w := Finset.mem_singleton.mp ((hk ▸ hok).1 ▸ hv_c)
      rw [hvw, hd]; omega
    | twoCyc _ _ _ _ => have hd := lifted_comp_deg G (hk ▸ hok); rw [hd v.1 hv_c]
    | evenCyc _ _ => have hd := lifted_comp_deg G (hk ▸ hok); rw [hd v.1 hv_c]
    | oddCyc _ _ => have hd := lifted_comp_deg G (hk ▸ hok); rw [hd v.1 hv_c]
    | path vs es =>
      have hok' := hk ▸ hok
      obtain ⟨i, hi, hv_eq⟩ := List.mem_iff_getElem.mp ((hok'.2.2.2.2.1 v.1).mp hv_c)
      rw [← hv_eq, lifted_comp_deg G hok' i hi]; split_ifs <;> omega
  have hdeg3_le2 : G.subDegree (scF3 B) v.1 ≤ 2 := by
    rw [hdeg3_eq]; exact (Finset.card_le_card hF3_sub_Ec).trans hEc_le2
  -- Helper: when `¬ D.isTwoBad c`, every `e ∈ scF1_int B` or `scF2_int B` at `v` lies in `P.Ec c`!
  have hnot_tb_in_Ec : ¬ D.isTwoBad c →
      ∀ e ∈ scF1_int B ∪ scF2_int B, v.1 ∈ G.ends e → e ∈ P.Ec c := by
    intro hntb e he hve
    rcases sc_int_filter_v_mem B v e (Finset.mem_union_left _ he) hve with hEc | ⟨q, hcq, _⟩
    · exact hEc
    · exact absurd ((D.tbCover c).mpr ⟨q, hcq⟩) hntb
  -- Helper: when `e ∈ P.Ec c` and `e ∉ scF1_int B`, etc., we compute exact `((scF1_int B).filter ...).card` and `((scF2_int B).filter ...).card` by cases on `P.kind c`!
  have hnot_spec4_of : ∀ (h : ¬ match P.kind c with | .evenCyc _ _ => True | _ => False), ¬ scIsSpec4 B c := by
    intro h hs; dsimp only [scIsSpec4] at hs
    cases hk : P.kind c <;> rw [hk] at h hs <;> first | exact False.elim hs | exact h trivial
  -- Now case-split on `P.kind c`!
  cases hk : P.kind c with
  | iso w =>
    have hok := hk ▸ P.kind_ok c
    have hntb : ¬ D.isTwoBad c := fun h => by
      obtain ⟨c', hc'⟩ := (D.isTwoBad_iff c).mp h; have hb := ((D.PairsWith_iff c c').mp hc').2.2; rw [hk] at hb; exact hb
    have h1_zero : ((scF1_int B).filter fun e => v.1 ∈ G.ends e).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro e he
      have hEc := hnot_tb_in_Ec hntb e (Finset.mem_union_left _ (Finset.mem_filter.mp he).1) (Finset.mem_filter.mp he).2
      rw [hok.2] at hEc; exact Finset.notMem_empty _ hEc
    have h2_zero : ((scF2_int B).filter fun e => v.1 ∈ G.ends e).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro e he
      have hEc := hnot_tb_in_Ec hntb e (Finset.mem_union_right _ (Finset.mem_filter.mp he).1) (Finset.mem_filter.mp he).2
      rw [hok.2] at hEc; exact Finset.notMem_empty _ hEc
    have hc2 := B.deg_iso v (by rw [hk]; trivial)
    refine ⟨⟨by omega, by omega, hdeg3_le2⟩, fun _ => by omega, fun _ => by omega,
      fun h => by rw [D.UnmarkedOCFin_eq] at h; have h' := (D.isOddCyc_iff c).mp (Finset.mem_filter.mp h).2.1; rw [hk] at h'; exact False.elim h',
      fun h => absurd h (hnot_spec4_of (by rw [hk]; exact id)),
      fun p hp => by have h' := (D.isBadPath_iff c).mp (hp ▸ (D.mem_UnmarkedBP p).1); rw [hk] at h'; exact False.elim h'⟩
  | twoCyc u w e₁ e₂ =>
    have hok := hk ▸ P.kind_ok c
    have hntb : ¬ D.isTwoBad c := fun h => by
      obtain ⟨c', hc'⟩ := (D.isTwoBad_iff c).mp h; have hb := ((D.PairsWith_iff c c').mp hc').2.2; rw [hk] at hb; exact hb
    have h1_sub : ((scF1_int B).filter fun e => v.1 ∈ G.ends e) ⊆ {e₁} := by
      intro e he; obtain ⟨h1, hve⟩ := Finset.mem_filter.mp he
      have hec := hnot_tb_in_Ec hntb e (Finset.mem_union_left _ h1) hve
      have how := sc_comp_owner B c hec
      simp only [scF1_int, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at h1
      rcases h1 with ((((h | ⟨q, h⟩) | ⟨c', h⟩) | ⟨c', h⟩) | h)
      · have := ((D.isNSBPath_iff c).mp (how.1 h)).1; rw [hk] at this; exact False.elim this
      · exact absurd (how.2.2.1 q (Or.inl h)).2 hntb
      · have hc' : c' = c := (how.2.2.2.1 c' (Or.inl h)).1; subst hc'
        dsimp only [scTwoCycF1] at h; rw [hk] at h; exact h
      · have := (how.2.2.2.2.1 c' (Or.inl h)).2; rw [hk] at this; exact False.elim this
      · have hmk := how.2.2.2.2.2.1 (Or.inl h)
        rcases D.marked_mem c hmk.symm with h' | h'
        · have := (D.isBadPath_iff c).mp h'; rw [hk] at this; exact False.elim this
        · have := (D.isOddCyc_iff c).mp h'; rw [hk] at this; exact False.elim this
    have h2_sub : ((scF2_int B).filter fun e => v.1 ∈ G.ends e) ⊆ {e₂} := by
      intro e he; obtain ⟨h2, hve⟩ := Finset.mem_filter.mp he
      have hec := hnot_tb_in_Ec hntb e (Finset.mem_union_right _ h2) hve
      have how := sc_comp_owner B c hec
      simp only [scF2_int, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at h2
      rcases h2 with ((((h | ⟨q, h⟩) | ⟨c', h⟩) | ⟨c', h⟩) | h)
      · have := ((D.isNSBPath_iff c).mp (how.2.1 h)).1; rw [hk] at this; exact False.elim this
      · exact absurd (how.2.2.1 q (Or.inr (Or.inl h))).2 hntb
      · have hc' : c' = c := (how.2.2.2.1 c' (Or.inr h)).1; subst hc'
        dsimp only [scTwoCycF2] at h; rw [hk] at h; exact h
      · have := (how.2.2.2.2.1 c' (Or.inr (Or.inl h))).2; rw [hk] at this; exact False.elim this
      · have hmk := how.2.2.2.2.2.1 (Or.inr h)
        rcases D.marked_mem c hmk.symm with h' | h'
        · have := (D.isBadPath_iff c).mp h'; rw [hk] at this; exact False.elim this
        · have := (D.isOddCyc_iff c).mp h'; rw [hk] at this; exact False.elim this
    have h1_le1 : ((scF1_int B).filter fun e => v.1 ∈ G.ends e).card ≤ 1 :=
      (Finset.card_le_card h1_sub).trans (by simp)
    have h2_le1 : ((scF2_int B).filter fun e => v.1 ∈ G.ends e).card ≤ 1 :=
      (Finset.card_le_card h2_sub).trans (by simp)
    have hc1 := B.deg_twoCyc v (by rw [hk]; trivial)
    refine ⟨⟨by omega, by omega, hdeg3_le2⟩, fun _ => h1_le1, fun _ => h2_le1,
      fun h => by rw [D.UnmarkedOCFin_eq] at h; have h' := (D.isOddCyc_iff c).mp (Finset.mem_filter.mp h).2.1; rw [hk] at h'; exact False.elim h',
      fun h => absurd h (hnot_spec4_of (by rw [hk]; exact id)),
      fun p hp => by have h' := (D.isBadPath_iff c).mp (hp ▸ (D.mem_UnmarkedBP p).1); rw [hk] at h'; exact False.elim h'⟩
  | evenCyc vs es =>
    have hok := hk ▸ P.kind_ok c
    have hntb : ¬ D.isTwoBad c := fun h => by
      obtain ⟨c', hc'⟩ := (D.isTwoBad_iff c).mp h; have hb := ((D.PairsWith_iff c c').mp hc').2.2; rw [hk] at hb; exact hb
    have h1_sub : ((scF1_int B).filter fun e => v.1 ∈ G.ends e) ⊆ (scEvenCycF1 B c).filter fun e => v.1 ∈ G.ends e := by
      intro e he; obtain ⟨h1, hve⟩ := Finset.mem_filter.mp he
      have hec := hnot_tb_in_Ec hntb e (Finset.mem_union_left _ h1) hve
      have how := sc_comp_owner B c hec
      refine Finset.mem_filter.mpr ⟨?_, hve⟩
      simp only [scF1_int, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at h1
      rcases h1 with ((((h | ⟨q, h⟩) | ⟨c', h⟩) | ⟨c', h⟩) | h)
      · have := ((D.isNSBPath_iff c).mp (how.1 h)).1; rw [hk] at this; exact False.elim this
      · exact absurd (how.2.2.1 q (Or.inl h)).2 hntb
      · have := (how.2.2.2.1 c' (Or.inl h)).2; rw [hk] at this; exact False.elim this
      · exact (how.2.2.2.2.1 c' (Or.inl h)).1 ▸ h
      · have hmk := how.2.2.2.2.2.1 (Or.inl h)
        rcases D.marked_mem c hmk.symm with h' | h'
        · have := (D.isBadPath_iff c).mp h'; rw [hk] at this; exact False.elim this
        · have := (D.isOddCyc_iff c).mp h'; rw [hk] at this; exact False.elim this
    have h2_sub : ((scF2_int B).filter fun e => v.1 ∈ G.ends e) ⊆ (scEvenCycF2 B c).filter fun e => v.1 ∈ G.ends e := by
      intro e he; obtain ⟨h2, hve⟩ := Finset.mem_filter.mp he
      have hec := hnot_tb_in_Ec hntb e (Finset.mem_union_right _ h2) hve
      have how := sc_comp_owner B c hec
      refine Finset.mem_filter.mpr ⟨?_, hve⟩
      simp only [scF2_int, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at h2
      rcases h2 with ((((h | ⟨q, h⟩) | ⟨c', h⟩) | ⟨c', h⟩) | h)
      · have := ((D.isNSBPath_iff c).mp (how.2.1 h)).1; rw [hk] at this; exact False.elim this
      · exact absurd (how.2.2.1 q (Or.inr (Or.inl h))).2 hntb
      · have := (how.2.2.2.1 c' (Or.inr h)).2; rw [hk] at this; exact False.elim this
      · exact (how.2.2.2.2.1 c' (Or.inr (Or.inl h))).1 ▸ h
      · have hmk := how.2.2.2.2.2.1 (Or.inr h)
        rcases D.marked_mem c hmk.symm with h' | h'
        · have := (D.isBadPath_iff c).mp h'; rw [hk] at this; exact False.elim this
        · have := (D.isOddCyc_iff c).mp h'; rw [hk] at this; exact False.elim this
    have hc1 := B.deg_evenCyc v (by rw [hk]; trivial)
    have heo := evenCyc_even_odd_deg G hok v.1 hv_c
    have h1_le1 : ((scF1_int B).filter fun e => v.1 ∈ G.ends e).card ≤ 1 := by
      refine (Finset.card_le_card h1_sub).trans ?_
      dsimp only [scEvenCycF1]; rw [hk]; split_ifs; simp; exact heo.1.le
    have h2_le1 : ((scF2_int B).filter fun e => v.1 ∈ G.ends e).card ≤ 1 := by
      refine (Finset.card_le_card h2_sub).trans ?_
      dsimp only [scEvenCycF2]; rw [hk]; split_ifs; simp; exact heo.2.le
    refine ⟨⟨by omega, by omega, hdeg3_le2⟩, fun _ => h1_le1, fun _ => h2_le1,
      fun h => by rw [D.UnmarkedOCFin_eq] at h; have h' := (D.isOddCyc_iff c).mp (Finset.mem_filter.mp h).2.1; rw [hk] at h'; exact False.elim h',
      fun hsp => by
        have h10 : ((scF1_int B).filter fun e => v.1 ∈ G.ends e).card = 0 :=
          Nat.le_zero.mp ((Finset.card_le_card h1_sub).trans (by dsimp only [scEvenCycF1]; rw [hk]; simp [hsp]))
        have h20 : ((scF2_int B).filter fun e => v.1 ∈ G.ends e).card = 0 :=
          Nat.le_zero.mp ((Finset.card_le_card h2_sub).trans (by dsimp only [scEvenCycF2]; rw [hk]; simp [hsp]))
        omega,
      fun p hp => by have h' := (D.isBadPath_iff c).mp (hp ▸ (D.mem_UnmarkedBP p).1); rw [hk] at h'; exact False.elim h'⟩
  | oddCyc vs es =>
    have hok := hk ▸ P.kind_ok c
    have hntb : ¬ D.isTwoBad c := fun h => by
      obtain ⟨c', hc'⟩ := (D.isTwoBad_iff c).mp h; have hb := ((D.PairsWith_iff c c').mp hc').2.2; rw [hk] at hb; exact hb
    have hoc : D.isOddCyc c := (D.isOddCyc_iff c).mpr (by rw [hk]; trivial)
    have h1_sub : ((scF1_int B).filter fun e => v.1 ∈ G.ends e) ⊆
        (if some c = D.markedComp then scMarkedF1 D else ∅).filter fun e => v.1 ∈ G.ends e := by
      intro e he; obtain ⟨h1, hve⟩ := Finset.mem_filter.mp he
      have hec := hnot_tb_in_Ec hntb e (Finset.mem_union_left _ h1) hve
      have how := sc_comp_owner B c hec
      refine Finset.mem_filter.mpr ⟨?_, hve⟩
      simp only [scF1_int, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at h1
      rcases h1 with ((((h | ⟨q, h⟩) | ⟨c', h⟩) | ⟨c', h⟩) | h)
      · have := ((D.isNSBPath_iff c).mp (how.1 h)).1; rw [hk] at this; exact False.elim this
      · exact absurd (how.2.2.1 q (Or.inl h)).2 hntb
      · have := (how.2.2.2.1 c' (Or.inl h)).2; rw [hk] at this; exact False.elim this
      · have := (how.2.2.2.2.1 c' (Or.inl h)).2; rw [hk] at this; exact False.elim this
      · simp only [how.2.2.2.2.2.1 (Or.inl h), ↓reduceIte]; exact h
    have h2_sub : ((scF2_int B).filter fun e => v.1 ∈ G.ends e) ⊆
        (if some c = D.markedComp then scMarkedF2 D else ∅).filter fun e => v.1 ∈ G.ends e := by
      intro e he; obtain ⟨h2, hve⟩ := Finset.mem_filter.mp he
      have hec := hnot_tb_in_Ec hntb e (Finset.mem_union_right _ h2) hve
      have how := sc_comp_owner B c hec
      refine Finset.mem_filter.mpr ⟨?_, hve⟩
      simp only [scF2_int, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at h2
      rcases h2 with ((((h | ⟨q, h⟩) | ⟨c', h⟩) | ⟨c', h⟩) | h)
      · have := ((D.isNSBPath_iff c).mp (how.2.1 h)).1; rw [hk] at this; exact False.elim this
      · exact absurd (how.2.2.1 q (Or.inr (Or.inl h))).2 hntb
      · have := (how.2.2.2.1 c' (Or.inr h)).2; rw [hk] at this; exact False.elim this
      · have := (how.2.2.2.2.1 c' (Or.inr (Or.inl h))).2; rw [hk] at this; exact False.elim this
      · simp only [how.2.2.2.2.2.1 (Or.inr h), ↓reduceIte]; exact h
    by_cases hmk : some c = D.markedComp
    · have hmc := B.deg_markedOC v hoc hmk
      have hvs_eq : (D.ocData c hoc).1 = vs ∧ (D.ocData c hoc).2 = es := by
        have h := (D.ocSpec c hoc).symm.trans hk; injection h with h1 h2; exact ⟨h1, h2⟩
      obtain ⟨i, hi, hv_eq⟩ := List.mem_iff_getElem.mp ((hok.2.2.2.2.2.1 v.1).mp hv_c)
      have heo := oddCyc_even_odd_deg G hok i hi; rw [hv_eq] at heo
      have h1_eq : (if some c = D.markedComp then scMarkedF1 D else ∅) =
          if P.sideC c then oddIdxSet es else evenIdxSet es := by
        simp only [hmk, ↓reduceIte]; dsimp only [scMarkedF1]; rw [← hmk]; dsimp only; rw [hk]
      have h2_eq : (if some c = D.markedComp then scMarkedF2 D else ∅) =
          if P.sideC c then evenIdxSet es else oddIdxSet es := by
        simp only [hmk, ↓reduceIte]; dsimp only [scMarkedF2]; rw [← hmk]; dsimp only; rw [hk]
      have h1_bd := (Finset.card_le_card h1_sub).trans (by rw [h1_eq])
      have h2_bd := (Finset.card_le_card h2_sub).trans (by rw [h2_eq])
      have hi0_iff : v.1 = (D.ocData c hoc).1[0]'(by have := hok.1; rw [hvs_eq.1]; omega) ↔ i = 0 := by
        have h0 : (D.ocData c hoc).1[0]'(by have := hok.1; rw [hvs_eq.1]; omega) = vs[0]'(by have := hok.1; omega) := by
          simp [hvs_eq.1]
        rw [h0, ← hv_eq]
        constructor
        · intro h; have hf := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hok.2.2.2.1
            (a₁ := ⟨i, hi⟩) (a₂ := ⟨0, by have := hok.1; omega⟩) h); dsimp at hf; exact hf
        · intro h; subst h; rfl
      refine ⟨?_, ?_, ?_,
        fun huoc => by rw [D.UnmarkedOCFin_eq] at huoc; exact absurd hmk (Finset.mem_filter.mp huoc).2.2,
        fun hsp => absurd hsp (hnot_spec4_of (by rw [hk]; exact id)),
        fun p hp => by have h' := (D.isBadPath_iff c).mp (hp ▸ (D.mem_UnmarkedBP p).1); rw [hk] at h'; exact False.elim h'⟩
      · dsimp only at hmc
        split_ifs at hmc with hv0_m hs_m
        · have hi0 : i = 0 := hi0_iff.mp hv0_m
          simp only [hi0, ↓reduceIte] at heo
          dsimp only [c] at h1_bd h2_bd; simp only [hs_m, ↓reduceIte] at h1_bd h2_bd; omega
        · have hi0 : i = 0 := hi0_iff.mp hv0_m
          simp only [hi0, ↓reduceIte] at heo
          have hsf : P.sideC (P.compOf v) = false := Bool.eq_false_iff.mpr hs_m
          dsimp only [c] at h1_bd h2_bd; simp only [hsf, Bool.false_eq_true, ↓reduceIte] at h1_bd h2_bd; omega
        · have hi0 : i ≠ 0 := fun h => hv0_m (hi0_iff.mpr h)
          simp only [hi0, ↓reduceIte] at heo
          cases hs : P.sideC c <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h1_bd h2_bd <;> omega
      · intro hs; simp only [hs, ↓reduceIte] at h1_bd
        by_cases hi0 : i = 0 <;> simp only [hi0, ↓reduceIte] at heo <;> omega
      · intro hs; simp only [hs, Bool.false_eq_true, ↓reduceIte] at h2_bd
        by_cases hi0 : i = 0 <;> simp only [hi0, ↓reduceIte] at heo <;> omega
    · have h10 : ((scF1_int B).filter fun e => v.1 ∈ G.ends e).card = 0 :=
        Nat.le_zero.mp ((Finset.card_le_card h1_sub).trans (by simp [hmk]))
      have h20 : ((scF2_int B).filter fun e => v.1 ∈ G.ends e).card = 0 :=
        Nat.le_zero.mp ((Finset.card_le_card h2_sub).trans (by simp [hmk]))
      have hc1 := B.deg_unmarkedOC v hoc hmk
      refine ⟨⟨by omega, by omega, hdeg3_le2⟩, fun _ => by omega, fun _ => by omega,
        fun _ => by omega, fun hsp => absurd hsp (hnot_spec4_of (by rw [hk]; exact id)),
        fun p hp => by have h' := (D.isBadPath_iff c).mp (hp ▸ (D.mem_UnmarkedBP p).1); rw [hk] at h'; exact False.elim h'⟩
  | path vs es =>
    by_cases htb : D.isTwoBad c
    · exact sc_deg_at_v_path_twoBad B v vs es hk hdeg1_eq hdeg2_eq hdeg3_le2 hnot_spec4_of htb
    · exact sc_deg_at_v_path_nonTB B v vs es hk hdeg1_eq hdeg2_eq hEc_le2 hdeg3_le2 hnot_tb_in_Ec hnot_spec4_of htb

-- Corollaries: `int_deg1_F1` and `int_deg1_F2`!
private lemma sc_int_deg1 {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) :
    (∀ v ∈ V₁, ∀ e₁ ∈ scF1 B, ∀ e₂ ∈ scF1 B,
      v ∈ G.ends e₁ → (∀ w ∈ G.ends e₁, w ∈ V₁) →
      v ∈ G.ends e₂ → (∀ w ∈ G.ends e₂, w ∈ V₁) → e₁ = e₂) ∧
    (∀ v ∉ V₁, ∀ e₁ ∈ scF2 B, ∀ e₂ ∈ scF2 B,
      v ∈ G.ends e₁ → (∀ w ∈ G.ends e₁, w ∉ V₁) →
      v ∈ G.ends e₂ → (∀ w ∈ G.ends e₂, w ∉ V₁) → e₁ = e₂) := by
  have hdc := sc_disj_and_cover B
  refine ⟨?_, ?_⟩
  · intro v hv1 e₁ he1 e₂ he2 hv_e1 hall1 hv_e2 hall2
    have hvS : v ∈ S := hdc.1 e₁ he1 v hv_e1
    have hside : P.sideC (P.compOf ⟨v, hvS⟩) = true :=
      (P.side_const _ v ((P.mem_Vc_iff ⟨v, hvS⟩ _).mpr rfl)).mp hv1
    have hle1 := (sc_deg_at_v B ⟨v, hvS⟩).2.1 hside
    have hn1 : e₁ ∉ B.F₁_cut := fun h => by
      obtain ⟨a, b, hab, ha, hb⟩ := (G.mem_cutEdges V₁ e₁).mp (sc_Hminus_props (B.F1_cut_sub h)).2.1
      exact hb (hall1 b (hab ▸ Sym2.mem_mk_right _ _))
    have hn2 : e₂ ∉ B.F₁_cut := fun h => by
      obtain ⟨a, b, hab, ha, hb⟩ := (G.mem_cutEdges V₁ e₂).mp (sc_Hminus_props (B.F1_cut_sub h)).2.1
      exact hb (hall2 b (hab ▸ Sym2.mem_mk_right _ _))
    exact Finset.card_le_one.mp hle1
      e₁ (Finset.mem_filter.mpr ⟨(Finset.mem_union.mp he1).resolve_left hn1, hv_e1⟩)
      e₂ (Finset.mem_filter.mpr ⟨(Finset.mem_union.mp he2).resolve_left hn2, hv_e2⟩)
  · intro v hv2 e₁ he1 e₂ he2 hv_e1 hall1 hv_e2 hall2
    have hvS : v ∈ S := hdc.2.1 e₁ he1 v hv_e1
    have hside : P.sideC (P.compOf ⟨v, hvS⟩) = false :=
      Bool.eq_false_iff.mpr fun ht => hv2 ((P.side_const _ v ((P.mem_Vc_iff ⟨v, hvS⟩ _).mpr rfl)).mpr ht)
    have hle1 := (sc_deg_at_v B ⟨v, hvS⟩).2.2.1 hside
    have hn1 : e₁ ∉ B.F₂_cut := fun h => by
      have h' : e₁ ∈ P.H_minus := by rw [B.F2_cut_eq] at h; exact (Finset.mem_sdiff.mp h).1
      obtain ⟨a, b, hab, ha, _⟩ := (G.mem_cutEdges V₁ e₁).mp (sc_Hminus_props h').2.1
      exact hall1 a (hab ▸ Sym2.mem_mk_left _ _) ha
    have hn2 : e₂ ∉ B.F₂_cut := fun h => by
      have h' : e₂ ∈ P.H_minus := by rw [B.F2_cut_eq] at h; exact (Finset.mem_sdiff.mp h).1
      obtain ⟨a, b, hab, ha, _⟩ := (G.mem_cutEdges V₁ e₂).mp (sc_Hminus_props h').2.1
      exact hall2 a (hab ▸ Sym2.mem_mk_left _ _) ha
    exact Finset.card_le_one.mp hle1
      e₁ (Finset.mem_filter.mpr ⟨(Finset.mem_union.mp he1).resolve_left hn1, hv_e1⟩)
      e₂ (Finset.mem_filter.mpr ⟨(Finset.mem_union.mp he2).resolve_left hn2, hv_e2⟩)
-- Final piece of `section SingleCompAssembly`: `F₃` lists, local Lemma 5 properties, and `single_component_decomp`.

private noncomputable def scMkOddCyc {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P)
    (c : P.Comp) : Option (RawOddCyc V E) :=
  if h : c ∈ D.UnmarkedOCFin then
    have hoc : D.isOddCyc c := (Finset.mem_filter.mp (Eq.mp (congrArg (c ∈ ·) D.UnmarkedOCFin_eq) h)).2.1
    let p := D.ocData c hoc
    some ⟨P.sideC c, p.1, p.2⟩
  else none

private noncomputable def scMkBadPath {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) (c : P.Comp) : Option (RawBadPath V E) :=
  if h : c ∈ D.UnmarkedBPFin then
    let p : D.UnmarkedBPFin := ⟨c, h⟩
    let hc : D.isBadPath c := (D.mem_UnmarkedBP p).1
    let d := D.bpData c hc
    let orientFwd : Bool := if P.sideC c then !B.bpB p else B.bpB p
    if orientFwd then
      some ⟨P.sideC c, d.1.1, d.1.2.1, d.1.2.2.1, d.1.2.2.2, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2⟩
    else
      some ⟨P.sideC c, d.1.2.2.2, d.1.2.2.1, d.1.2.1, d.1.1, d.2.2.2.1, d.2.2.1, d.2.1, d.2.2.2.2⟩
  else none

private lemma scSpec4_ex {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) (c : P.Comp) (hc : scIsSpec4 B c) :
    ∃ d : (V × V × V × V) × (E × E × E × E) × (V × V) × (E × E × E × E),
      let (v₁, v₂, v₃, v₄) := d.1
      let (e₁₂, e₂₃, e₃₄, e₄₁) := d.2.1
      let (x, y) := d.2.2.1
      let (ex₁, ex₃, ey₂, ey₄) := d.2.2.2
      P.kind c = .evenCyc [v₁, v₂, v₃, v₄] [e₁₂, e₂₃, e₃₄, e₄₁] ∧
      x ∉ [v₁, v₂, v₃, v₄] ∧ y ∉ [v₁, v₂, v₃, v₄] ∧
      ex₁ ∈ scFcutSide B (P.sideC c) ∧ ex₃ ∈ scFcutSide B (P.sideC c) ∧
      ey₂ ∈ scFcutSide B (P.sideC c) ∧ ey₄ ∈ scFcutSide B (P.sideC c) ∧
      G.ends ex₁ = s(x, v₁) ∧ G.ends ex₃ = s(x, v₃) ∧
      G.ends ey₂ = s(y, v₂) ∧ G.ends ey₄ = s(y, v₄) := by
  dsimp only [scIsSpec4] at hc
  cases hk : P.kind c <;> rw [hk] at hc <;> try exact False.elim hc
  case evenCyc vs es =>
    match vs, es with
    | [v₁, v₂, v₃, v₄], [e₁₂, e₂₃, e₃₄, e₄₁] =>
      obtain ⟨x, y, ex₁, ex₃, ey₂, ey₄, hrest⟩ := hc
      exact ⟨((v₁, v₂, v₃, v₄), (e₁₂, e₂₃, e₃₄, e₄₁), (x, y), (ex₁, ex₃, ey₂, ey₄)), rfl, hrest⟩
    | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | _ :: _ :: _ :: _ :: _ :: _, _
    | [_, _, _, _], [] | [_, _, _, _], [_] | [_, _, _, _], [_, _] | [_, _, _, _], [_, _, _]
    | [_, _, _, _], _ :: _ :: _ :: _ :: _ :: _ => exact False.elim hc

private noncomputable def scMkFourCyc {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) (c : P.Comp) : Option (RawFourCyc V E) :=
  if h : scIsSpec4 B c then
    let d := (scSpec4_ex B c h).choose
    some ⟨P.sideC c, d.1.1, d.1.2.1, d.1.2.2.1, d.1.2.2.2,
      d.2.1.1, d.2.1.2.1, d.2.1.2.2.1, d.2.1.2.2.2,
      d.2.2.1.1, d.2.2.1.2, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2⟩
  else none

private noncomputable def scOddCycs {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} (D : AuxSetup G hloop π V₁ S P) :
    List (RawOddCyc V E) :=
  (Finset.univ : Finset P.Comp).toList.filterMap (scMkOddCyc D)

private noncomputable def scBadPaths {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) : List (RawBadPath V E) :=
  (Finset.univ : Finset P.Comp).toList.filterMap (scMkBadPath B)

private noncomputable def scFourCycs {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) : List (RawFourCyc V E) :=
  (Finset.univ : Finset P.Comp).toList.filterMap (scMkFourCyc B)

-- Helper: `List.Pairwise` on `filterMap` over a `Nodup` list!
private lemma pairwise_filterMap_of_nodup {α β : Type*} {l : List α} (hl : l.Nodup)
    (f : α → Option β) (R : β → β → Prop)
    (hR : ∀ a₁ a₂ b₁ b₂, a₁ ≠ a₂ → f a₁ = some b₁ → f a₂ = some b₂ → R b₁ b₂) :
    (l.filterMap f).Pairwise R := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rcases List.nodup_cons.mp hl with ⟨ha, ht⟩
    simp only [List.filterMap_cons]
    cases hfa : f a with
    | none => exact ih ht
    | some b =>
      refine List.pairwise_cons.mpr ⟨?_, ih ht⟩
      intro b' hb'
      obtain ⟨a', ha', hfa'⟩ := List.mem_filterMap.mp hb'
      exact hR a a' b b' (fun h => ha (h ▸ ha')) hfa hfa'

-- Prove all `F₃` list properties (`oddCycs_ok`, `badPaths_ok`, `fourCycs_ok`, all 6 disjointness lemmas, `F3_cover`)!
private lemma sc_lists_props {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) :
    (∀ C ∈ scOddCycs D,
      C.vs.Nodup ∧ C.es.Nodup ∧ 3 ≤ C.vs.length ∧ C.vs.length % 2 = 1 ∧ C.es.length = C.vs.length ∧
      (∀ v ∈ C.vs, v ∈ S) ∧ (∀ v ∈ C.vs, (v ∈ V₁) ↔ C.side = true) ∧
      (∀ e ∈ C.es, e ∈ scF3 B) ∧ (∀ e ∈ C.es, e ∉ π) ∧
      (∀ (i : ℕ) (hi : i < C.vs.length) (hie : i < C.es.length),
        G.ends C.es[i] = s(C.vs[i], C.vs[(i + 1) % C.vs.length]'(Nat.mod_lt _ (by omega)))) ∧
      (∀ v ∈ C.vs, G.subDegree (scF1 B) v = 1 ∧ G.subDegree (scF2 B) v = 1)) ∧
    (∀ BP ∈ scBadPaths B,
      [BP.v₁, BP.v₂, BP.v₃, BP.v₄].Nodup ∧ [BP.e₁₂, BP.e₂₃, BP.e₃₄, BP.e₄₁].Nodup ∧
      (∀ v ∈ [BP.v₁, BP.v₂, BP.v₃, BP.v₄], v ∈ S) ∧
      (∀ v ∈ [BP.v₁, BP.v₂, BP.v₃, BP.v₄], (v ∈ V₁) ↔ BP.side = true) ∧
      G.ends BP.e₁₂ = s(BP.v₁, BP.v₂) ∧ G.ends BP.e₂₃ = s(BP.v₂, BP.v₃) ∧
      G.ends BP.e₃₄ = s(BP.v₃, BP.v₄) ∧ G.ends BP.e₄₁ = s(BP.v₄, BP.v₁) ∧
      BP.e₁₂ ∈ scF3 B ∧ BP.e₂₃ ∈ scF3 B ∧ BP.e₃₄ ∈ scF3 B ∧ BP.e₄₁ ∈ π ∧ BP.e₄₁ ∉ scPiSwapOut B ∧
      (if BP.side then G.subDegree (scF1 B) BP.v₁ = 2 ∧ G.subDegree (scF2 B) BP.v₁ = 1
       else G.subDegree (scF1 B) BP.v₁ = 1 ∧ G.subDegree (scF2 B) BP.v₁ = 2) ∧
      G.subDegree (scF1 B) BP.v₂ = 1 ∧ G.subDegree (scF2 B) BP.v₂ = 1 ∧
      G.subDegree (scF1 B) BP.v₃ = 1 ∧ G.subDegree (scF2 B) BP.v₃ = 1 ∧
      (if BP.side then G.subDegree (scF1 B) BP.v₄ = 1 ∧ G.subDegree (scF2 B) BP.v₄ = 2
       else G.subDegree (scF1 B) BP.v₄ = 2 ∧ G.subDegree (scF2 B) BP.v₄ = 1)) ∧
    (∀ Q ∈ scFourCycs B,
      [Q.v₁, Q.v₂, Q.v₃, Q.v₄].Nodup ∧ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁].Nodup ∧
      (∀ v ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄], v ∈ S) ∧
      (∀ v ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄], (v ∈ V₁) ↔ Q.side = true) ∧
      G.ends Q.e₁₂ = s(Q.v₁, Q.v₂) ∧ G.ends Q.e₂₃ = s(Q.v₂, Q.v₃) ∧
      G.ends Q.e₃₄ = s(Q.v₃, Q.v₄) ∧ G.ends Q.e₄₁ = s(Q.v₄, Q.v₁) ∧
      Q.e₁₂ ∈ scF3 B ∧ Q.e₂₃ ∈ scF3 B ∧ Q.e₃₄ ∈ scF3 B ∧ Q.e₄₁ ∈ scF3 B ∧
      Q.e₁₂ ∉ π ∧ Q.e₂₃ ∉ π ∧ Q.e₃₄ ∉ π ∧ Q.e₄₁ ∉ π ∧
      Q.x ∉ [Q.v₁, Q.v₂, Q.v₃, Q.v₄] ∧ Q.y ∉ [Q.v₁, Q.v₂, Q.v₃, Q.v₄] ∧
      G.ends Q.ex₁ = s(Q.x, Q.v₁) ∧ G.ends Q.ex₃ = s(Q.x, Q.v₃) ∧
      G.ends Q.ey₂ = s(Q.y, Q.v₂) ∧ G.ends Q.ey₄ = s(Q.y, Q.v₄) ∧
      (if Q.side then Q.ex₁ ∈ scF1 B ∧ Q.ex₃ ∈ scF1 B ∧ Q.ey₂ ∈ scF1 B ∧ Q.ey₄ ∈ scF1 B
       else Q.ex₁ ∈ scF2 B ∧ Q.ex₃ ∈ scF2 B ∧ Q.ey₂ ∈ scF2 B ∧ Q.ey₄ ∈ scF2 B) ∧
      (∀ v ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄], G.subDegree (scF1 B) v = 1 ∧ G.subDegree (scF2 B) v = 1)) ∧
    (scOddCycs D).Pairwise (fun C₁ C₂ => ∀ v ∈ C₁.vs, v ∉ C₂.vs) ∧
    (scBadPaths B).Pairwise (fun P₁ P₂ => ∀ v ∈ [P₁.v₁, P₁.v₂, P₁.v₃, P₁.v₄], v ∉ [P₂.v₁, P₂.v₂, P₂.v₃, P₂.v₄]) ∧
    (scFourCycs B).Pairwise (fun Q₁ Q₂ => ∀ v ∈ [Q₁.v₁, Q₁.v₂, Q₁.v₃, Q₁.v₄], v ∉ [Q₂.v₁, Q₂.v₂, Q₂.v₃, Q₂.v₄]) ∧
    (∀ C ∈ scOddCycs D, ∀ BP ∈ scBadPaths B, ∀ v ∈ C.vs, v ∉ [BP.v₁, BP.v₂, BP.v₃, BP.v₄]) ∧
    (∀ C ∈ scOddCycs D, ∀ Q ∈ scFourCycs B, ∀ v ∈ C.vs, v ∉ [Q.v₁, Q.v₂, Q.v₃, Q.v₄]) ∧
    (∀ BP ∈ scBadPaths B, ∀ Q ∈ scFourCycs B, ∀ v ∈ [BP.v₁, BP.v₂, BP.v₃, BP.v₄], v ∉ [Q.v₁, Q.v₂, Q.v₃, Q.v₄]) ∧
    (∀ e : E, e ∈ scF3 B ↔
      (∃ C ∈ scOddCycs D, e ∈ C.es) ∨
      (∃ BP ∈ scBadPaths B, e ∈ [BP.e₁₂, BP.e₂₃, BP.e₃₄]) ∨
      (∃ Q ∈ scFourCycs B, e ∈ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁])) := by
  -- Helper: vertices of each constructed raw object are precisely `P.Vc c`!
  have hoc_verts : ∀ c C, scMkOddCyc D c = some C →
      c ∈ D.UnmarkedOCFin ∧ (∀ v, v ∈ C.vs ↔ v ∈ P.Vc c) ∧ (∀ e, e ∈ C.es ↔ e ∈ P.Ec c) := by
    intro c C h; dsimp only [scMkOddCyc] at h
    by_cases hc : c ∈ D.UnmarkedOCFin
    · rw [dite_eq_left_of_eq_true (eq_true hc)] at h; cases h
      have hoc : D.isOddCyc c := (Finset.mem_filter.mp (Eq.mp (congrArg (c ∈ ·) D.UnmarkedOCFin_eq) hc)).2.1
      have hok := D.ocSpec c hoc ▸ P.kind_ok c
      exact ⟨hc, fun v => (hok.2.2.2.2.2.1 v).symm, fun e => (hok.2.2.2.2.2.2.1 e).symm⟩
    · rw [dite_eq_right_of_eq_false (eq_false hc)] at h; cases h
  have hbp_verts : ∀ c BP, scMkBadPath B c = some BP →
      c ∈ D.UnmarkedBPFin ∧ (∀ v, v ∈ [BP.v₁, BP.v₂, BP.v₃, BP.v₄] ↔ v ∈ P.Vc c) ∧
      (∀ e, e ∈ [BP.e₁₂, BP.e₂₃, BP.e₃₄] ↔ e ∈ P.Ec c) := by
    intro c BP h; dsimp only [scMkBadPath] at h
    by_cases hc : c ∈ D.UnmarkedBPFin
    · rw [dite_eq_left_of_eq_true (eq_true hc)] at h
      have hok := (D.bpSpec c (D.mem_UnmarkedBP ⟨c, hc⟩).1).1 ▸ P.kind_ok c
      cases hor : (if P.sideC c then !B.bpB ⟨c, hc⟩ else B.bpB ⟨c, hc⟩) <;>
        simp only [hor, Bool.false_eq_true, ↓reduceIte] at h <;> cases h
      · refine ⟨hc, fun v => ?_, fun e => ?_⟩
        · rw [hok.2.2.2.2.1 v]; simp; tauto
        · rw [hok.2.2.2.2.2.1 e]; simp; tauto
      · exact ⟨hc, fun v => (hok.2.2.2.2.1 v).symm, fun e => (hok.2.2.2.2.2.1 e).symm⟩
    · rw [dite_eq_right_of_eq_false (eq_false hc)] at h; cases h
  have hfc_verts : ∀ c Q, scMkFourCyc B c = some Q →
      scIsSpec4 B c ∧ (∀ v, v ∈ [Q.v₁, Q.v₂, Q.v₃, Q.v₄] ↔ v ∈ P.Vc c) ∧
      (∀ e, e ∈ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁] ↔ e ∈ P.Ec c) := by
    intro c Q h; dsimp only [scMkFourCyc] at h
    by_cases hc : scIsSpec4 B c
    · rw [dite_eq_left_of_eq_true (eq_true hc)] at h; cases h
      have hok := (scSpec4_ex B c hc).choose_spec.1 ▸ P.kind_ok c
      exact ⟨hc, fun v => (hok.2.2.2.2.2.1 v).symm, fun e => (hok.2.2.2.2.2.2.1 e).symm⟩
    · rw [dite_eq_right_of_eq_false (eq_false hc)] at h; cases h
  have hall_nd : (Finset.univ : Finset P.Comp).toList.Nodup := Finset.nodup_toList _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `oddCycs_ok`
    intro C hC
    obtain ⟨c, _, hmk⟩ := List.mem_filterMap.mp hC
    have hv := hoc_verts c C hmk
    have hc := hv.1
    dsimp only [scMkOddCyc] at hmk; rw [dite_eq_left_of_eq_true (eq_true hc)] at hmk; cases hmk
    have hoc : D.isOddCyc c := (Finset.mem_filter.mp (Eq.mp (congrArg (c ∈ ·) D.UnmarkedOCFin_eq) hc)).2.1
    have hok := D.ocSpec c hoc ▸ P.kind_ok c
    refine ⟨hok.2.2.2.1, hok.2.2.2.2.1, hok.1, hok.2.1, hok.2.2.1,
      fun v hvm => P.Vc_sub c ((hok.2.2.2.2.2.1 v).mpr hvm),
      fun v hvm => P.side_const c v ((hok.2.2.2.2.2.1 v).mpr hvm),
      fun e hem => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hc, (hok.2.2.2.2.2.2.1 e).mpr hem⟩),
      fun e hem => (sc_Hplus_props (sc_Ec_Hplus c ((hok.2.2.2.2.2.2.1 e).mpr hem))).1,
      hok.2.2.2.2.2.2.2, fun v hvm => ?_⟩
    have hvC : v ∈ P.Vc c := (hok.2.2.2.2.2.1 v).mpr hvm
    have hvS : v ∈ S := P.Vc_sub c hvC
    have hcp : P.compOf ⟨v, hvS⟩ = c := (P.mem_Vc_iff ⟨v, hvS⟩ c).mp hvC
    exact (sc_deg_at_v B ⟨v, hvS⟩).2.2.2.1 (hcp ▸ hc)
  · -- `badPaths_ok`
    intro BP hBP
    obtain ⟨c, _, hmk⟩ := List.mem_filterMap.mp hBP
    have hv := hbp_verts c BP hmk
    have hc := hv.1
    let p : D.UnmarkedBPFin := ⟨c, hc⟩
    have hbp : D.isBadPath c := (D.mem_UnmarkedBP p).1
    have hsp := D.bpSpec c hbp
    have hok := hsp.1 ▸ P.kind_ok c
    set d := D.bpData c hbp
    have hndV := hok.2.2.1
    have hndE := hok.2.2.2.1
    have he12_e : G.ends d.2.1 = s(d.1.1, d.1.2.1) := hok.2.2.2.2.2.2 0 (by simp) (by simp) (by simp)
    have he23_e : G.ends d.2.2.1 = s(d.1.2.1, d.1.2.2.1) := hok.2.2.2.2.2.2 1 (by simp) (by simp) (by simp)
    have he34_e : G.ends d.2.2.2.1 = s(d.1.2.2.1, d.1.2.2.2) := hok.2.2.2.2.2.2 2 (by simp) (by simp) (by simp)
    have hm_pi : d.2.2.2.2 ∈ π := hsp.2.1
    have hm_e : G.ends d.2.2.2.2 = s(d.1.1, d.1.2.2.2) := hsp.2.2
    have hEc_mem : d.2.1 ∈ P.Ec c ∧ d.2.2.1 ∈ P.Ec c ∧ d.2.2.2.1 ∈ P.Ec c :=
      ⟨(hok.2.2.2.2.2.1 _).mpr (by simp), (hok.2.2.2.2.2.1 _).mpr (by simp), (hok.2.2.2.2.2.1 _).mpr (by simp)⟩
    have hF3_mem : d.2.1 ∈ scF3 B ∧ d.2.2.1 ∈ scF3 B ∧ d.2.2.2.1 ∈ scF3 B :=
      ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hc, hEc_mem.1⟩)),
       Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hc, hEc_mem.2.1⟩)),
       Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hc, hEc_mem.2.2⟩))⟩
    have hm_not_out : d.2.2.2.2 ∉ scPiSwapOut B := fun hO => by
      obtain ⟨q, _, hqO⟩ := Finset.mem_biUnion.mp hO
      dsimp only [scTbPiOut] at hqO; split_ifs at hqO
      · rcases D.tbSpec q with ⟨_, _, hVc1, hVc2, hEc1, hEc2, _, _, _, _, _, _, hm1_e, hm2_e, _, _⟩
        have hv1_in : d.1.1 ∈ P.Vc c := (hok.2.2.2.2.1 _).mpr (by simp)
        have hv1_q : d.1.1 ∈ P.Vc q.1.1 ∪ P.Vc q.1.2 := by
          have hmem1 : d.1.1 ∈ G.ends d.2.2.2.2 := hm_e ▸ Sym2.mem_mk_left _ _
          rcases Finset.mem_insert.mp hqO with h1 | h2
          · rw [h1, hm1_e, Sym2.mem_iff] at hmem1; rcases hmem1 with h | h <;> rw [h] <;> simp [hVc1, hVc2]
          · rw [Finset.mem_singleton.mp h2, hm2_e, Sym2.mem_iff] at hmem1; rcases hmem1 with h | h <;> rw [h] <;> simp [hVc1, hVc2]
        have hcq : c = q.1.1 ∨ c = q.1.2 := by
          rcases Finset.mem_union.mp hv1_q with h1 | h2
          · exact Or.inl (((P.mem_Vc_iff ⟨d.1.1, P.Vc_sub c hv1_in⟩ c).mp hv1_in).symm.trans ((P.mem_Vc_iff ⟨d.1.1, P.Vc_sub c hv1_in⟩ q.1.1).mp h1))
          · exact Or.inr (((P.mem_Vc_iff ⟨d.1.1, P.Vc_sub c hv1_in⟩ c).mp hv1_in).symm.trans ((P.mem_Vc_iff ⟨d.1.1, P.Vc_sub c hv1_in⟩ q.1.2).mp h2))
        have h3 : (P.Ec c).card = 3 := by
          have hEq : [d.2.1, d.2.2.1, d.2.2.2.1].toFinset = P.Ec c := by ext f; simp [hok.2.2.2.2.2.1 f]
          rw [← hEq, List.toFinset_card_of_nodup hndE]; rfl
        rcases hcq with rfl | rfl <;> [rw [hEc1] at h3; rw [hEc2] at h3] <;> simp at h3
      · exact absurd hqO (Finset.notMem_empty _)
    have hm_ne_es : d.2.2.2.2 ≠ d.2.1 ∧ d.2.2.2.2 ≠ d.2.2.1 ∧ d.2.2.2.2 ≠ d.2.2.2.1 :=
      ⟨fun h => (sc_Hplus_props (sc_Ec_Hplus c hEc_mem.1)).1 (h ▸ hm_pi),
       fun h => (sc_Hplus_props (sc_Ec_Hplus c hEc_mem.2.1)).1 (h ▸ hm_pi),
       fun h => (sc_Hplus_props (sc_Ec_Hplus c hEc_mem.2.2)).1 (h ▸ hm_pi)⟩
    have hdeg_cut : ∀ w ∈ P.Vc c,
        G.subDegree (scF1 B) w = (B.F₁_cut.filter fun e => w ∈ G.ends e).card ∧
        G.subDegree (scF2 B) w = (B.F₂_cut.filter fun e => w ∈ G.ends e).card := fun w hw =>
      (sc_deg_at_v B ⟨w, P.Vc_sub c hw⟩).2.2.2.2.2 p ((P.mem_Vc_iff ⟨w, P.Vc_sub c hw⟩ c).mp hw)
    have hdeg_v1 := hdeg_cut d.1.1 ((hok.2.2.2.2.1 _).mpr (by simp))
    have hdeg_v2 := hdeg_cut d.1.2.1 ((hok.2.2.2.2.1 _).mpr (by simp))
    have hdeg_v3 := hdeg_cut d.1.2.2.1 ((hok.2.2.2.2.1 _).mpr (by simp))
    have hdeg_v4 := hdeg_cut d.1.2.2.2 ((hok.2.2.2.2.1 _).mpr (by simp))
    rcases B.deg_unmarkedBP p with ⟨⟨hu1a, hu1b⟩, ⟨hu2a, hu2b⟩, ⟨hu3a, hu3b⟩, ⟨hu4a, hu4b⟩⟩
    dsimp only [scMkBadPath] at hmk; rw [dite_eq_left_of_eq_true (eq_true hc)] at hmk
    have hbp_eq : B.bpB ⟨c, hc⟩ = B.bpB p := rfl
    rw [hbp_eq] at hmk
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndV hndE
    have hndV_fwd : [d.1.1, d.1.2.1, d.1.2.2.1, d.1.2.2.2].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hndV
    have hndV_rev : [d.1.2.2.2, d.1.2.2.1, d.1.2.1, d.1.1].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨Ne.symm hndV.2.2.1, Ne.symm hndV.2.1.2, Ne.symm hndV.1.2.2⟩,
        ⟨Ne.symm hndV.2.1.1, Ne.symm hndV.1.2.1⟩, Ne.symm hndV.1.1, not_false, List.nodup_nil⟩
    have hndE_fwd : [d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨hndE.1.1, hndE.1.2, Ne.symm hm_ne_es.1⟩, ⟨hndE.2.1, Ne.symm hm_ne_es.2.1⟩,
        Ne.symm hm_ne_es.2.2, not_false, List.nodup_nil⟩
    have hndE_rev : [d.2.2.2.1, d.2.2.1, d.2.1, d.2.2.2.2].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨Ne.symm hndE.2.1, Ne.symm hndE.1.2, Ne.symm hm_ne_es.2.2⟩, ⟨Ne.symm hndE.1.1, Ne.symm hm_ne_es.2.1⟩,
        Ne.symm hm_ne_es.1, not_false, List.nodup_nil⟩
    cases hs : P.sideC c <;> cases hb : B.bpB p <;>
      simp only [hs, hb, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmk hu1a hu1b hu2a hu2b hu3a hu3b hu4a hu4b <;>
      (dsimp only [p, d] at hdeg_v1 hdeg_v2 hdeg_v3 hdeg_v4 hu1a hu1b hu2a hu2b hu3a hu3b hu4a hu4b hndV_fwd hndV_rev hndE_fwd hndE_rev) <;>
      (have hBP_eq := Option.some.inj hmk; subst hBP_eq) <;>
      refine ⟨?_, ?_,
        fun v hvm => P.Vc_sub c ((hv.2.1 v).mp hvm),
        fun v hvm => (P.side_const c v ((hv.2.1 v).mp hvm)).trans (by rw [hs]),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, hm_pi, hm_not_out, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | exact hndV_fwd | exact hndV_rev | exact hndE_fwd | exact hndE_rev |
        exact he12_e | exact he23_e | exact he34_e | exact he12_e.trans Sym2.eq_swap |
        exact he23_e.trans Sym2.eq_swap | exact he34_e.trans Sym2.eq_swap |
        exact hm_e | exact hm_e.trans Sym2.eq_swap |
        exact hF3_mem.1 | exact hF3_mem.2.1 | exact hF3_mem.2.2 |
        (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
  · -- `fourCycs_ok`
    intro Q hQ
    obtain ⟨c, _, hmk⟩ := List.mem_filterMap.mp hQ
    have hv := hfc_verts c Q hmk
    have hc := hv.1
    dsimp only [scMkFourCyc] at hmk; rw [dite_eq_left_of_eq_true (eq_true hc)] at hmk; cases hmk
    have hsp := (scSpec4_ex B c hc).choose_spec
    set d := (scSpec4_ex B c hc).choose
    have hok := hsp.1 ▸ P.kind_ok c
    have he_ec : d.2.1.1 ∈ P.Ec c ∧ d.2.1.2.1 ∈ P.Ec c ∧ d.2.1.2.2.1 ∈ P.Ec c ∧ d.2.1.2.2.2 ∈ P.Ec c :=
      ⟨(hok.2.2.2.2.2.2.1 _).mpr (by simp), (hok.2.2.2.2.2.2.1 _).mpr (by simp),
       (hok.2.2.2.2.2.2.1 _).mpr (by simp), (hok.2.2.2.2.2.2.1 _).mpr (by simp)⟩
    have hF3_of : ∀ e ∈ P.Ec c, e ∈ scF3 B := fun e he =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, by simp [scSpec4F3, hc, he]⟩))
    refine ⟨hok.2.2.2.1, hok.2.2.2.2.1,
      fun v hvm => P.Vc_sub c ((hok.2.2.2.2.2.1 v).mpr hvm),
      fun v hvm => P.side_const c v ((hok.2.2.2.2.2.1 v).mpr hvm),
      by simpa using hok.2.2.2.2.2.2.2 0 (by simp) (by simp),
      by simpa using hok.2.2.2.2.2.2.2 1 (by simp) (by simp),
      by simpa using hok.2.2.2.2.2.2.2 2 (by simp) (by simp),
      by simpa using hok.2.2.2.2.2.2.2 3 (by simp) (by simp),
      hF3_of _ he_ec.1, hF3_of _ he_ec.2.1, hF3_of _ he_ec.2.2.1, hF3_of _ he_ec.2.2.2,
      (sc_Hplus_props (sc_Ec_Hplus c he_ec.1)).1, (sc_Hplus_props (sc_Ec_Hplus c he_ec.2.1)).1,
      (sc_Hplus_props (sc_Ec_Hplus c he_ec.2.2.1)).1, (sc_Hplus_props (sc_Ec_Hplus c he_ec.2.2.2)).1,
      hsp.2.1, hsp.2.2.1, hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.1,
      hsp.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2, ?_, ?_⟩
    · cases hs : P.sideC c <;> dsimp only [scFcutSide] at hsp <;> rw [hs] at hsp <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hsp ⊢
      · exact ⟨Finset.mem_union_left _ hsp.2.2.2.1, Finset.mem_union_left _ hsp.2.2.2.2.1,
               Finset.mem_union_left _ hsp.2.2.2.2.2.1, Finset.mem_union_left _ hsp.2.2.2.2.2.2.1⟩
      · exact ⟨Finset.mem_union_left _ hsp.2.2.2.1, Finset.mem_union_left _ hsp.2.2.2.2.1,
               Finset.mem_union_left _ hsp.2.2.2.2.2.1, Finset.mem_union_left _ hsp.2.2.2.2.2.2.1⟩
    · intro v hvm
      have hvC : v ∈ P.Vc c := (hok.2.2.2.2.2.1 v).mpr hvm
      have hvS : v ∈ S := P.Vc_sub c hvC
      have hcp : P.compOf ⟨v, hvS⟩ = c := (P.mem_Vc_iff ⟨v, hvS⟩ c).mp hvC
      exact (sc_deg_at_v B ⟨v, hvS⟩).2.2.2.2.1 (hcp ▸ hc)
  · -- `oddCycs_disj`
    exact pairwise_filterMap_of_nodup hall_nd (scMkOddCyc D) _ fun c₁ c₂ C₁ C₂ hne h1 h2 v hv1 hv2 =>
      Finset.disjoint_left.mp (P.Vc_disj c₁ c₂ hne) ((hoc_verts c₁ C₁ h1).2.1 v |>.mp hv1) ((hoc_verts c₂ C₂ h2).2.1 v |>.mp hv2)
  · -- `badPaths_disj`
    exact pairwise_filterMap_of_nodup hall_nd (scMkBadPath B) _ fun c₁ c₂ P₁ P₂ hne h1 h2 v hv1 hv2 =>
      Finset.disjoint_left.mp (P.Vc_disj c₁ c₂ hne) ((hbp_verts c₁ P₁ h1).2.1 v |>.mp hv1) ((hbp_verts c₂ P₂ h2).2.1 v |>.mp hv2)
  · -- `fourCycs_disj`
    exact pairwise_filterMap_of_nodup hall_nd (scMkFourCyc B) _ fun c₁ c₂ Q₁ Q₂ hne h1 h2 v hv1 hv2 =>
      Finset.disjoint_left.mp (P.Vc_disj c₁ c₂ hne) ((hfc_verts c₁ Q₁ h1).2.1 v |>.mp hv1) ((hfc_verts c₂ Q₂ h2).2.1 v |>.mp hv2)
  · -- `disj_oc_bp`
    intro C hC BP hBP v hvC hvBP
    obtain ⟨c₁, _, h1⟩ := List.mem_filterMap.mp hC
    obtain ⟨c₂, _, h2⟩ := List.mem_filterMap.mp hBP
    have hne : c₁ ≠ c₂ := fun h => by
      subst h
      have hoc := (Finset.mem_filter.mp (Eq.mp (congrArg (c₁ ∈ ·) D.UnmarkedOCFin_eq) (hoc_verts c₁ C h1).1)).2.1
      have hbp := (D.mem_UnmarkedBP ⟨c₁, (hbp_verts c₁ BP h2).1⟩).1
      have hk := (D.bpSpec c₁ hbp).1
      have h' := (D.isOddCyc_iff c₁).mp hoc; rw [hk] at h'; exact h'
    exact Finset.disjoint_left.mp (P.Vc_disj c₁ c₂ hne) ((hoc_verts c₁ C h1).2.1 v |>.mp hvC) ((hbp_verts c₂ BP h2).2.1 v |>.mp hvBP)
  · -- `disj_oc_fc`
    intro C hC Q hQ v hvC hvQ
    obtain ⟨c₁, _, h1⟩ := List.mem_filterMap.mp hC
    obtain ⟨c₂, _, h2⟩ := List.mem_filterMap.mp hQ
    have hne : c₁ ≠ c₂ := fun h => by
      subst h
      have hoc := (Finset.mem_filter.mp (Eq.mp (congrArg (c₁ ∈ ·) D.UnmarkedOCFin_eq) (hoc_verts c₁ C h1).1)).2.1
      have hk := (scSpec4_ex B c₁ (hfc_verts c₁ Q h2).1).choose_spec.1
      have h' := (D.isOddCyc_iff c₁).mp hoc; rw [hk] at h'; exact h'
    exact Finset.disjoint_left.mp (P.Vc_disj c₁ c₂ hne) ((hoc_verts c₁ C h1).2.1 v |>.mp hvC) ((hfc_verts c₂ Q h2).2.1 v |>.mp hvQ)
  · -- `disj_bp_fc`
    intro BP hBP Q hQ v hvBP hvQ
    obtain ⟨c₁, _, h1⟩ := List.mem_filterMap.mp hBP
    obtain ⟨c₂, _, h2⟩ := List.mem_filterMap.mp hQ
    have hne : c₁ ≠ c₂ := fun h => by
      subst h
      have hbp := (D.mem_UnmarkedBP ⟨c₁, (hbp_verts c₁ BP h1).1⟩).1
      have hk := (scSpec4_ex B c₁ (hfc_verts c₁ Q h2).1).choose_spec.1
      have h' := (D.isBadPath_iff c₁).mp hbp; rw [hk] at h'; exact h'
    exact Finset.disjoint_left.mp (P.Vc_disj c₁ c₂ hne) ((hbp_verts c₁ BP h1).2.1 v |>.mp hvBP) ((hfc_verts c₂ Q h2).2.1 v |>.mp hvQ)
  · -- `F3_cover`
    intro e
    constructor
    · intro he
      simp only [scF3, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at he
      rcases he with ((⟨c, hc⟩ | ⟨c, hc, hec⟩) | ⟨c, hc, hec⟩)
      · dsimp only [scSpec4F3] at hc; split_ifs at hc with hsp
        · right; right
          obtain ⟨Q, hmk⟩ : ∃ Q, scMkFourCyc B c = some Q := by
            dsimp only [scMkFourCyc]; rw [dite_eq_left_of_eq_true (eq_true hsp)]; exact ⟨_, rfl⟩
          exact ⟨Q, List.mem_filterMap.mpr ⟨c, Finset.mem_toList.mpr (Finset.mem_univ c), hmk⟩,
            (hfc_verts c Q hmk).2.2 e |>.mpr hc⟩
        · exact absurd hc (Finset.notMem_empty _)
      · right; left
        have hmk_some : ∃ BP, scMkBadPath B c = some BP := by
          dsimp only [scMkBadPath]; rw [dite_eq_left_of_eq_true (eq_true hc)]; split_ifs <;> exact ⟨_, rfl⟩
        obtain ⟨BP, hmk⟩ := hmk_some
        exact ⟨BP, List.mem_filterMap.mpr ⟨c, Finset.mem_toList.mpr (Finset.mem_univ c), hmk⟩,
          (hbp_verts c BP hmk).2.2 e |>.mpr hec⟩
      · left
        obtain ⟨C, hmk⟩ : ∃ C, scMkOddCyc D c = some C := by
          dsimp only [scMkOddCyc]; rw [dite_eq_left_of_eq_true (eq_true hc)]; exact ⟨_, rfl⟩
        exact ⟨C, List.mem_filterMap.mpr ⟨c, Finset.mem_toList.mpr (Finset.mem_univ c), hmk⟩,
          (hoc_verts c C hmk).2.2 e |>.mpr hec⟩
    · rintro (⟨C, hC, heC⟩ | ⟨BP, hBP, heBP⟩ | ⟨Q, hQ, heQ⟩)
      · obtain ⟨c, _, hmk⟩ := List.mem_filterMap.mp hC
        have hv := hoc_verts c C hmk
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hv.1, (hv.2.2 e).mp heC⟩)
      · obtain ⟨c, _, hmk⟩ := List.mem_filterMap.mp hBP
        have hv := hbp_verts c BP hmk
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hv.1, (hv.2.2 e).mp heBP⟩))
      · obtain ⟨c, _, hmk⟩ := List.mem_filterMap.mp hQ
        have hv := hfc_verts c Q hmk
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, by simp [scSpec4F3, hv.1, (hv.2.2 e).mp heQ]⟩))

-- Reusable helper for `twoBad_local`, `markedBP_local`, `zeroBad_local`:
-- No edge of `scPiSwapOut B` can share a vertex with another distinct non-cut edge not in `scPiSwapIn B`!
private lemma sc_no_swap_out_adj {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} (hopt : G.OptimalCutMatching hloop π V₁)
    {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D)
    {v : V} {e f : E} (he : e ∈ scPiSwapOut B) (hf_nin : f ∉ scPiSwapIn B)
    (hve : v ∈ G.ends e) (hvf : v ∈ G.ends f) (hne : e ≠ f) (hf_ncut : f ∉ G.cutEdges V₁) :
    False := by
  obtain ⟨q, _, hqO⟩ := Finset.mem_biUnion.mp he
  dsimp only [scTbPiOut] at hqO
  by_cases hsw : scTbSwap B q = true
  · simp only [hsw, ↓reduceIte] at hqO
    rcases D.tbSpec q with ⟨_, hndE, _, _, _, _, _, _, _, _, he12_Hp, he34_Hp, hm1_e, hm2_e, he12_e, he34_e⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndE
    have he_ncut : e ∉ G.cutEdges V₁ := (sc_swap_props B).2.2.1 e he
    -- Find the `tbE` (`tbE12 q` or `tbE34 q`) in `scPiSwapIn B` incident to `v`!
    have hex_in : ∃ g ∈ scPiSwapIn B, v ∈ G.ends g ∧ g ∉ G.cutEdges V₁ ∧ g ≠ e := by
      rcases Finset.mem_insert.mp hqO with rfl | h2
      · rw [hm1_e, Sym2.mem_iff] at hve
        rcases hve with rfl | rfl
        · exact ⟨D.tbE12 q, Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, by simp [scTbPiIn, hsw]⟩,
            he12_e ▸ Sym2.mem_mk_left _ _, (sc_Hplus_props he12_Hp).2.1, Ne.symm hndE.1.2.1⟩
        · exact ⟨D.tbE34 q, Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, by simp [scTbPiIn, hsw]⟩,
            he34_e ▸ Sym2.mem_mk_right _ _, (sc_Hplus_props he34_Hp).2.1, Ne.symm hndE.1.2.2⟩
      · have h2' := Finset.mem_singleton.mp h2; subst h2'
        rw [hm2_e, Sym2.mem_iff] at hve
        rcases hve with rfl | rfl
        · exact ⟨D.tbE12 q, Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, by simp [scTbPiIn, hsw]⟩,
            he12_e ▸ Sym2.mem_mk_right _ _, (sc_Hplus_props he12_Hp).2.1, Ne.symm hndE.2.1.1⟩
        · exact ⟨D.tbE34 q, Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, by simp [scTbPiIn, hsw]⟩,
            he34_e ▸ Sym2.mem_mk_left _ _, (sc_Hplus_props he34_Hp).2.1, Ne.symm hndE.2.1.2⟩
    obtain ⟨g, hg_in, hvg, hg_ncut, hge⟩ := hex_in
    have hfg : f ≠ g := fun h => hf_nin (h ▸ hg_in)
    -- Three distinct internal edges `{e, f, g}` at `v` contradict `hopt.deg1` / `hopt.deg2`!
    have hall_same : ∀ x : E, v ∈ G.ends x → x ∉ G.cutEdges V₁ →
        ∀ w ∈ G.ends x, (w ∈ V₁) ↔ (v ∈ V₁) := fun x hvx hnc w hwx => by
      obtain ⟨y, hy⟩ := G.ends_eq_otherEnd_any hvx
      rw [hy, Sym2.mem_iff] at hwx
      rcases hwx with rfl | rfl
      · rfl
      · constructor <;> intro h <;> by_contra h'
        · exact hnc ((G.mem_cutEdges V₁ x).mpr ⟨w, v, hy.trans Sym2.eq_swap, h, h'⟩)
        · exact hnc ((G.mem_cutEdges V₁ x).mpr ⟨v, w, hy, h, h'⟩)
    by_cases hv1 : v ∈ V₁
    · have hle2 := hopt.deg1 v hv1
      have hsub : ({e, f, g} : Finset E) ⊆ Finset.univ.filter fun x => v ∈ G.ends x ∧ ∀ w ∈ G.ends x, w ∈ V₁ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx' | hx' | hx' <;> rw [hx']
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve, fun w hw => (hall_same e hve he_ncut w hw).mpr hv1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvf, fun w hw => (hall_same f hvf hf_ncut w hw).mpr hv1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvg, fun w hw => (hall_same g hvg hg_ncut w hw).mpr hv1⟩
      have h3 : ({e, f, g} : Finset E).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne, hge.symm]), Finset.card_pair hfg]
      have := (Finset.card_le_card hsub).trans hle2; omega
    · have hle2 := hopt.deg2 v hv1
      have hsub : ({e, f, g} : Finset E) ⊆ Finset.univ.filter fun x => v ∈ G.ends x ∧ ∀ w ∈ G.ends x, w ∉ V₁ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx' | hx' | hx' <;> rw [hx']
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve, fun w hw => fun hw1 => hv1 ((hall_same e hve he_ncut w hw).mp hw1)⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvf, fun w hw => fun hw1 => hv1 ((hall_same f hvf hf_ncut w hw).mp hw1)⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvg, fun w hw => fun hw1 => hv1 ((hall_same g hvg hg_ncut w hw).mp hw1)⟩
      have h3 : ({e, f, g} : Finset E).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne, hge.symm]), Finset.card_pair hfg]
      have := (Finset.card_le_card hsub).trans hle2; omega
  · rw [ite_eq_right_iff.mpr fun h => absurd h hsw] at hqO; exact absurd hqO (Finset.notMem_empty _)

-- Helper: any edge with both endpoints on the same side is `∉ G.cutEdges V₁`.
omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private lemma sc_not_cut_of_same_side {G : Multigraph V E} {V₁ : Finset V} {e : E} {u v : V}
    (he : G.ends e = s(u, v)) (hsame : (u ∈ V₁) ↔ (v ∈ V₁)) : e ∉ G.cutEdges V₁ := by
  intro hcut; obtain ⟨a, b, hab, ha, hb⟩ := (G.mem_cutEdges V₁ e).mp hcut
  rw [he] at hab
  rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hb (hsame.mp ha)
  · exact hb (hsame.mpr ha)

-- Helper: `deg_internal(v) ≤ 2` means two distinct internal edges at `v` are ALL internal edges at `v`!
private lemma sc_int_eq_of_two {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ : Finset V} (hopt : G.OptimalCutMatching hloop π V₁)
    {v : V} {e₁ e₂ f : E} (hne : e₁ ≠ e₂)
    (hv1 : v ∈ G.ends e₁) (hnc1 : e₁ ∉ G.cutEdges V₁)
    (hv2 : v ∈ G.ends e₂) (hnc2 : e₂ ∉ G.cutEdges V₁)
    (hvf : v ∈ G.ends f) (hncf : f ∉ G.cutEdges V₁) :
    f = e₁ ∨ f = e₂ := by
  by_contra hnot; push Not at hnot
  have hall : ∀ x : E, v ∈ G.ends x → x ∉ G.cutEdges V₁ →
      ∀ w ∈ G.ends x, (w ∈ V₁) ↔ (v ∈ V₁) := fun x hvx hnc w hwx => by
    obtain ⟨y, hy⟩ := G.ends_eq_otherEnd_any hvx
    rw [hy, Sym2.mem_iff] at hwx; rcases hwx with rfl | rfl
    · rfl
    · constructor <;> intro h <;> by_contra h'
      · exact hnc ((G.mem_cutEdges V₁ x).mpr ⟨w, v, hy.trans Sym2.eq_swap, h, h'⟩)
      · exact hnc ((G.mem_cutEdges V₁ x).mpr ⟨v, w, hy, h, h'⟩)
  by_cases hvV : v ∈ V₁
  · have hsub : ({f, e₁, e₂} : Finset E) ⊆ Finset.univ.filter fun x => v ∈ G.ends x ∧ ∀ w ∈ G.ends x, w ∈ V₁ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx' | hx' | hx' <;> rw [hx']
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvf, fun w hw => (hall f hvf hncf w hw).mpr hvV⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1, fun w hw => (hall e₁ hv1 hnc1 w hw).mpr hvV⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2, fun w hw => (hall e₂ hv2 hnc2 w hw).mpr hvV⟩
    have h3 : ({f, e₁, e₂} : Finset E).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hnot.1, hnot.2]), Finset.card_pair hne]
    have := (Finset.card_le_card hsub).trans (hopt.deg1 v hvV); omega
  · have hsub : ({f, e₁, e₂} : Finset E) ⊆ Finset.univ.filter fun x => v ∈ G.ends x ∧ ∀ w ∈ G.ends x, w ∉ V₁ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx' | hx' | hx' <;> rw [hx']
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvf, fun w hw hw1 => hvV ((hall f hvf hncf w hw).mp hw1)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1, fun w hw hw1 => hvV ((hall e₁ hv1 hnc1 w hw).mp hw1)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2, fun w hw hw1 => hvV ((hall e₂ hv2 hnc2 w hw).mp hw1)⟩
    have h3 : ({f, e₁, e₂} : Finset E).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hnot.1, hnot.2]), Finset.card_pair hne]
    have := (Finset.card_le_card hsub).trans (hopt.deg2 v hvV); omega

-- Helper: prove `twoBad_local`, `markedBP_local`, `zeroBad_local`!
private lemma sc_twoBad_local {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} (hopt : G.OptimalCutMatching hloop π V₁)
    {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) :
    ∀ (v₁ v₂ v₃ v₄ : V) (m₁ m₂ e₁₂ e₃₄ : E),
      [v₁, v₂, v₃, v₄].Nodup → (∀ v ∈ [v₁, v₂, v₃, v₄], v ∈ S) →
      ((∀ v ∈ [v₁, v₂, v₃, v₄], v ∈ V₁) ∨ (∀ v ∈ [v₁, v₂, v₃, v₄], v ∉ V₁)) →
      m₁ ∈ (π \ scPiSwapOut B) ∪ scPiSwapIn B → m₂ ∈ (π \ scPiSwapOut B) ∪ scPiSwapIn B →
      e₁₂ ∉ (π \ scPiSwapOut B) ∪ scPiSwapIn B → e₃₄ ∉ (π \ scPiSwapOut B) ∪ scPiSwapIn B →
      G.ends m₁ = s(v₁, v₄) → G.ends m₂ = s(v₂, v₃) →
      G.ends e₁₂ = s(v₁, v₂) → G.ends e₃₄ = s(v₃, v₄) →
      (e₁₂ ∈ scF1 B ∧ e₃₄ ∈ scF2 B) ∨ (e₁₂ ∈ scF2 B ∧ e₃₄ ∈ scF1 B) := by
  intro v₁ v₂ v₃ v₄ m₁ m₂ e₁₂ e₃₄ hnd hvS hside hm1 hm2 he12 he34 hm1_e hm2_e he12_e he34_e
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hsame : ∀ a ∈ [v₁, v₂, v₃, v₄], ∀ b ∈ [v₁, v₂, v₃, v₄], (a ∈ V₁) ↔ (b ∈ V₁) := fun a ha b hb => by
    rcases hside with h1 | h2
    · exact ⟨fun _ => h1 b hb, fun _ => h1 a ha⟩
    · exact ⟨fun h => absurd h (h2 a ha), fun h => absurd h (h2 b hb)⟩
  have hm1_nc : m₁ ∉ G.cutEdges V₁ := sc_not_cut_of_same_side hm1_e (hsame v₁ (by simp) v₄ (by simp))
  have hm2_nc : m₂ ∉ G.cutEdges V₁ := sc_not_cut_of_same_side hm2_e (hsame v₂ (by simp) v₃ (by simp))
  have he12_nc : e₁₂ ∉ G.cutEdges V₁ := sc_not_cut_of_same_side he12_e (hsame v₁ (by simp) v₂ (by simp))
  have he34_nc : e₃₄ ∉ G.cutEdges V₁ := sc_not_cut_of_same_side he34_e (hsame v₃ (by simp) v₄ (by simp))
  have hm1_ne_e12 : m₁ ≠ e₁₂ := fun h => by
    have := hm1_e.symm.trans (h ▸ he12_e)
    rcases Sym2.eq_iff.mp this with ⟨_, h'⟩ | ⟨h', _⟩
    · exact hnd.2.1.2 h'.symm
    · exact hnd.1.1 h'
  have hm1_ne_e34 : m₁ ≠ e₃₄ := fun h => by
    have := hm1_e.symm.trans (h ▸ he34_e)
    rcases Sym2.eq_iff.mp this with ⟨h', _⟩ | ⟨h', _⟩
    · exact hnd.1.2.1 h'
    · exact hnd.1.2.2 h'
  have hm2_ne_e12 : m₂ ≠ e₁₂ := fun h => by
    have := hm2_e.symm.trans (h ▸ he12_e)
    rcases Sym2.eq_iff.mp this with ⟨h', _⟩ | ⟨_, h'⟩
    · exact hnd.1.1 h'.symm
    · exact hnd.1.2.1 h'.symm
  have hm2_ne_e34 : m₂ ≠ e₃₄ := fun h => by
    have := hm2_e.symm.trans (h ▸ he34_e)
    rcases Sym2.eq_iff.mp this with ⟨h', _⟩ | ⟨h', _⟩
    · exact hnd.2.1.1 h'
    · exact hnd.2.1.2 h'
  rcases Finset.mem_union.mp hm1 with hm1_old | hm1_in
  · -- Case A: `m₁ ∈ π \ scPiSwapOut B`!
    obtain ⟨hm1_pi, hm1_nout⟩ := Finset.mem_sdiff.mp hm1_old
    have hpi_uniq : ∀ v : V, ∀ a ∈ π, ∀ b ∈ π, v ∈ G.ends a → v ∈ G.ends b → a = b := fun v a ha b hb hva hvb =>
      Finset.card_le_one.mp (by have := hopt.pm v; convert this.le) a (Finset.mem_filter.mpr ⟨ha, hva⟩) b (Finset.mem_filter.mpr ⟨hb, hvb⟩)
    have he12_npi : e₁₂ ∉ π := fun h => hm1_ne_e12 (hpi_uniq v₁ m₁ hm1_pi e₁₂ h (hm1_e ▸ Sym2.mem_mk_left _ _) (he12_e ▸ Sym2.mem_mk_left _ _))
    have he34_npi : e₃₄ ∉ π := fun h => hm1_ne_e34 (hpi_uniq v₄ m₁ hm1_pi e₃₄ h (hm1_e ▸ Sym2.mem_mk_right _ _) (he34_e ▸ Sym2.mem_mk_right _ _))
    have hm2_old : m₂ ∈ π \ scPiSwapOut B := by
      rcases Finset.mem_union.mp hm2 with h | hm2_in
      · exact h
      · exfalso
        obtain ⟨q, _, hqI⟩ := Finset.mem_biUnion.mp hm2_in
        dsimp only [scTbPiIn] at hqI; split_ifs at hqI with hsw
        · rcases D.tbSpec q with ⟨_, hndEq, _, _, _, _, _, _, _, _, he12q_Hp, he34q_Hp, hm1q_e, hm2q_e, he12q_e, he34q_e⟩
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndEq
          -- `v₂` is an endpoint of `m₂ ∈ {tbE12 q, tbE34 q}`, so `v₂` has a `tbM ∈ π` ≠ `m₂`; by `sc_int_eq_of_two`, `e₁₂ = tbM ∈ π`, contradiction!
          have hex_m : ∃ g ∈ π, v₂ ∈ G.ends g ∧ g ∉ G.cutEdges V₁ ∧ g ≠ m₂ := by
            have hv2m : v₂ ∈ G.ends m₂ := hm2_e ▸ Sym2.mem_mk_left _ _
            rcases Finset.mem_insert.mp hqI with rfl | h2
            · rw [he12q_e, Sym2.mem_iff] at hv2m
              rcases hv2m with rfl | rfl
              · exact ⟨D.tbM1 q, (sc_tbM_props D q).1, hm1q_e ▸ Sym2.mem_mk_left _ _, (sc_tbM_props D q).2.2.2.2.1, hndEq.1.2.1⟩
              · exact ⟨D.tbM2 q, (sc_tbM_props D q).2.1, hm2q_e ▸ Sym2.mem_mk_left _ _, (sc_tbM_props D q).2.2.2.2.2, hndEq.2.1.1⟩
            · have h2' := Finset.mem_singleton.mp h2; subst h2'
              rw [he34q_e, Sym2.mem_iff] at hv2m
              rcases hv2m with rfl | rfl
              · exact ⟨D.tbM2 q, (sc_tbM_props D q).2.1, hm2q_e ▸ Sym2.mem_mk_right _ _, (sc_tbM_props D q).2.2.2.2.2, hndEq.2.1.2⟩
              · exact ⟨D.tbM1 q, (sc_tbM_props D q).1, hm1q_e ▸ Sym2.mem_mk_right _ _, (sc_tbM_props D q).2.2.2.2.1, hndEq.1.2.2⟩
          obtain ⟨g, hg_pi, hv2g, hg_nc, hgm2⟩ := hex_m
          rcases sc_int_eq_of_two hopt hgm2.symm (hm2_e ▸ Sym2.mem_mk_left _ _) hm2_nc hv2g hg_nc (he12_e ▸ Sym2.mem_mk_right _ _) he12_nc with h | h
          · exact hm2_ne_e12 h.symm
          · exact he12_npi (h ▸ hg_pi)
        · exact absurd hqI (Finset.notMem_empty _)
    have hm2_pi : m₂ ∈ π := (Finset.mem_sdiff.mp hm2_old).1
    have he12_Hp : e₁₂ ∈ P.H_plus := by
      rw [P.H_plus_eq, P.E_H_eq]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he12_npi, fun w hw => ?_⟩, he12_nc⟩
      rw [he12_e, Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact hvS _ (by simp); exact hvS _ (by simp)
    have he34_Hp : e₃₄ ∈ P.H_plus := by
      rw [P.H_plus_eq, P.E_H_eq]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he34_npi, fun w hw => ?_⟩, he34_nc⟩
      rw [he34_e, Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact hvS _ (by simp); exact hvS _ (by simp)
    -- `c₁ := P.compOf v₁` has `P.Ec c₁ = {e₁₂}`, `c₂ := P.compOf v₃` has `P.Ec c₂ = {e₃₄}`, and `D.PairsWith c₁ c₂`!
    let c₁ := P.compOf ⟨v₁, hvS _ (by simp)⟩
    let c₂ := P.compOf ⟨v₃, hvS _ (by simp)⟩
    have he12_c1 : e₁₂ ∈ P.Ec c₁ := (P.Ec_mem_iff e₁₂ he12_Hp c₁).mpr ⟨v₁, he12_e ▸ Sym2.mem_mk_left _ _, (P.mem_Vc_iff _ c₁).mpr rfl⟩
    have he34_c2 : e₃₄ ∈ P.Ec c₂ := (P.Ec_mem_iff e₃₄ he34_Hp c₂).mpr ⟨v₃, he34_e ▸ Sym2.mem_mk_left _ _, (P.mem_Vc_iff _ c₂).mpr rfl⟩
    have hv1_in_c1 : v₁ ∈ P.Vc c₁ := (P.mem_Vc_iff _ c₁).mpr rfl
    have hv2_in_c1 : v₂ ∈ P.Vc c₁ := sc_Ec_in_Vc c₁ he12_c1 v₂ (he12_e ▸ Sym2.mem_mk_right _ _)
    have hv3_in_c2 : v₃ ∈ P.Vc c₂ := (P.mem_Vc_iff _ c₂).mpr rfl
    have hv4_in_c2 : v₄ ∈ P.Vc c₂ := sc_Ec_in_Vc c₂ he34_c2 v₄ (he34_e ▸ Sym2.mem_mk_right _ _)
    -- Every `P.H_plus` edge incident to `v₁` or `v₂` equals `e₁₂` (since `m₁` / `m₂` ∈ `π` is the other internal edge)!
    have hdeg1_v1 : ∀ f ∈ P.Ec c₁, v₁ ∈ G.ends f → f = e₁₂ := fun f hf hvf => by
      rcases sc_int_eq_of_two hopt hm1_ne_e12 (hm1_e ▸ Sym2.mem_mk_left _ _) hm1_nc (he12_e ▸ Sym2.mem_mk_left _ _) he12_nc hvf (sc_Hplus_props (sc_Ec_Hplus c₁ hf)).2.1 with h | h
      · exact absurd (h ▸ hm1_pi) (sc_Hplus_props (sc_Ec_Hplus c₁ hf)).1
      · exact h
    have hdeg1_v2 : ∀ f ∈ P.Ec c₁, v₂ ∈ G.ends f → f = e₁₂ := fun f hf hvf => by
      rcases sc_int_eq_of_two hopt hm2_ne_e12 (hm2_e ▸ Sym2.mem_mk_left _ _) hm2_nc (he12_e ▸ Sym2.mem_mk_right _ _) he12_nc hvf (sc_Hplus_props (sc_Ec_Hplus c₁ hf)).2.1 with h | h
      · exact absurd (h ▸ hm2_pi) (sc_Hplus_props (sc_Ec_Hplus c₁ hf)).1
      · exact h
    have hdeg1_v3 : ∀ f ∈ P.Ec c₂, v₃ ∈ G.ends f → f = e₃₄ := fun f hf hvf => by
      rcases sc_int_eq_of_two hopt hm2_ne_e34 (hm2_e ▸ Sym2.mem_mk_right _ _) hm2_nc (he34_e ▸ Sym2.mem_mk_left _ _) he34_nc hvf (sc_Hplus_props (sc_Ec_Hplus c₂ hf)).2.1 with h | h
      · exact absurd (h ▸ hm2_pi) (sc_Hplus_props (sc_Ec_Hplus c₂ hf)).1
      · exact h
    have hdeg1_v4 : ∀ f ∈ P.Ec c₂, v₄ ∈ G.ends f → f = e₃₄ := fun f hf hvf => by
      rcases sc_int_eq_of_two hopt hm1_ne_e34 (hm1_e ▸ Sym2.mem_mk_right _ _) hm1_nc (he34_e ▸ Sym2.mem_mk_right _ _) he34_nc hvf (sc_Hplus_props (sc_Ec_Hplus c₂ hf)).2.1 with h | h
      · exact absurd (h ▸ hm1_pi) (sc_Hplus_props (sc_Ec_Hplus c₂ hf)).1
      · exact h
    -- Therefore `P.kind c₁` is `.path [v₁, v₂] [e₁₂]` or `.path [v₂, v₁] [e₁₂]`, and similarly for `c₂`!
    have hkind_1edge : ∀ (c : P.Comp) (a b : V) (e : E), a ≠ b → a ∈ P.Vc c → b ∈ P.Vc c → e ∈ P.Ec c → G.ends e = s(a, b) →
        (∀ f ∈ P.Ec c, a ∈ G.ends f → f = e) → (∀ f ∈ P.Ec c, b ∈ G.ends f → f = e) →
        P.kind c = .path [a, b] [e] ∨ P.kind c = .path [b, a] [e] := by
      intro c a b e hab ha hb hec he_e hfa hfb
      have hda : ((P.Ec c).filter fun f => a ∈ G.ends f).card = 1 := by
        have hflt : (P.Ec c).filter (fun f => a ∈ G.ends f) = {e} := by
          ext f; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨hf, hva⟩ => hfa f hf hva, fun h => h ▸ ⟨hec, he_e ▸ Sym2.mem_mk_left _ _⟩⟩
        rw [hflt, Finset.card_singleton]
      have hdb : ((P.Ec c).filter fun f => b ∈ G.ends f).card = 1 := by
        have hflt : (P.Ec c).filter (fun f => b ∈ G.ends f) = {e} := by
          ext f; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨hf, hvb⟩ => hfb f hf hvb, fun h => h ▸ ⟨hec, he_e ▸ Sym2.mem_mk_right _ _⟩⟩
        rw [hflt, Finset.card_singleton]
      cases hk : P.kind c with
      | iso w => have hok := hk ▸ P.kind_ok c; rw [hok.2] at hec; exact absurd hec (Finset.notMem_empty _)
      | twoCyc _ _ _ _ => have hd := lifted_comp_deg G (hk ▸ P.kind_ok c); have := hd a ha; omega
      | evenCyc _ _ => have hd := lifted_comp_deg G (hk ▸ P.kind_ok c); have := hd a ha; omega
      | oddCyc _ _ => have hd := lifted_comp_deg G (hk ▸ P.kind_ok c); have := hd a ha; omega
      | path vs es =>
        have hok := hk ▸ P.kind_ok c
        have hdeg := lifted_comp_deg G hok
        obtain ⟨ia, hia, ha_eq⟩ := List.mem_iff_getElem.mp ((hok.2.2.2.2.1 a).mp ha)
        obtain ⟨ib, hib, hb_eq⟩ := List.mem_iff_getElem.mp ((hok.2.2.2.2.1 b).mp hb)
        have ha_end : ia = 0 ∨ ia + 1 = vs.length := by have := hdeg ia hia; rw [ha_eq] at this; split_ifs at this; assumption; omega
        have hb_end : ib = 0 ∨ ib + 1 = vs.length := by have := hdeg ib hib; rw [hb_eq] at this; split_ifs at this; assumption; omega
        have hne_i : ia ≠ ib := fun h => hab (ha_eq.symm.trans (by subst h; exact hb_eq))
        have he_in : e ∈ es := (hok.2.2.2.2.2.1 e).mp hec
        obtain ⟨ie, hie, he_eq⟩ := List.mem_iff_getElem.mp he_in
        have hel := hok.2.1; have hl2 := hok.1
        have he_end := hok.2.2.2.2.2.2 ie hie (by omega) (by omega); rw [he_eq, he_e] at he_end
        -- Since `vs[ie]` and `vs[ie+1]` are `{a, b}` = `{vs[0], vs[vs.length - 1]}`, we MUST have `vs.length = 2`!
        have hlen2 : vs.length = 2 := by
          have hinj := List.nodup_iff_injective_getElem.mp hok.2.2.1
          rcases Sym2.eq_iff.mp he_end with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h1i : ia = ie := congrArg Fin.val (hinj (a₁ := ⟨ia, hia⟩) (a₂ := ⟨ie, by omega⟩) (ha_eq.trans h1))
            have h2i : ib = ie + 1 := congrArg Fin.val (hinj (a₁ := ⟨ib, hib⟩) (a₂ := ⟨ie + 1, by omega⟩) (hb_eq.trans h2))
            omega
          · have h1i : ia = ie + 1 := congrArg Fin.val (hinj (a₁ := ⟨ia, hia⟩) (a₂ := ⟨ie + 1, by omega⟩) (ha_eq.trans h1))
            have h2i : ib = ie := congrArg Fin.val (hinj (a₁ := ⟨ib, hib⟩) (a₂ := ⟨ie, by omega⟩) (hb_eq.trans h2))
            omega
        have hes1 : es.length = 1 := by omega
        rcases vs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hlen2
        rcases es with _ | ⟨f, _ | _⟩ <;> simp at hes1
        simp only [List.length_cons, List.length_nil] at hia hib hie ha_end hb_end
        have hf_eq : f = e := by
          have hie0 : ie = 0 := by omega
          subst hie0; exact he_eq
        subst hf_eq
        rcases ha_end with h0 | h1
        · subst h0
          have hib1 : ib = 1 := by omega
          have hx : x = a := by simpa using ha_eq
          have hy : y = b := by subst hib1; simpa using hb_eq
          left; rw [hx, hy]
        · have hia1 : ia = 1 := by omega
          have hib0 : ib = 0 := by omega
          have hx : x = b := by subst hib0; simpa using hb_eq
          have hy : y = a := by subst hia1; simpa using ha_eq
          right; rw [hx, hy]
    have hk1 := hkind_1edge c₁ v₁ v₂ e₁₂ hnd.1.1 hv1_in_c1 hv2_in_c1 he12_c1 he12_e hdeg1_v1 hdeg1_v2
    have hk2 := hkind_1edge c₂ v₃ v₄ e₃₄ hnd.2.2.1 hv3_in_c2 hv4_in_c2 he34_c2 he34_e hdeg1_v3 hdeg1_v4
    have hc12_ne : c₁ ≠ c₂ := fun h => by
      have hv3_c1 : v₃ ∈ P.Vc c₁ := h ▸ hv3_in_c2
      rcases hk1 with hk1' | hk1' <;> have hok := hk1' ▸ P.kind_ok c₁ <;>
        have hmem := (hok.2.2.2.2.1 v₃).mp hv3_c1 <;> simp [Ne.symm hnd.1.2.1, Ne.symm hnd.2.1.1] at hmem
    have hside12 : P.sideC c₁ = P.sideC c₂ := by
      have h1 := P.side_const c₁ v₁ hv1_in_c1
      have h2 := P.side_const c₂ v₃ hv3_in_c2
      have h13 := hsame v₁ (by simp) v₃ (by simp)
      cases hs1 : P.sideC c₁ <;> cases hs2 : P.sideC c₂ <;>
        simp only [hs1, hs2, Bool.false_eq_true, iff_true, iff_false] at h1 h2 ⊢ <;> tauto
    have hpairs : D.PairsWith c₁ c₂ := by
      rw [D.PairsWith_iff]; refine ⟨hc12_ne, hside12, ?_⟩
      rcases hk1 with hk1' | hk1' <;> rcases hk2 with hk2' | hk2' <;> rw [hk1', hk2']
      · left; exact ⟨m₁, hm1_pi, m₂, hm2_pi, hm1_e, hm2_e⟩
      · right; exact ⟨m₁, hm1_pi, m₂, hm2_pi, hm1_e, hm2_e⟩
      · right; exact ⟨m₂, hm2_pi, m₁, hm1_pi, hm2_e, hm1_e⟩
      · left; exact ⟨m₂, hm2_pi, m₁, hm1_pi, hm2_e, hm1_e⟩
    obtain ⟨q, hq1⟩ := (D.tbCover c₁).mp ((D.isTwoBad_iff c₁).mpr ⟨c₂, hpairs⟩)
    rcases D.tbSpec q with ⟨_, _, hVc1, hVc2, hEc1, hEc2, _, _, hm1q_pi, hm2q_pi, _, _, hm1q_e, hm2q_e, he12q_e, he34q_e⟩
    have hEc_c1 : P.Ec c₁ = {e₁₂} := by
      rcases hk1 with hk1' | hk1' <;> (have hok := hk1' ▸ P.kind_ok c₁; ext f; simp [hok.2.2.2.2.2.1 f])
    have hEc_c2 : P.Ec c₂ = {e₃₄} := by
      rcases hk2 with hk2' | hk2' <;> (have hok := hk2' ▸ P.kind_ok c₂; ext f; simp [hok.2.2.2.2.2.1 f])
    -- Moreover `{q.1.1, q.1.2} = {c₁, c₂}` (since `m₁` joins `v₁ ∈ P.Vc c₁` to `v₄ ∈ P.Vc c₂`, and `tbM1/2` join `q.1.1` to `q.1.2`!):
    have hq_other : (c₁ = q.1.1 ∧ c₂ = q.1.2) ∨ (c₁ = q.1.2 ∧ c₂ = q.1.1) := by
      rcases hq1 with h1 | h1
      · left; refine ⟨h1, ?_⟩
        have hv1_q : v₁ ∈ ({D.tbV1 q, D.tbV2 q} : Finset V) := hVc1 ▸ (h1 ▸ hv1_in_c1)
        rcases Finset.mem_insert.mp hv1_q with hv1q | hv1q
        · have heqm : m₁ = D.tbM1 q := hpi_uniq v₁ m₁ hm1_pi (D.tbM1 q) hm1q_pi (hm1_e ▸ Sym2.mem_mk_left _ _) (hv1q ▸ hm1q_e ▸ Sym2.mem_mk_left _ _)
          have hv4_in : v₄ ∈ P.Vc q.1.2 := by
            have hsym := hm1_e.symm.trans (heqm ▸ hm1q_e)
            rw [hv1q] at hsym
            rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨h, _⟩
            · rw [h, hVc2]; simp
            · exact absurd (by rw [hm1q_e, h]; exact Sym2.mk_isDiag_iff.mpr rfl) (hloop (D.tbM1 q))
          exact ((P.mem_Vc_iff ⟨v₄, hvS _ (by simp)⟩ c₂).mp hv4_in_c2).symm.trans ((P.mem_Vc_iff ⟨v₄, hvS _ (by simp)⟩ q.1.2).mp hv4_in)
        · have hv1q' := Finset.mem_singleton.mp hv1q
          have heqm : m₁ = D.tbM2 q := hpi_uniq v₁ m₁ hm1_pi (D.tbM2 q) hm2q_pi (hm1_e ▸ Sym2.mem_mk_left _ _) (hv1q' ▸ hm2q_e ▸ Sym2.mem_mk_left _ _)
          have hv4_in : v₄ ∈ P.Vc q.1.2 := by
            have hsym := hm1_e.symm.trans (heqm ▸ hm2q_e)
            rw [hv1q'] at hsym
            rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨h, _⟩
            · rw [h, hVc2]; simp
            · exact absurd (by rw [hm2q_e, h]; exact Sym2.mk_isDiag_iff.mpr rfl) (hloop (D.tbM2 q))
          exact ((P.mem_Vc_iff ⟨v₄, hvS _ (by simp)⟩ c₂).mp hv4_in_c2).symm.trans ((P.mem_Vc_iff ⟨v₄, hvS _ (by simp)⟩ q.1.2).mp hv4_in)
      · right; refine ⟨h1, ?_⟩
        have hv1_q : v₁ ∈ ({D.tbV3 q, D.tbV4 q} : Finset V) := hVc2 ▸ (h1 ▸ hv1_in_c1)
        rcases Finset.mem_insert.mp hv1_q with hv1q | hv1q
        · have heqm : m₁ = D.tbM2 q := hpi_uniq v₁ m₁ hm1_pi (D.tbM2 q) hm2q_pi (hm1_e ▸ Sym2.mem_mk_left _ _) (hv1q ▸ hm2q_e ▸ Sym2.mem_mk_right _ _)
          have hv4_in : v₄ ∈ P.Vc q.1.1 := by
            have hsym := hm1_e.symm.trans (heqm ▸ hm2q_e)
            rw [hv1q] at hsym
            rcases Sym2.eq_iff.mp hsym with ⟨h, _⟩ | ⟨_, h⟩
            · exact absurd (by rw [hm2q_e, h]; exact Sym2.mk_isDiag_iff.mpr rfl) (hloop (D.tbM2 q))
            · rw [h, hVc1]; simp
          exact ((P.mem_Vc_iff ⟨v₄, hvS _ (by simp)⟩ c₂).mp hv4_in_c2).symm.trans ((P.mem_Vc_iff ⟨v₄, hvS _ (by simp)⟩ q.1.1).mp hv4_in)
        · have hv1q' := Finset.mem_singleton.mp hv1q
          have heqm : m₁ = D.tbM1 q := hpi_uniq v₁ m₁ hm1_pi (D.tbM1 q) hm1q_pi (hm1_e ▸ Sym2.mem_mk_left _ _) (hv1q' ▸ hm1q_e ▸ Sym2.mem_mk_right _ _)
          have hv4_in : v₄ ∈ P.Vc q.1.1 := by
            have hsym := hm1_e.symm.trans (heqm ▸ hm1q_e)
            rw [hv1q'] at hsym
            rcases Sym2.eq_iff.mp hsym with ⟨h, _⟩ | ⟨_, h⟩
            · exact absurd (by rw [hm1q_e, h]; exact Sym2.mk_isDiag_iff.mpr rfl) (hloop (D.tbM1 q))
            · rw [h, hVc1]; simp
          exact ((P.mem_Vc_iff ⟨v₄, hvS _ (by simp)⟩ c₂).mp hv4_in_c2).symm.trans ((P.mem_Vc_iff ⟨v₄, hvS _ (by simp)⟩ q.1.1).mp hv4_in)
    have hE_pair : (e₁₂ = D.tbE12 q ∧ e₃₄ = D.tbE34 q) ∨ (e₁₂ = D.tbE34 q ∧ e₃₄ = D.tbE12 q) := by
      rcases hq_other with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at hEc_c1; rw [h2] at hEc_c2
        left; exact ⟨Finset.singleton_injective (hEc_c1.symm.trans hEc1), Finset.singleton_injective (hEc_c2.symm.trans hEc2)⟩
      · rw [h1] at hEc_c1; rw [h2] at hEc_c2
        right; exact ⟨Finset.singleton_injective (hEc_c1.symm.trans hEc2), Finset.singleton_injective (hEc_c2.symm.trans hEc1)⟩
    have hsw_false : scTbSwap B q = false := by
      by_contra hne; have hsw : scTbSwap B q = true := Bool.eq_true_of_not_eq_false hne
      have he12_in : e₁₂ ∈ scPiSwapIn B := Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, by
        dsimp only [scTbPiIn]; simp only [hsw, ↓reduceIte]; rcases hE_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp⟩
      exact he12 (Finset.mem_union_right _ he12_in)
    have hF1_of : ∀ x ∈ scTbF1 B q, x ∈ scF1 B := fun x hx =>
      Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hx⟩)))))
    have hF2_of : ∀ x ∈ scTbF2 B q, x ∈ scF2 B := fun x hx =>
      Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hx⟩)))))
    cases hb1 : B.tbB1 q
    · have h1 : D.tbE34 q ∈ scF1 B := hF1_of _ (by simp [scTbF1, hsw_false, hb1])
      have h2 : D.tbE12 q ∈ scF2 B := hF2_of _ (by simp [scTbF2, hsw_false, hb1])
      rcases hE_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h1, h2⟩
    · have h1 : D.tbE12 q ∈ scF1 B := hF1_of _ (by simp [scTbF1, hsw_false, hb1])
      have h2 : D.tbE34 q ∈ scF2 B := hF2_of _ (by simp [scTbF2, hsw_false, hb1])
      rcases hE_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩
  · -- Case B: `m₁ ∈ scPiSwapIn B`!
    obtain ⟨q, _, hqI⟩ := Finset.mem_biUnion.mp hm1_in
    dsimp only [scTbPiIn] at hqI; split_ifs at hqI with hsw
    · rcases D.tbSpec q with ⟨_, hndEq, _, _, _, _, _, _, _, _, _, _, hm1q_e, hm2q_e, he12q_e, he34q_e⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndEq
      have hM_pair : (e₁₂ = D.tbM1 q ∧ e₃₄ = D.tbM2 q) ∨ (e₁₂ = D.tbM2 q ∧ e₃₄ = D.tbM1 q) := by
        rcases Finset.mem_insert.mp hqI with rfl | h2
        · have hsym := hm1_e.symm.trans he12q_e
          rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have h1 := sc_int_eq_of_two hopt (Ne.symm hndEq.1.2.1) (he12q_e ▸ Sym2.mem_mk_left _ _) hm1_nc
              (hm1q_e ▸ Sym2.mem_mk_left _ _) (sc_tbM_props D q).2.2.2.2.1 (he12_e ▸ Sym2.mem_mk_left _ _) he12_nc
            have h2 := sc_int_eq_of_two hopt (Ne.symm hndEq.2.1.1) (he12q_e ▸ Sym2.mem_mk_right _ _) hm1_nc
              (hm2q_e ▸ Sym2.mem_mk_left _ _) (sc_tbM_props D q).2.2.2.2.2 (he34_e ▸ Sym2.mem_mk_right _ _) he34_nc
            exact Or.inl ⟨h1.resolve_left hm1_ne_e12.symm, h2.resolve_left hm1_ne_e34.symm⟩
          · have h1 := sc_int_eq_of_two hopt (Ne.symm hndEq.2.1.1) (he12q_e ▸ Sym2.mem_mk_right _ _) hm1_nc
              (hm2q_e ▸ Sym2.mem_mk_left _ _) (sc_tbM_props D q).2.2.2.2.2 (he12_e ▸ Sym2.mem_mk_left _ _) he12_nc
            have h2 := sc_int_eq_of_two hopt (Ne.symm hndEq.1.2.1) (he12q_e ▸ Sym2.mem_mk_left _ _) hm1_nc
              (hm1q_e ▸ Sym2.mem_mk_left _ _) (sc_tbM_props D q).2.2.2.2.1 (he34_e ▸ Sym2.mem_mk_right _ _) he34_nc
            exact Or.inr ⟨h1.resolve_left hm1_ne_e12.symm, h2.resolve_left hm1_ne_e34.symm⟩
        · have h2' := Finset.mem_singleton.mp h2; subst h2'
          have hsym := hm1_e.symm.trans he34q_e
          rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have h1 := sc_int_eq_of_two hopt (Ne.symm hndEq.2.1.2) (he34q_e ▸ Sym2.mem_mk_left _ _) hm1_nc
              (hm2q_e ▸ Sym2.mem_mk_right _ _) (sc_tbM_props D q).2.2.2.2.2 (he12_e ▸ Sym2.mem_mk_left _ _) he12_nc
            have h2 := sc_int_eq_of_two hopt (Ne.symm hndEq.1.2.2) (he34q_e ▸ Sym2.mem_mk_right _ _) hm1_nc
              (hm1q_e ▸ Sym2.mem_mk_right _ _) (sc_tbM_props D q).2.2.2.2.1 (he34_e ▸ Sym2.mem_mk_right _ _) he34_nc
            exact Or.inr ⟨h1.resolve_left hm1_ne_e12.symm, h2.resolve_left hm1_ne_e34.symm⟩
          · have h1 := sc_int_eq_of_two hopt (Ne.symm hndEq.1.2.2) (he34q_e ▸ Sym2.mem_mk_right _ _) hm1_nc
              (hm1q_e ▸ Sym2.mem_mk_right _ _) (sc_tbM_props D q).2.2.2.2.1 (he12_e ▸ Sym2.mem_mk_left _ _) he12_nc
            have h2 := sc_int_eq_of_two hopt (Ne.symm hndEq.2.1.2) (he34q_e ▸ Sym2.mem_mk_left _ _) hm1_nc
              (hm2q_e ▸ Sym2.mem_mk_right _ _) (sc_tbM_props D q).2.2.2.2.2 (he34_e ▸ Sym2.mem_mk_right _ _) he34_nc
            exact Or.inl ⟨h1.resolve_left hm1_ne_e12.symm, h2.resolve_left hm1_ne_e34.symm⟩
      have hF1_of : ∀ x ∈ scTbF1 B q, x ∈ scF1 B := fun x hx =>
        Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hx⟩)))))
      have hF2_of : ∀ x ∈ scTbF2 B q, x ∈ scF2 B := fun x hx =>
        Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hx⟩)))))
      cases hb1 : B.tbB1 q
      · have h1 : D.tbM2 q ∈ scF1 B := hF1_of _ (by simp [scTbF1, hsw, hb1])
        have h2 : D.tbM1 q ∈ scF2 B := hF2_of _ (by simp [scTbF2, hsw, hb1])
        rcases hM_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h1, h2⟩
      · have h1 : D.tbM1 q ∈ scF1 B := hF1_of _ (by simp [scTbF1, hsw, hb1])
        have h2 : D.tbM2 q ∈ scF2 B := hF2_of _ (by simp [scTbF2, hsw, hb1])
        rcases hM_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩
    · exact absurd hqI (Finset.notMem_empty _)

private lemma sc_markedBP_local {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} (hopt : G.OptimalCutMatching hloop π V₁)
    {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) :
    ∀ (side : Bool) (v₁ v₂ v₃ v₄ : V) (m e₁₂ e₂₃ e₃₄ : E),
      [v₁, v₂, v₃, v₄].Nodup → (∀ v ∈ [v₁, v₂, v₃, v₄], v ∈ S) →
      (∀ v ∈ [v₁, v₂, v₃, v₄], (v ∈ V₁) ↔ side = true) →
      m ∈ (π \ scPiSwapOut B) ∪ scPiSwapIn B →
      e₁₂ ∉ (π \ scPiSwapOut B) ∪ scPiSwapIn B →
      e₂₃ ∉ (π \ scPiSwapOut B) ∪ scPiSwapIn B →
      e₃₄ ∉ (π \ scPiSwapOut B) ∪ scPiSwapIn B →
      G.ends m = s(v₁, v₄) → G.ends e₁₂ = s(v₁, v₂) →
      G.ends e₂₃ = s(v₂, v₃) → G.ends e₃₄ = s(v₃, v₄) →
      e₁₂ ∉ scF3 B →
      if side then e₁₂ ∈ scF2 B ∧ e₃₄ ∈ scF2 B ∧ e₂₃ ∈ scF1 B
      else e₁₂ ∈ scF1 B ∧ e₃₄ ∈ scF1 B ∧ e₂₃ ∈ scF2 B := by
  intro side v₁ v₂ v₃ v₄ m e₁₂ e₂₃ e₃₄ hnd hvS hside hm he12 he23 he34 hm_e he12_e he23_e he34_e he12_nF3
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hsame : ∀ a ∈ [v₁, v₂, v₃, v₄], ∀ b ∈ [v₁, v₂, v₃, v₄], (a ∈ V₁) ↔ (b ∈ V₁) :=
    fun a ha b hb => (hside a ha).trans (hside b hb).symm
  have hm_nc : m ∉ G.cutEdges V₁ := sc_not_cut_of_same_side hm_e (hsame v₁ (by simp) v₄ (by simp))
  have he12_nc : e₁₂ ∉ G.cutEdges V₁ := sc_not_cut_of_same_side he12_e (hsame v₁ (by simp) v₂ (by simp))
  have he23_nc : e₂₃ ∉ G.cutEdges V₁ := sc_not_cut_of_same_side he23_e (hsame v₂ (by simp) v₃ (by simp))
  have he34_nc : e₃₄ ∉ G.cutEdges V₁ := sc_not_cut_of_same_side he34_e (hsame v₃ (by simp) v₄ (by simp))
  have hne12_23 : e₁₂ ≠ e₂₃ := fun h => by
    rcases Sym2.eq_iff.mp (he12_e.symm.trans (h ▸ he23_e)) with ⟨h', _⟩ | ⟨h', _⟩
    · exact hnd.1.1 h'
    · exact hnd.1.2.1 h'
  have hne23_34 : e₂₃ ≠ e₃₄ := fun h => by
    rcases Sym2.eq_iff.mp (he23_e.symm.trans (h ▸ he34_e)) with ⟨h', _⟩ | ⟨h', _⟩
    · exact hnd.2.1.1 h'
    · exact hnd.2.1.2 h'
  have hne_m_12 : m ≠ e₁₂ := fun h => by
    rcases Sym2.eq_iff.mp (hm_e.symm.trans (h ▸ he12_e)) with ⟨_, h'⟩ | ⟨h', _⟩
    · exact hnd.2.1.2 h'.symm
    · exact hnd.1.1 h'
  have hne_m_34 : m ≠ e₃₄ := fun h => by
    rcases Sym2.eq_iff.mp (hm_e.symm.trans (h ▸ he34_e)) with ⟨h', _⟩ | ⟨h', _⟩
    · exact hnd.1.2.1 h'
    · exact hnd.1.2.2 h'
  -- None of `e₁₂, e₂₃, e₃₄` can be in `scPiSwapOut B`, hence all 3 are `∉ π`!
  have he12_nout : e₁₂ ∉ scPiSwapOut B := fun hO =>
    sc_no_swap_out_adj hopt B hO (fun h => he23 (Finset.mem_union_right _ h)) (he12_e ▸ Sym2.mem_mk_right _ _) (he23_e ▸ Sym2.mem_mk_left _ _) hne12_23 he23_nc
  have he23_nout : e₂₃ ∉ scPiSwapOut B := fun hO =>
    sc_no_swap_out_adj hopt B hO (fun h => he12 (Finset.mem_union_right _ h)) (he23_e ▸ Sym2.mem_mk_left _ _) (he12_e ▸ Sym2.mem_mk_right _ _) hne12_23.symm he12_nc
  have he34_nout : e₃₄ ∉ scPiSwapOut B := fun hO =>
    sc_no_swap_out_adj hopt B hO (fun h => he23 (Finset.mem_union_right _ h)) (he34_e ▸ Sym2.mem_mk_left _ _) (he23_e ▸ Sym2.mem_mk_right _ _) hne23_34.symm he23_nc
  have he12_npi : e₁₂ ∉ π := fun h => he12 (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, he12_nout⟩))
  have he23_npi : e₂₃ ∉ π := fun h => he23 (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, he23_nout⟩))
  have he34_npi : e₃₄ ∉ π := fun h => he34 (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, he34_nout⟩))
  -- Also `m ∉ scPiSwapIn B`, so `m ∈ π`!
  have hm_pi : m ∈ π := by
    rcases Finset.mem_union.mp hm with h | hm_in
    · exact (Finset.mem_sdiff.mp h).1
    · exfalso
      obtain ⟨q, _, hqI⟩ := Finset.mem_biUnion.mp hm_in
      dsimp only [scTbPiIn] at hqI; split_ifs at hqI with hsw
      · rcases D.tbSpec q with ⟨_, hndEq, _, _, _, _, _, _, _, _, _, _, hm1q_e, hm2q_e, he12q_e, he34q_e⟩
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndEq
        have hex_m : ∃ g ∈ π, v₁ ∈ G.ends g ∧ g ∉ G.cutEdges V₁ ∧ g ≠ m := by
          have hv1m : v₁ ∈ G.ends m := hm_e ▸ Sym2.mem_mk_left _ _
          rcases Finset.mem_insert.mp hqI with rfl | h2
          · rw [he12q_e, Sym2.mem_iff] at hv1m
            rcases hv1m with rfl | rfl
            · exact ⟨D.tbM1 q, (sc_tbM_props D q).1, hm1q_e ▸ Sym2.mem_mk_left _ _, (sc_tbM_props D q).2.2.2.2.1, hndEq.1.2.1⟩
            · exact ⟨D.tbM2 q, (sc_tbM_props D q).2.1, hm2q_e ▸ Sym2.mem_mk_left _ _, (sc_tbM_props D q).2.2.2.2.2, hndEq.2.1.1⟩
          · have h2' := Finset.mem_singleton.mp h2; subst h2'
            rw [he34q_e, Sym2.mem_iff] at hv1m
            rcases hv1m with rfl | rfl
            · exact ⟨D.tbM2 q, (sc_tbM_props D q).2.1, hm2q_e ▸ Sym2.mem_mk_right _ _, (sc_tbM_props D q).2.2.2.2.2, hndEq.2.1.2⟩
            · exact ⟨D.tbM1 q, (sc_tbM_props D q).1, hm1q_e ▸ Sym2.mem_mk_right _ _, (sc_tbM_props D q).2.2.2.2.1, hndEq.1.2.2⟩
        obtain ⟨g, hg_pi, hv1g, hg_nc, hgm⟩ := hex_m
        rcases sc_int_eq_of_two hopt hgm.symm (hm_e ▸ Sym2.mem_mk_left _ _) hm_nc hv1g hg_nc (he12_e ▸ Sym2.mem_mk_left _ _) he12_nc with h | h
        · exact hne_m_12 h.symm
        · exact he12_npi (h ▸ hg_pi)
      · exact absurd hqI (Finset.notMem_empty _)
  -- Hence `e₁₂, e₂₃, e₃₄ ∈ P.H_plus` form an ENTIRE component `c = P.compOf v₁` with `P.kind c = .path [v₁,v₂,v₃,v₄] [e₁₂,e₂₃,e₃₄]` or reversed!
  have mk_Hp : ∀ {e : E} {a b : V}, e ∉ π → e ∉ G.cutEdges V₁ → G.ends e = s(a, b) → a ∈ S → b ∈ S → e ∈ P.H_plus := by
    intro e a b hnpi hnc he ha hb; rw [P.H_plus_eq, P.E_H_eq]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnpi, fun w hw => ?_⟩, hnc⟩
    rw [he, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
  have he12_Hp := mk_Hp he12_npi he12_nc he12_e (hvS _ (by simp)) (hvS _ (by simp))
  have he23_Hp := mk_Hp he23_npi he23_nc he23_e (hvS _ (by simp)) (hvS _ (by simp))
  have he34_Hp := mk_Hp he34_npi he34_nc he34_e (hvS _ (by simp)) (hvS _ (by simp))
  let c := P.compOf ⟨v₁, hvS _ (by simp)⟩
  have hv1_c : v₁ ∈ P.Vc c := (P.mem_Vc_iff _ c).mpr rfl
  have he12_c : e₁₂ ∈ P.Ec c := (P.Ec_mem_iff e₁₂ he12_Hp c).mpr ⟨v₁, he12_e ▸ Sym2.mem_mk_left _ _, hv1_c⟩
  have hv2_c : v₂ ∈ P.Vc c := sc_Ec_in_Vc c he12_c v₂ (he12_e ▸ Sym2.mem_mk_right _ _)
  have he23_c : e₂₃ ∈ P.Ec c := (P.Ec_mem_iff e₂₃ he23_Hp c).mpr ⟨v₂, he23_e ▸ Sym2.mem_mk_left _ _, hv2_c⟩
  have hv3_c : v₃ ∈ P.Vc c := sc_Ec_in_Vc c he23_c v₃ (he23_e ▸ Sym2.mem_mk_right _ _)
  have he34_c : e₃₄ ∈ P.Ec c := (P.Ec_mem_iff e₃₄ he34_Hp c).mpr ⟨v₃, he34_e ▸ Sym2.mem_mk_left _ _, hv3_c⟩
  have hv4_c : v₄ ∈ P.Vc c := sc_Ec_in_Vc c he34_c v₄ (he34_e ▸ Sym2.mem_mk_right _ _)
  -- Degrees of `v₁, v₂, v₃, v₄` in `P.Ec c`: `1, 2, 2, 1`!
  have hd1 : ((P.Ec c).filter fun f => v₁ ∈ G.ends f).card = 1 := by
    have hflt : (P.Ec c).filter (fun f => v₁ ∈ G.ends f) = {e₁₂} := by
      ext f; simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hf, hv⟩ => ?_, fun h => h ▸ ⟨he12_c, he12_e ▸ Sym2.mem_mk_left _ _⟩⟩
      rcases sc_int_eq_of_two hopt hne_m_12 (hm_e ▸ Sym2.mem_mk_left _ _) hm_nc (he12_e ▸ Sym2.mem_mk_left _ _) he12_nc hv (sc_Hplus_props (sc_Ec_Hplus c hf)).2.1 with h | h
      · exact absurd (h ▸ hm_pi) (sc_Hplus_props (sc_Ec_Hplus c hf)).1
      · exact h
    rw [hflt, Finset.card_singleton]
  have hd4 : ((P.Ec c).filter fun f => v₄ ∈ G.ends f).card = 1 := by
    have hflt : (P.Ec c).filter (fun f => v₄ ∈ G.ends f) = {e₃₄} := by
      ext f; simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hf, hv⟩ => ?_, fun h => h ▸ ⟨he34_c, he34_e ▸ Sym2.mem_mk_right _ _⟩⟩
      rcases sc_int_eq_of_two hopt hne_m_34 (hm_e ▸ Sym2.mem_mk_right _ _) hm_nc (he34_e ▸ Sym2.mem_mk_right _ _) he34_nc hv (sc_Hplus_props (sc_Ec_Hplus c hf)).2.1 with h | h
      · exact absurd (h ▸ hm_pi) (sc_Hplus_props (sc_Ec_Hplus c hf)).1
      · exact h
    rw [hflt, Finset.card_singleton]
  have hd2 : ∀ f ∈ P.Ec c, v₂ ∈ G.ends f → f = e₁₂ ∨ f = e₂₃ := fun f hf hv =>
    sc_int_eq_of_two hopt hne12_23 (he12_e ▸ Sym2.mem_mk_right _ _) he12_nc (he23_e ▸ Sym2.mem_mk_left _ _) he23_nc hv (sc_Hplus_props (sc_Ec_Hplus c hf)).2.1
  have hd3 : ∀ f ∈ P.Ec c, v₃ ∈ G.ends f → f = e₂₃ ∨ f = e₃₄ := fun f hf hv =>
    sc_int_eq_of_two hopt hne23_34 (he23_e ▸ Sym2.mem_mk_right _ _) he23_nc (he34_e ▸ Sym2.mem_mk_left _ _) he34_nc hv (sc_Hplus_props (sc_Ec_Hplus c hf)).2.1
  have hkind_bp : P.kind c = .path [v₁, v₂, v₃, v₄] [e₁₂, e₂₃, e₃₄] ∨
      P.kind c = .path [v₄, v₃, v₂, v₁] [e₃₄, e₂₃, e₁₂] := by
    cases hk : P.kind c with
    | iso w => have hok := hk ▸ P.kind_ok c; rw [hok.2] at he12_c; exact absurd he12_c (Finset.notMem_empty _)
    | twoCyc _ _ _ _ => have hd := lifted_comp_deg G (hk ▸ P.kind_ok c); have := hd v₁ hv1_c; omega
    | evenCyc _ _ => have hd := lifted_comp_deg G (hk ▸ P.kind_ok c); have := hd v₁ hv1_c; omega
    | oddCyc _ _ => have hd := lifted_comp_deg G (hk ▸ P.kind_ok c); have := hd v₁ hv1_c; omega
    | path vs es =>
      have hok := hk ▸ P.kind_ok c
      have hdeg := lifted_comp_deg G hok
      have hel := hok.2.1; have hl2 := hok.1
      obtain ⟨i1, hi1, h1_eq⟩ := List.mem_iff_getElem.mp ((hok.2.2.2.2.1 v₁).mp hv1_c)
      obtain ⟨i4, hi4, h4_eq⟩ := List.mem_iff_getElem.mp ((hok.2.2.2.2.1 v₄).mp hv4_c)
      have h1_end : i1 = 0 ∨ i1 + 1 = vs.length := by have := hdeg i1 hi1; rw [h1_eq] at this; split_ifs at this; assumption; omega
      have h4_end : i4 = 0 ∨ i4 + 1 = vs.length := by have := hdeg i4 hi4; rw [h4_eq] at this; split_ifs at this; assumption; omega
      have h14_ne : i1 ≠ i4 := fun h => hnd.1.2.2 (h1_eq.symm.trans (by subst h; exact h4_eq))
      -- Helper: walking along `es[0], es[1], es[2]` from `vs[0]`:
      have hstep : ∀ (k : ℕ) (hk1 : k < es.length) (hk2 : k + 1 < vs.length),
          es[k]'hk1 ∈ P.Ec c ∧ G.ends (es[k]'hk1) = s(vs[k]'(by omega), vs[k + 1]'hk2) := fun k hk1 hk2 =>
        ⟨(hok.2.2.2.2.2.1 _).mpr (List.getElem_mem hk1), hok.2.2.2.2.2.2 k hk1 (by omega) hk2⟩
      have hlen_ge4 : 4 ≤ vs.length := by
        have hsub : ({v₁, v₂, v₃, v₄} : Finset V) ⊆ vs.toFinset := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset] at hx ⊢
          rcases hx with rfl | rfl | rfl | rfl
          · exact (hok.2.2.2.2.1 _).mp hv1_c
          · exact (hok.2.2.2.2.1 _).mp hv2_c
          · exact (hok.2.2.2.2.1 _).mp hv3_c
          · exact (hok.2.2.2.2.1 _).mp hv4_c
        have h4c : ({v₁, v₂, v₃, v₄} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hnd.1.1, hnd.1.2.1, hnd.1.2.2]),
              Finset.card_insert_of_notMem (by simp [hnd.2.1.1, hnd.2.1.2]), Finset.card_pair hnd.2.2.1]
        have := (Finset.card_le_card hsub).trans (by rw [List.toFinset_card_of_nodup hok.2.2.1])
        omega
      have hveq : ∀ {x y a b : V} {f : E}, G.ends f = s(x, y) → G.ends f = s(a, b) → x = a → y = b := by
        intro x y a b f h1 h2 hxa; subst hxa
        rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨_, h⟩ | ⟨_, h'⟩
        · exact h
        · exact absurd (by rw [h1, h']; exact Sym2.mk_isDiag_iff.mpr rfl) (hloop f)
      rcases h1_end with h10 | h1L
      · -- `vs[0] = v₁` and `vs[vs.length - 1] = v₄`!
        have hv0 : vs[0]'(by omega) = v₁ := by subst h10; exact h1_eq
        have he0 : es[0]'(by omega) = e₁₂ := by
          have ⟨hEc0, hend0⟩ := hstep 0 (by omega) (by omega)
          have hflt : (P.Ec c).filter (fun f => v₁ ∈ G.ends f) = {e₁₂} := by
            ext f; simp only [Finset.mem_filter, Finset.mem_singleton]
            refine ⟨fun ⟨hf, hv⟩ => ?_, fun h => h ▸ ⟨he12_c, he12_e ▸ Sym2.mem_mk_left _ _⟩⟩
            rcases sc_int_eq_of_two hopt hne_m_12 (hm_e ▸ Sym2.mem_mk_left _ _) hm_nc (he12_e ▸ Sym2.mem_mk_left _ _) he12_nc hv (sc_Hplus_props (sc_Ec_Hplus c hf)).2.1 with h | h
            · exact absurd (h ▸ hm_pi) (sc_Hplus_props (sc_Ec_Hplus c hf)).1
            · exact h
          exact Finset.mem_singleton.mp (hflt ▸ Finset.mem_filter.mpr ⟨hEc0, by rw [hend0, hv0]; exact Sym2.mem_mk_left _ _⟩)
        have hv1' : vs[1]'(by omega) = v₂ := hveq (hstep 0 (by omega) (by omega)).2 (by rw [he0]; exact he12_e) hv0
        have he1 : es[1]'(by omega) = e₂₃ := by
          have ⟨hEc1, hend1⟩ := hstep 1 (by omega) (by omega)
          rcases hd2 _ hEc1 (by rw [hend1, hv1']; exact Sym2.mem_mk_left _ _) with h | h
          · exfalso; have hf := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hok.2.2.2.1
              (a₁ := ⟨1, by omega⟩) (a₂ := ⟨0, by omega⟩) (h.trans he0.symm)); dsimp at hf; omega
          · exact h
        have hv2' : vs[2]'(by omega) = v₃ := hveq (hstep 1 (by omega) (by omega)).2 (by rw [he1]; exact he23_e) hv1'
        have he2 : es[2]'(by omega) = e₃₄ := by
          have ⟨hEc2, hend2⟩ := hstep 2 (by omega) (by omega)
          rcases hd3 _ hEc2 (by rw [hend2, hv2']; exact Sym2.mem_mk_left _ _) with h | h
          · exfalso; have hf := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hok.2.2.2.1
              (a₁ := ⟨2, by omega⟩) (a₂ := ⟨1, by omega⟩) (h.trans he1.symm)); dsimp at hf; omega
          · exact h
        have hv3' : vs[3]'(by omega) = v₄ := hveq (hstep 2 (by omega) (by omega)).2 (by rw [he2]; exact he34_e) hv2'
        have hi4_eq3 : i4 = 3 := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hok.2.2.1
          (a₁ := ⟨i4, hi4⟩) (a₂ := ⟨3, by omega⟩) (h4_eq.trans hv3'.symm))
        have hlen4 : vs.length = 4 := by omega
        have hes3 : es.length = 3 := by omega
        rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c', _ | ⟨d', _ | _⟩⟩⟩⟩ <;> simp at hlen4
        rcases es with _ | ⟨f1, _ | ⟨f2, _ | ⟨f3, _ | _⟩⟩⟩ <;> simp at hes3
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hv0 hv1' hv2' hv3' he0 he1 he2
        left; rw [hv0, hv1', hv2', hv3', he0, he1, he2]
      · -- `vs[0] = v₄` and `vs[vs.length - 1] = v₁`!
        have hi40 : i4 = 0 := by omega
        have hv0 : vs[0]'(by omega) = v₄ := by subst hi40; exact h4_eq
        have he0 : es[0]'(by omega) = e₃₄ := by
          have ⟨hEc0, hend0⟩ := hstep 0 (by omega) (by omega)
          have hflt : (P.Ec c).filter (fun f => v₄ ∈ G.ends f) = {e₃₄} := by
            ext f; simp only [Finset.mem_filter, Finset.mem_singleton]
            refine ⟨fun ⟨hf, hv⟩ => ?_, fun h => h ▸ ⟨he34_c, he34_e ▸ Sym2.mem_mk_right _ _⟩⟩
            rcases sc_int_eq_of_two hopt hne_m_34 (hm_e ▸ Sym2.mem_mk_right _ _) hm_nc (he34_e ▸ Sym2.mem_mk_right _ _) he34_nc hv (sc_Hplus_props (sc_Ec_Hplus c hf)).2.1 with h | h
            · exact absurd (h ▸ hm_pi) (sc_Hplus_props (sc_Ec_Hplus c hf)).1
            · exact h
          exact Finset.mem_singleton.mp (hflt ▸ Finset.mem_filter.mpr ⟨hEc0, by rw [hend0, hv0]; exact Sym2.mem_mk_left _ _⟩)
        have hv1' : vs[1]'(by omega) = v₃ := hveq (hstep 0 (by omega) (by omega)).2 (by rw [he0]; exact he34_e.trans Sym2.eq_swap) hv0
        have he1 : es[1]'(by omega) = e₂₃ := by
          have ⟨hEc1, hend1⟩ := hstep 1 (by omega) (by omega)
          rcases hd3 _ hEc1 (by rw [hend1, hv1']; exact Sym2.mem_mk_left _ _) with h | h
          · exact h
          · exfalso; have hf := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hok.2.2.2.1
              (a₁ := ⟨1, by omega⟩) (a₂ := ⟨0, by omega⟩) (h.trans he0.symm)); dsimp at hf; omega
        have hv2' : vs[2]'(by omega) = v₂ := hveq (hstep 1 (by omega) (by omega)).2 (by rw [he1]; exact he23_e.trans Sym2.eq_swap) hv1'
        have he2 : es[2]'(by omega) = e₁₂ := by
          have ⟨hEc2, hend2⟩ := hstep 2 (by omega) (by omega)
          rcases hd2 _ hEc2 (by rw [hend2, hv2']; exact Sym2.mem_mk_left _ _) with h | h
          · exact h
          · exfalso; have hf := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hok.2.2.2.1
              (a₁ := ⟨2, by omega⟩) (a₂ := ⟨1, by omega⟩) (h.trans he1.symm)); dsimp at hf; omega
        have hv3' : vs[3]'(by omega) = v₁ := hveq (hstep 2 (by omega) (by omega)).2 (by rw [he2]; exact he12_e.trans Sym2.eq_swap) hv2'
        have hi1_eq3 : i1 = 3 := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hok.2.2.1
          (a₁ := ⟨i1, hi1⟩) (a₂ := ⟨3, by omega⟩) (h1_eq.trans hv3'.symm))
        have hlen4 : vs.length = 4 := by omega
        have hes3 : es.length = 3 := by omega
        rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c', _ | ⟨d', _ | _⟩⟩⟩⟩ <;> simp at hlen4
        rcases es with _ | ⟨f1, _ | ⟨f2, _ | ⟨f3, _ | _⟩⟩⟩ <;> simp at hes3
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hv0 hv1' hv2' hv3' he0 he1 he2
        right; rw [hv0, hv1', hv2', hv3', he0, he1, he2]
  have hbp_c : D.isBadPath c := by
    rw [D.isBadPath_iff]
    rcases hkind_bp with hk | hk <;> rw [hk]
    · exact ⟨m, hm_pi, hm_e⟩
    · exact ⟨m, hm_pi, hm_e.trans Sym2.eq_swap⟩
  have hmk_c : some c = D.markedComp := by
    by_contra hnm
    have hubp : c ∈ D.UnmarkedBPFin := by rw [D.UnmarkedBPFin_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbp_c, hnm⟩
    exact he12_nF3 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hubp, he12_c⟩)))
  have hside_c : P.sideC c = side := by
    have h1 := P.side_const c v₁ hv1_c
    have h2 := hside v₁ (by simp)
    cases hs : P.sideC c <;> cases side <;>
      simp only [hs, Bool.false_eq_true, iff_true, iff_false] at h1 h2 ⊢ <;> tauto
  have hF1_mk : scMarkedF1 D ⊆ scF1 B := fun x hx => Finset.mem_union_right _ (Finset.mem_union_right _ hx)
  have hF2_mk : scMarkedF2 D ⊆ scF2 B := fun x hx => Finset.mem_union_right _ (Finset.mem_union_right _ hx)
  rcases hkind_bp with hk | hk <;>
    cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hside_c ⊢
  · refine ⟨hF1_mk ?_, hF1_mk ?_, hF2_mk ?_⟩ <;>
      simp [scMarkedF1, scMarkedF2, ← hmk_c, hk, hside_c]
  · refine ⟨hF2_mk ?_, hF2_mk ?_, hF1_mk ?_⟩ <;>
      simp [scMarkedF1, scMarkedF2, ← hmk_c, hk, hside_c]
  · refine ⟨hF1_mk ?_, hF1_mk ?_, hF2_mk ?_⟩ <;>
      simp [scMarkedF1, scMarkedF2, ← hmk_c, hk, hside_c]
  · refine ⟨hF2_mk ?_, hF2_mk ?_, hF1_mk ?_⟩ <;>
      simp [scMarkedF1, scMarkedF2, ← hmk_c, hk, hside_c]

private lemma sc_zeroBad_Vc_eq {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} (P : HPlusPartition G hloop π V₁ S) (c : P.Comp)
    {v₁ v₂ v₃ v₄ : V} {e₁₂ e₂₃ e₃₄ e₄₁ : E}
    (hnd : [v₁, v₂, v₃, v₄].Nodup)
    (hv1_c : v₁ ∈ P.Vc c) (hv2_c : v₂ ∈ P.Vc c) (hv3_c : v₃ ∈ P.Vc c) (hv4_c : v₄ ∈ P.Vc c)
    (he12_c : e₁₂ ∈ P.Ec c)
    (he12_e : G.ends e₁₂ = s(v₁, v₂)) (he23_e : G.ends e₂₃ = s(v₂, v₃))
    (he34_e : G.ends e₃₄ = s(v₃, v₄)) (he41_e : G.ends e₄₁ = s(v₄, v₁))
    (hEc_inc : ∀ f ∈ P.Ec c, ∀ u ∈ ({v₁, v₂, v₃, v₄} : Finset V), u ∈ G.ends f →
      f ∈ ({e₁₂, e₂₃, e₃₄, e₄₁} : Finset E)) :
    P.Vc c = {v₁, v₂, v₃, v₄} := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  ext w; constructor
  · intro hw
    have hok := P.kind_ok c
    have hstay : ∀ {a b : V} (f : E), f ∈ P.Ec c → G.ends f = s(a, b) →
        a ∈ ({v₁, v₂, v₃, v₄} : Finset V) → b ∈ ({v₁, v₂, v₃, v₄} : Finset V) := by
      intro a b f hf hab ha
      have hf4 := hEc_inc f hf a ha (hab ▸ Sym2.mem_mk_left _ _)
      have hbf : b ∈ G.ends f := hab ▸ Sym2.mem_mk_right _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf4 ⊢
      rcases hf4 with rfl | rfl | rfl | rfl
      · rw [he12_e, Sym2.mem_iff] at hbf; tauto
      · rw [he23_e, Sym2.mem_iff] at hbf; tauto
      · rw [he34_e, Sym2.mem_iff] at hbf; tauto
      · rw [he41_e, Sym2.mem_iff] at hbf; tauto
    cases hk : P.kind c with
    | iso u => have hok' := hk ▸ hok; rw [hok'.2] at he12_c; exact absurd he12_c (Finset.notMem_empty _)
    | twoCyc u u' f₁ f₂ =>
      have hok' := hk ▸ hok
      have hc2 : (P.Vc c).card ≤ 2 := by rw [hok'.2.2.2.2.1]; exact Finset.card_le_two
      have hsub4 : ({v₁, v₂, v₃, v₄} : Finset V) ⊆ P.Vc c := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have h4c : ({v₁, v₂, v₃, v₄} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hnd.1.1, hnd.1.2.1, hnd.1.2.2]),
            Finset.card_insert_of_notMem (by simp [hnd.2.1.1, hnd.2.1.2]), Finset.card_pair hnd.2.2.1]
      have := (Finset.card_le_card hsub4).trans hc2; omega
    | path vs es =>
      have hok' := hk ▸ hok
      have hel := hok'.2.1; have hl2 := hok'.1
      obtain ⟨i0, hi0, h0_eq⟩ := List.mem_iff_getElem.mp ((hok'.2.2.2.2.1 v₁).mp hv1_c)
      obtain ⟨iw, hiw, hw_eq⟩ := List.mem_iff_getElem.mp ((hok'.2.2.2.2.1 w).mp hw)
      have hup : ∀ (k : ℕ) (hk1 : k < vs.length), i0 ≤ k → vs[k]'hk1 ∈ ({v₁, v₂, v₃, v₄} : Finset V) := by
        intro k; induction k with
        | zero =>
          intro hk1 hle
          have hi00 : i0 = 0 := by omega
          have heq0 : vs[0]'hk1 = v₁ := by subst hi00; exact h0_eq
          rw [heq0]; simp
        | succ k ih =>
          intro hk1 hle
          by_cases heq : i0 = k + 1
          · have heqk : vs[k + 1]'hk1 = v₁ := by subst heq; exact h0_eq
            rw [heqk]; simp
          · exact hstay (es[k]'(by omega)) ((hok'.2.2.2.2.2.1 _).mpr (List.getElem_mem _))
              (hok'.2.2.2.2.2.2 k (by omega) (by omega) hk1) (ih (by omega) (by omega))
      have hdn : ∀ (d : ℕ) (hd : d ≤ i0), vs[i0 - d]'(by omega) ∈ ({v₁, v₂, v₃, v₄} : Finset V) := by
        intro d; induction d with
        | zero => intro _; simp [h0_eq]
        | succ d ih =>
          intro hd
          have hstep_eq : vs[i0 - (d + 1) + 1]'(by omega) = vs[i0 - d]'(by omega) := by congr 1; omega
          have hend := hok'.2.2.2.2.2.2 (i0 - (d + 1)) (by omega) (by omega) (by omega)
          rw [hstep_eq] at hend
          exact hstay (es[i0 - (d + 1)]'(by omega)) ((hok'.2.2.2.2.2.1 _).mpr (List.getElem_mem _))
            (hend.trans Sym2.eq_swap) (ih (by omega))
      by_cases hle : i0 ≤ iw
      · exact hw_eq ▸ hup iw hiw hle
      · have heq : i0 - (i0 - iw) = iw := by omega
        simpa [heq, hw_eq] using hdn (i0 - iw) (by omega)
    | evenCyc vs es =>
      have hok' := hk ▸ hok; have hl4 := hok'.1; have hel := hok'.2.2.1
      obtain ⟨i0, hi0, h0_eq⟩ := List.mem_iff_getElem.mp ((hok'.2.2.2.2.2.1 v₁).mp hv1_c)
      obtain ⟨iw, hiw, hw_eq⟩ := List.mem_iff_getElem.mp ((hok'.2.2.2.2.2.1 w).mp hw)
      have hwalk : ∀ (d : ℕ), vs[(i0 + d) % vs.length]'(Nat.mod_lt _ (by omega)) ∈ ({v₁, v₂, v₃, v₄} : Finset V) := by
        intro d; induction d with
        | zero => simp [Nat.mod_eq_of_lt hi0, h0_eq]
        | succ d ih =>
          set m := (i0 + d) % vs.length
          have hm_lt : m < vs.length := Nat.mod_lt _ (by omega)
          have hstep_mod : (m + 1) % vs.length = (i0 + (d + 1)) % vs.length := by
            dsimp only [m]; rw [Nat.mod_add_mod, Nat.add_assoc]
          have hend := hok'.2.2.2.2.2.2.2 m hm_lt (by omega)
          have := hstay (es[m]'(by omega)) ((hok'.2.2.2.2.2.2.1 _).mpr (List.getElem_mem _)) hend ih
          simpa [hstep_mod] using this
      have hmod : (i0 + (iw + vs.length - i0)) % vs.length = iw := by
        have h1 : i0 + (iw + vs.length - i0) = iw + vs.length := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hiw]
      simpa [hmod, hw_eq] using hwalk (iw + vs.length - i0)
    | oddCyc vs es =>
      have hok' := hk ▸ hok; have hl3 := hok'.1; have hel := hok'.2.2.1
      obtain ⟨i0, hi0, h0_eq⟩ := List.mem_iff_getElem.mp ((hok'.2.2.2.2.2.1 v₁).mp hv1_c)
      obtain ⟨iw, hiw, hw_eq⟩ := List.mem_iff_getElem.mp ((hok'.2.2.2.2.2.1 w).mp hw)
      have hwalk : ∀ (d : ℕ), vs[(i0 + d) % vs.length]'(Nat.mod_lt _ (by omega)) ∈ ({v₁, v₂, v₃, v₄} : Finset V) := by
        intro d; induction d with
        | zero => simp [Nat.mod_eq_of_lt hi0, h0_eq]
        | succ d ih =>
          set m := (i0 + d) % vs.length
          have hm_lt : m < vs.length := Nat.mod_lt _ (by omega)
          have hstep_mod : (m + 1) % vs.length = (i0 + (d + 1)) % vs.length := by
            dsimp only [m]; rw [Nat.mod_add_mod, Nat.add_assoc]
          have hend := hok'.2.2.2.2.2.2.2 m hm_lt (by omega)
          have := hstay (es[m]'(by omega)) ((hok'.2.2.2.2.2.2.1 _).mpr (List.getElem_mem _)) hend ih
          simpa [hstep_mod] using this
      have hmod : (i0 + (iw + vs.length - i0)) % vs.length = iw := by
        have h1 : i0 + (iw + vs.length - i0) = iw + vs.length := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hiw]
      simpa [hmod, hw_eq] using hwalk (iw + vs.length - i0)
  · intro hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption

private lemma sc_zeroBad_local {G : Multigraph V E} {hloop : G.IsLoopless} {π : Finset E}
    {V₁ S : Finset V} (hopt : G.OptimalCutMatching hloop π V₁)
    {P : HPlusPartition G hloop π V₁ S} {D : AuxSetup G hloop π V₁ S P}
    (B : BalancedAuxOutput G hloop π V₁ S P D) :
    ∀ (side : Bool) (v₁ v₂ v₃ v₄ : V) (e₁₂ e₂₃ e₃₄ e₄₁ : E),
      [v₁, v₂, v₃, v₄].Nodup → (∀ v ∈ [v₁, v₂, v₃, v₄], v ∈ S) →
      (∀ v ∈ [v₁, v₂, v₃, v₄], (v ∈ V₁) ↔ side = true) →
      e₁₂ ∉ (π \ scPiSwapOut B) ∪ scPiSwapIn B → e₂₃ ∉ (π \ scPiSwapOut B) ∪ scPiSwapIn B →
      e₃₄ ∉ (π \ scPiSwapOut B) ∪ scPiSwapIn B → e₄₁ ∉ (π \ scPiSwapOut B) ∪ scPiSwapIn B →
      G.ends e₁₂ = s(v₁, v₂) → G.ends e₂₃ = s(v₂, v₃) →
      G.ends e₃₄ = s(v₃, v₄) → G.ends e₄₁ = s(v₄, v₁) →
      e₁₂ ∉ scF3 B →
      ¬ ∃ (x y : V) (ex₁ ex₃ ey₂ ey₄ : E),
        x ∉ [v₁, v₂, v₃, v₄] ∧ y ∉ [v₁, v₂, v₃, v₄] ∧
        G.ends ex₁ = s(x, v₁) ∧ G.ends ex₃ = s(x, v₃) ∧
        G.ends ey₂ = s(y, v₂) ∧ G.ends ey₄ = s(y, v₄) ∧
        (if side then ex₁ ∈ scF1 B ∧ ex₃ ∈ scF1 B ∧ ey₂ ∈ scF1 B ∧ ey₄ ∈ scF1 B
         else ex₁ ∈ scF2 B ∧ ex₃ ∈ scF2 B ∧ ey₂ ∈ scF2 B ∧ ey₄ ∈ scF2 B) := by
  intro side v₁ v₂ v₃ v₄ e₁₂ e₂₃ e₃₄ e₄₁ hnd hvS hside he12 he23 he34 he41 he12_e he23_e he34_e he41_e he12_nF3
  rintro ⟨x, y, ex₁, ex₃, ey₂, ey₄, hx_nm, hy_nm, hex1_e, hex3_e, hey2_e, hey4_e, hF_mem⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hsame : ∀ a ∈ [v₁, v₂, v₃, v₄], ∀ b ∈ [v₁, v₂, v₃, v₄], (a ∈ V₁) ↔ (b ∈ V₁) :=
    fun a ha b hb => (hside a ha).trans (hside b hb).symm
  have he12_nc : e₁₂ ∉ G.cutEdges V₁ := sc_not_cut_of_same_side he12_e (hsame v₁ (by simp) v₂ (by simp))
  have he23_nc : e₂₃ ∉ G.cutEdges V₁ := sc_not_cut_of_same_side he23_e (hsame v₂ (by simp) v₃ (by simp))
  have he34_nc : e₃₄ ∉ G.cutEdges V₁ := sc_not_cut_of_same_side he34_e (hsame v₃ (by simp) v₄ (by simp))
  have he41_nc : e₄₁ ∉ G.cutEdges V₁ := sc_not_cut_of_same_side he41_e (hsame v₄ (by simp) v₁ (by simp))
  have hne12_23 : e₁₂ ≠ e₂₃ := fun h => by
    rcases Sym2.eq_iff.mp (he12_e.symm.trans (h ▸ he23_e)) with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact hnd.1.1 h'; exact hnd.1.2.1 h']
  have hne23_34 : e₂₃ ≠ e₃₄ := fun h => by
    rcases Sym2.eq_iff.mp (he23_e.symm.trans (h ▸ he34_e)) with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact hnd.2.1.1 h'; exact hnd.2.1.2 h']
  have hne34_41 : e₃₄ ≠ e₄₁ := fun h => by
    rcases Sym2.eq_iff.mp (he34_e.symm.trans (h ▸ he41_e)) with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact hnd.2.2.1 h'; exact hnd.1.2.1 h'.symm]
  have hne41_12 : e₄₁ ≠ e₁₂ := fun h => by
    rcases Sym2.eq_iff.mp (he41_e.symm.trans (h ▸ he12_e)) with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact hnd.1.2.2 h'.symm; exact hnd.2.1.2 h'.symm]
  -- All 4 edges are `∉ scPiSwapOut B`, hence `∉ π`, hence in `P.H_plus`!
  have he12_npi : e₁₂ ∉ π := fun h => he12 (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, fun hO =>
    sc_no_swap_out_adj hopt B hO (fun hi => he23 (Finset.mem_union_right _ hi)) (he12_e ▸ Sym2.mem_mk_right _ _) (he23_e ▸ Sym2.mem_mk_left _ _) hne12_23 he23_nc⟩))
  have he23_npi : e₂₃ ∉ π := fun h => he23 (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, fun hO =>
    sc_no_swap_out_adj hopt B hO (fun hi => he12 (Finset.mem_union_right _ hi)) (he23_e ▸ Sym2.mem_mk_left _ _) (he12_e ▸ Sym2.mem_mk_right _ _) hne12_23.symm he12_nc⟩))
  have he34_npi : e₃₄ ∉ π := fun h => he34 (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, fun hO =>
    sc_no_swap_out_adj hopt B hO (fun hi => he23 (Finset.mem_union_right _ hi)) (he34_e ▸ Sym2.mem_mk_left _ _) (he23_e ▸ Sym2.mem_mk_right _ _) hne23_34.symm he23_nc⟩))
  have he41_npi : e₄₁ ∉ π := fun h => he41 (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, fun hO =>
    sc_no_swap_out_adj hopt B hO (fun hi => he34 (Finset.mem_union_right _ hi)) (he41_e ▸ Sym2.mem_mk_left _ _) (he34_e ▸ Sym2.mem_mk_right _ _) hne34_41.symm he34_nc⟩))
  have mk_Hp : ∀ {e : E} {a b : V}, e ∉ π → e ∉ G.cutEdges V₁ → G.ends e = s(a, b) → a ∈ S → b ∈ S → e ∈ P.H_plus := by
    intro e a b hnpi hnc he ha hb; rw [P.H_plus_eq, P.E_H_eq]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnpi, fun w hw => ?_⟩, hnc⟩
    rw [he, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
  have he12_Hp := mk_Hp he12_npi he12_nc he12_e (hvS _ (by simp)) (hvS _ (by simp))
  have he23_Hp := mk_Hp he23_npi he23_nc he23_e (hvS _ (by simp)) (hvS _ (by simp))
  have he34_Hp := mk_Hp he34_npi he34_nc he34_e (hvS _ (by simp)) (hvS _ (by simp))
  have he41_Hp := mk_Hp he41_npi he41_nc he41_e (hvS _ (by simp)) (hvS _ (by simp))
  let c := P.compOf ⟨v₁, hvS _ (by simp)⟩
  have hv1_c : v₁ ∈ P.Vc c := (P.mem_Vc_iff _ c).mpr rfl
  have he12_c : e₁₂ ∈ P.Ec c := (P.Ec_mem_iff e₁₂ he12_Hp c).mpr ⟨v₁, he12_e ▸ Sym2.mem_mk_left _ _, hv1_c⟩
  have hv2_c : v₂ ∈ P.Vc c := sc_Ec_in_Vc c he12_c v₂ (he12_e ▸ Sym2.mem_mk_right _ _)
  have he23_c : e₂₃ ∈ P.Ec c := (P.Ec_mem_iff e₂₃ he23_Hp c).mpr ⟨v₂, he23_e ▸ Sym2.mem_mk_left _ _, hv2_c⟩
  have hv3_c : v₃ ∈ P.Vc c := sc_Ec_in_Vc c he23_c v₃ (he23_e ▸ Sym2.mem_mk_right _ _)
  have he34_c : e₃₄ ∈ P.Ec c := (P.Ec_mem_iff e₃₄ he34_Hp c).mpr ⟨v₃, he34_e ▸ Sym2.mem_mk_left _ _, hv3_c⟩
  have hv4_c : v₄ ∈ P.Vc c := sc_Ec_in_Vc c he34_c v₄ (he34_e ▸ Sym2.mem_mk_right _ _)
  have he41_c : e₄₁ ∈ P.Ec c := (P.Ec_mem_iff e₄₁ he41_Hp c).mpr ⟨v₄, he41_e ▸ Sym2.mem_mk_left _ _, hv4_c⟩
  -- Every vertex `v₁..v₄` already has internal degree 2 in `{e₁₂, e₂₃, e₃₄, e₄₁}`!
  -- Therefore `ex₁, ex₃, ey₂, ey₄` MUST all be cut edges (`∈ scFcutSide B (P.sideC c)`)!
  have hside_c : P.sideC c = side := by
    have h1 := P.side_const c v₁ hv1_c; have h2 := hside v₁ (by simp)
    cases hs : P.sideC c <;> cases side <;>
      simp only [hs, Bool.false_eq_true, iff_true, iff_false] at h1 h2 ⊢ <;> tauto
  have hio := sc_int_in_Hplus_or_out B
  have hsw := sc_swap_props B
  have hto_cut : ∀ {e' : E} {u z : V}, u ∈ [v₁, v₂, v₃, v₄] → z ∉ [v₁, v₂, v₃, v₄] →
      G.ends e' = s(z, u) → (if side then e' ∈ scF1 B else e' ∈ scF2 B) → e' ∈ scFcutSide B (P.sideC c) := by
    intro e' u z hu hz he' hmem
    have hnc_contra : e' ∉ G.cutEdges V₁ → False := fun hnc => by
      have hbad : e' ∈ ({e₁₂, e₂₃, e₃₄, e₄₁} : Finset E) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · rcases sc_int_eq_of_two hopt hne41_12 (he41_e ▸ Sym2.mem_mk_right _ _) he41_nc (he12_e ▸ Sym2.mem_mk_left _ _) he12_nc (he' ▸ Sym2.mem_mk_right _ _) hnc with rfl | rfl <;> simp
        · rcases sc_int_eq_of_two hopt hne12_23 (he12_e ▸ Sym2.mem_mk_right _ _) he12_nc (he23_e ▸ Sym2.mem_mk_left _ _) he23_nc (he' ▸ Sym2.mem_mk_right _ _) hnc with rfl | rfl <;> simp
        · rcases sc_int_eq_of_two hopt hne23_34 (he23_e ▸ Sym2.mem_mk_right _ _) he23_nc (he34_e ▸ Sym2.mem_mk_left _ _) he34_nc (he' ▸ Sym2.mem_mk_right _ _) hnc with rfl | rfl <;> simp
        · rcases sc_int_eq_of_two hopt hne34_41 (he34_e ▸ Sym2.mem_mk_right _ _) he34_nc (he41_e ▸ Sym2.mem_mk_left _ _) he41_nc (he' ▸ Sym2.mem_mk_right _ _) hnc with rfl | rfl <;> simp
      have hz_mem : z ∈ G.ends e' := he' ▸ Sym2.mem_mk_left _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbad
      rcases hbad with rfl | rfl | rfl | rfl
      · rw [he12_e, Sym2.mem_iff] at hz_mem; rcases hz_mem with rfl | rfl <;> exact hz (by simp)
      · rw [he23_e, Sym2.mem_iff] at hz_mem; rcases hz_mem with rfl | rfl <;> exact hz (by simp)
      · rw [he34_e, Sym2.mem_iff] at hz_mem; rcases hz_mem with rfl | rfl <;> exact hz (by simp)
      · rw [he41_e, Sym2.mem_iff] at hz_mem; rcases hz_mem with rfl | rfl <;> exact hz (by simp)
    have hcut : e' ∈ G.cutEdges V₁ := by by_contra hnc; exact hnc_contra hnc
    dsimp only [scFcutSide]; rw [hside_c]
    cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hmem ⊢
    · exact (Finset.mem_union.mp hmem).resolve_right fun hi => by
        rcases hio.2.1 e' hi with hP | hO
        · exact (sc_Hplus_props hP).2.1 hcut
        · exact hsw.2.2.1 e' hO hcut
    · exact (Finset.mem_union.mp hmem).resolve_right fun hi => by
        rcases hio.1 e' hi with hP | hO
        · exact (sc_Hplus_props hP).2.1 hcut
        · exact hsw.2.2.1 e' hO hcut
  have hex1_cut : ex₁ ∈ scFcutSide B (P.sideC c) := hto_cut (by simp) hx_nm hex1_e (by cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hF_mem ⊢ <;> exact hF_mem.1)
  have hex3_cut : ex₃ ∈ scFcutSide B (P.sideC c) := hto_cut (by simp) hx_nm hex3_e (by cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hF_mem ⊢ <;> exact hF_mem.2.1)
  have hey2_cut : ey₂ ∈ scFcutSide B (P.sideC c) := hto_cut (by simp) hy_nm hey2_e (by cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hF_mem ⊢ <;> exact hF_mem.2.2.1)
  have hey4_cut : ey₄ ∈ scFcutSide B (P.sideC c) := hto_cut (by simp) hy_nm hey4_e (by cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hF_mem ⊢ <;> exact hF_mem.2.2.2)
  -- Now show `P.Vc c = {v₁, v₂, v₃, v₄}` and `P.Ec c = {e₁₂, e₂₃, e₃₄, e₄₁}`!
  -- Every `P.Ec c` edge incident to `{v₁, v₂, v₃, v₄}` belongs to `{e₁₂, e₂₃, e₃₄, e₄₁}`, so `P.kind c = .evenCyc [w₁, w₂, w₃, w₄] [f₁, f₂, f₃, f₄]`!
  have hEc_inc : ∀ f ∈ P.Ec c, ∀ u ∈ ({v₁, v₂, v₃, v₄} : Finset V), u ∈ G.ends f → f ∈ ({e₁₂, e₂₃, e₃₄, e₄₁} : Finset E) := by
    intro f hf u hu huf
    have hnc := (sc_Hplus_props (sc_Ec_Hplus c hf)).2.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl | rfl | rfl
    · rcases sc_int_eq_of_two hopt hne41_12 (he41_e ▸ Sym2.mem_mk_right _ _) he41_nc (he12_e ▸ Sym2.mem_mk_left _ _) he12_nc huf hnc with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl rfl
    · rcases sc_int_eq_of_two hopt hne12_23 (he12_e ▸ Sym2.mem_mk_right _ _) he12_nc (he23_e ▸ Sym2.mem_mk_left _ _) he23_nc huf hnc with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rcases sc_int_eq_of_two hopt hne23_34 (he23_e ▸ Sym2.mem_mk_right _ _) he23_nc (he34_e ▸ Sym2.mem_mk_left _ _) he34_nc huf hnc with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · rcases sc_int_eq_of_two hopt hne34_41 (he34_e ▸ Sym2.mem_mk_right _ _) he34_nc (he41_e ▸ Sym2.mem_mk_left _ _) he41_nc huf hnc with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  have hVc_eq : P.Vc c = {v₁, v₂, v₃, v₄} :=
    sc_zeroBad_Vc_eq P c (by simp [hnd]) hv1_c hv2_c hv3_c hv4_c he12_c he12_e he23_e he34_e he41_e hEc_inc
  have hVc_card4 : (P.Vc c).card = 4 := by
    rw [hVc_eq, Finset.card_insert_of_notMem (by simp [hnd.1.1, hnd.1.2.1, hnd.1.2.2]),
        Finset.card_insert_of_notMem (by simp [hnd.2.1.1, hnd.2.1.2]), Finset.card_pair hnd.2.2.1]
  have hEc_eq : P.Ec c = {e₁₂, e₂₃, e₃₄, e₄₁} := by
    ext f; constructor
    · intro hf
      induction hend : G.ends f using Sym2.ind with
      | _ a b => exact hEc_inc f hf a (hVc_eq ▸ sc_Ec_in_Vc c hf a (hend ▸ Sym2.mem_mk_left _ _)) (hend ▸ Sym2.mem_mk_left _ _)
    · intro hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> assumption
  -- Every vertex in `P.Vc c` has degree 2 in `P.Ec c`, so `P.kind c` MUST be `.evenCyc [w₁, w₂, w₃, w₄] [f₁, f₂, f₃, f₄]`!
  have hspec4 : scIsSpec4 B c := by
    cases hk : P.kind c with
    | iso _ => have hok := hk ▸ P.kind_ok c; rw [hok.1, Finset.card_singleton] at hVc_card4; omega
    | twoCyc u w _ _ =>
      have hok := hk ▸ P.kind_ok c; rw [hok.2.2.2.2.1] at hVc_card4
      have := Finset.card_le_two (a := u) (b := w); omega
    | oddCyc vs es =>
      have hok := hk ▸ P.kind_ok c
      have hlen : vs.length = 4 := by
        rw [← List.toFinset_card_of_nodup hok.2.2.2.1]
        have hEq : vs.toFinset = P.Vc c := by ext z; simp [hok.2.2.2.2.2.1 z]
        rw [hEq, hVc_card4]
      have := hok.2.1; omega
    | path vs es =>
      have hok := hk ▸ P.kind_ok c
      have hdeg0 := lifted_comp_deg G hok
      have hdeg := hdeg0 0 (by have := hok.1; omega)
      simp only [true_or, ↓reduceIte] at hdeg
      have hv0_mem : vs[0]'(by have := hok.1; omega) ∈ ({v₁, v₂, v₃, v₄} : Finset V) :=
        hVc_eq ▸ (hok.2.2.2.2.1 _).mpr (List.getElem_mem _)
      -- Every `v_j` has at least 2 distinct incident edges in `P.Ec c` (`{e₁₂, e₂₃, e₃₄, e₄₁}`), contradicting `hdeg = 1`!
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv0_mem
      rcases hv0_mem with h | h | h | h <;> rw [h] at hdeg
      · have hsub : ({e₄₁, e₁₂} : Finset E) ⊆ (P.Ec c).filter (fun f => v₁ ∈ G.ends f) := by
          intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨he41_c, he41_e ▸ Sym2.mem_mk_right _ _⟩
          · exact Finset.mem_filter.mpr ⟨he12_c, he12_e ▸ Sym2.mem_mk_left _ _⟩
        have := (Finset.card_le_card hsub).trans (by rw [hdeg]); rw [Finset.card_pair hne41_12] at this; omega
      · have hsub : ({e₁₂, e₂₃} : Finset E) ⊆ (P.Ec c).filter (fun f => v₂ ∈ G.ends f) := by
          intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨he12_c, he12_e ▸ Sym2.mem_mk_right _ _⟩
          · exact Finset.mem_filter.mpr ⟨he23_c, he23_e ▸ Sym2.mem_mk_left _ _⟩
        have := (Finset.card_le_card hsub).trans (by rw [hdeg]); rw [Finset.card_pair hne12_23] at this; omega
      · have hsub : ({e₂₃, e₃₄} : Finset E) ⊆ (P.Ec c).filter (fun f => v₃ ∈ G.ends f) := by
          intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨he23_c, he23_e ▸ Sym2.mem_mk_right _ _⟩
          · exact Finset.mem_filter.mpr ⟨he34_c, he34_e ▸ Sym2.mem_mk_left _ _⟩
        have := (Finset.card_le_card hsub).trans (by rw [hdeg]); rw [Finset.card_pair hne23_34] at this; omega
      · have hsub : ({e₃₄, e₄₁} : Finset E) ⊆ (P.Ec c).filter (fun f => v₄ ∈ G.ends f) := by
          intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨he34_c, he34_e ▸ Sym2.mem_mk_right _ _⟩
          · exact Finset.mem_filter.mpr ⟨he41_c, he41_e ▸ Sym2.mem_mk_left _ _⟩
        have := (Finset.card_le_card hsub).trans (by rw [hdeg]); rw [Finset.card_pair hne34_41] at this; omega
    | evenCyc vs es =>
      have hok := hk ▸ P.kind_ok c
      have hlen : vs.length = 4 := by
        rw [← List.toFinset_card_of_nodup hok.2.2.2.1]
        have hEq : vs.toFinset = P.Vc c := by ext z; simp [hok.2.2.2.2.2.1 z]
        rw [hEq, hVc_card4]
      have hel : es.length = 4 := hok.2.2.1.trans hlen
      rcases vs with _ | ⟨w₁, _ | ⟨w₂, _ | ⟨w₃, _ | ⟨w₄, _ | _⟩⟩⟩⟩ <;> simp at hlen
      rcases es with _ | ⟨f₁, _ | ⟨f₂, _ | ⟨f₃, _ | ⟨f₄, _ | _⟩⟩⟩⟩ <;> simp at hel
      dsimp only [scIsSpec4]; rw [hk]
      have hndW := hok.2.2.2.1
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndW
      have hw_mem : ∀ z, z ∈ [w₁, w₂, w₃, w₄] ↔ z ∈ [v₁, v₂, v₃, v₄] := fun z => by
        rw [← hok.2.2.2.2.2.1 z, hVc_eq]; simp
      have hx_nw : x ∉ [w₁, w₂, w₃, w₄] := fun h => hx_nm ((hw_mem x).mp h)
      have hy_nw : y ∉ [w₁, w₂, w₃, w₄] := fun h => hy_nm ((hw_mem y).mp h)
      -- Adjacency helper on `{e₁₂, e₂₃, e₃₄, e₄₁}`: `w₁` is adjacent to `w₂` and `w₄`, so `w₁` & `w₃` are opposite in `(v₁, v₂, v₃, v₄)`!
      have hadj : ∀ a b : V, (∃ f ∈ ({e₁₂, e₂₃, e₃₄, e₄₁} : Finset E), G.ends f = s(a, b)) →
          (a = v₁ ∧ (b = v₂ ∨ b = v₄)) ∨ (a = v₂ ∧ (b = v₁ ∨ b = v₃)) ∨
          (a = v₃ ∧ (b = v₂ ∨ b = v₄)) ∨ (a = v₄ ∧ (b = v₁ ∨ b = v₃)) := by
        intro a b ⟨f, hf, hfab⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl | rfl
        · rcases Sym2.eq_iff.mp (hfab.symm.trans he12_e) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, Or.inl rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
        · rcases Sym2.eq_iff.mp (hfab.symm.trans he23_e) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
        · rcases Sym2.eq_iff.mp (hfab.symm.trans he34_e) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))
        · rcases Sym2.eq_iff.mp (hfab.symm.trans he41_e) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))
          · exact Or.inl ⟨rfl, Or.inr rfl⟩
      have hf1_e : G.ends f₁ = s(w₁, w₂) := by simpa using hok.2.2.2.2.2.2.2 0 (by simp) (by simp)
      have hf4_e : G.ends f₄ = s(w₄, w₁) := by simpa using hok.2.2.2.2.2.2.2 3 (by simp) (by simp)
      have hf1_4 : f₁ ∈ ({e₁₂, e₂₃, e₃₄, e₄₁} : Finset E) := hEc_eq ▸ (hok.2.2.2.2.2.2.1 f₁).mpr (by simp)
      have hf4_4 : f₄ ∈ ({e₁₂, e₂₃, e₃₄, e₄₁} : Finset E) := hEc_eq ▸ (hok.2.2.2.2.2.2.1 f₄).mpr (by simp)
      have ha12 := hadj w₁ w₂ ⟨f₁, hf1_4, hf1_e⟩
      have ha14 := hadj w₁ w₄ ⟨f₄, hf4_4, hf4_e.trans Sym2.eq_swap⟩
      have hw3_in : w₃ = v₁ ∨ w₃ = v₂ ∨ w₃ = v₃ ∨ w₃ = v₄ := by
        have h := (hw_mem w₃).mp (by simp); simp at h; exact h
      rcases ha12 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
        rcases ha14 with ⟨h1', h4⟩ | ⟨h1', h4⟩ | ⟨h1', h4⟩ | ⟨h1', h4⟩ <;>
        try first | exact absurd h1' hnd.1.1 | exact absurd h1' hnd.1.2.1 | exact absurd h1' hnd.1.2.2 |
          exact absurd h1'.symm hnd.1.1 | exact absurd h1'.symm hnd.1.2.1 | exact absurd h1'.symm hnd.1.2.2 |
          exact absurd h1' hnd.2.1.1 | exact absurd h1' hnd.2.1.2 | exact absurd h1'.symm hnd.2.1.1 |
          exact absurd h1'.symm hnd.2.1.2 | exact absurd h1' hnd.2.2.1 | exact absurd h1'.symm hnd.2.2.1
      · -- `w₁ = v₁`, `{w₂, w₄} = {v₂, v₄}`, so `w₃ = v₃`!
        rcases h2 with rfl | rfl <;> rcases h4 with rfl | rfl <;> try exact absurd rfl hndW.2.1.2
        · have hw3 : w₃ = v₃ := by
            rcases hw3_in with rfl | rfl | rfl | rfl
            · exact absurd rfl hndW.1.2.1
            · exact absurd rfl hndW.2.1.1
            · rfl
            · exact absurd rfl hndW.2.2.1
          subst hw3; exact ⟨x, y, ex₁, ex₃, ey₂, ey₄, hx_nw, hy_nw, hex1_cut, hex3_cut, hey2_cut, hey4_cut, hex1_e, hex3_e, hey2_e, hey4_e⟩
        · have hw3 : w₃ = v₃ := by
            rcases hw3_in with rfl | rfl | rfl | rfl
            · exact absurd rfl hndW.1.2.1
            · exact absurd rfl hndW.2.2.1
            · rfl
            · exact absurd rfl hndW.2.1.1
          subst hw3; exact ⟨x, y, ex₁, ex₃, ey₄, ey₂, hx_nw, hy_nw, hex1_cut, hex3_cut, hey4_cut, hey2_cut, hex1_e, hex3_e, hey4_e, hey2_e⟩
      · -- `w₁ = v₂`, `{w₂, w₄} = {v₁, v₃}`, so `w₃ = v₄`!
        rcases h2 with rfl | rfl <;> rcases h4 with rfl | rfl <;> try exact absurd rfl hndW.2.1.2
        · have hw3 : w₃ = v₄ := by
            rcases hw3_in with rfl | rfl | rfl | rfl
            · exact absurd rfl hndW.2.1.1
            · exact absurd rfl hndW.1.2.1
            · exact absurd rfl hndW.2.2.1
            · rfl
          subst hw3; exact ⟨y, x, ey₂, ey₄, ex₁, ex₃, hy_nw, hx_nw, hey2_cut, hey4_cut, hex1_cut, hex3_cut, hey2_e, hey4_e, hex1_e, hex3_e⟩
        · have hw3 : w₃ = v₄ := by
            rcases hw3_in with rfl | rfl | rfl | rfl
            · exact absurd rfl hndW.2.2.1
            · exact absurd rfl hndW.1.2.1
            · exact absurd rfl hndW.2.1.1
            · rfl
          subst hw3; exact ⟨y, x, ey₂, ey₄, ex₃, ex₁, hy_nw, hx_nw, hey2_cut, hey4_cut, hex3_cut, hex1_cut, hey2_e, hey4_e, hex3_e, hex1_e⟩
      · -- `w₁ = v₃`, `{w₂, w₄} = {v₂, v₄}`, so `w₃ = v₁`!
        rcases h2 with rfl | rfl <;> rcases h4 with rfl | rfl <;> try exact absurd rfl hndW.2.1.2
        · have hw3 : w₃ = v₁ := by
            rcases hw3_in with rfl | rfl | rfl | rfl
            · rfl
            · exact absurd rfl hndW.2.1.1
            · exact absurd rfl hndW.1.2.1
            · exact absurd rfl hndW.2.2.1
          subst hw3; exact ⟨x, y, ex₃, ex₁, ey₂, ey₄, hx_nw, hy_nw, hex3_cut, hex1_cut, hey2_cut, hey4_cut, hex3_e, hex1_e, hey2_e, hey4_e⟩
        · have hw3 : w₃ = v₁ := by
            rcases hw3_in with rfl | rfl | rfl | rfl
            · rfl
            · exact absurd rfl hndW.2.2.1
            · exact absurd rfl hndW.1.2.1
            · exact absurd rfl hndW.2.1.1
          subst hw3; exact ⟨x, y, ex₃, ex₁, ey₄, ey₂, hx_nw, hy_nw, hex3_cut, hex1_cut, hey4_cut, hey2_cut, hex3_e, hex1_e, hey4_e, hey2_e⟩
      · -- `w₁ = v₄`, `{w₂, w₄} = {v₁, v₃}`, so `w₃ = v₂`!
        rcases h2 with rfl | rfl <;> rcases h4 with rfl | rfl <;> try exact absurd rfl hndW.2.1.2
        · have hw3 : w₃ = v₂ := by
            rcases hw3_in with rfl | rfl | rfl | rfl
            · exact absurd rfl hndW.2.1.1
            · rfl
            · exact absurd rfl hndW.2.2.1
            · exact absurd rfl hndW.1.2.1
          subst hw3; exact ⟨y, x, ey₄, ey₂, ex₁, ex₃, hy_nw, hx_nw, hey4_cut, hey2_cut, hex1_cut, hex3_cut, hey4_e, hey2_e, hex1_e, hex3_e⟩
        · have hw3 : w₃ = v₂ := by
            rcases hw3_in with rfl | rfl | rfl | rfl
            · exact absurd rfl hndW.2.2.1
            · rfl
            · exact absurd rfl hndW.2.1.1
            · exact absurd rfl hndW.1.2.1
          subst hw3; exact ⟨y, x, ey₄, ey₂, ex₃, ex₁, hy_nw, hx_nw, hey4_cut, hey2_cut, hex3_cut, hex1_cut, hey4_e, hey2_e, hex3_e, hex1_e⟩
  exact he12_nF3 (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, by simp [scSpec4F3, hspec4, he12_c]⟩)))

/-- Procedures 1 and 2 on a single connected component `S` of `G \ π`. -/
private theorem single_component_decomp (G : Multigraph V E) (hloop : G.IsLoopless)
    (hreg : G.IsRegularOfDegree 5) {π : Finset E} {V₁ : Finset V}
    (hopt : G.OptimalCutMatching hloop π V₁)
    (S : Finset V) (_hS_ne : S.Nonempty)
    (hS_closed : ∀ e : E, e ∉ π → ∀ u v, G.ends e = s(u, v) → (u ∈ S ↔ v ∈ S))
    (hS_conn : ∀ u ∈ S, ∀ v ∈ S,
      ((G.restrictEdges (G.cutEdges V₁ \ π)).toSimpleGraph (fun e => hloop e.1)).Reachable u v) :
    Nonempty (SingleCompOutput G π V₁ S) := by
  let P := buildHPlusPartition G hloop hreg hopt S hS_closed
  let D := buildAuxSetup G hloop hopt P
  obtain ⟨B⟩ := buildBalancedAux D hS_closed hS_conn
  have hsw := sc_swap_props B
  have hdc := sc_disj_and_cover B
  have hid := sc_int_deg1 B
  have hls := sc_lists_props B
  exact ⟨{
    π_swap_out := scPiSwapOut B, π_swap_in := scPiSwapIn B,
    F₁_S := scF1 B, F₂_S := scF2 B, F₃_S := scF3 B,
    oddCycs := scOddCycs D, badPaths := scBadPaths B, fourCycs := scFourCycs B,
    swap_out_sub_pi := hsw.1, swap_out_in_S := hsw.2.1, swap_out_int := hsw.2.2.1,
    swap_in_npi := hsw.2.2.2.1, swap_in_in_S := hsw.2.2.2.2.1, swap_in_int := hsw.2.2.2.2.2.1,
    swap_deg_eq := hsw.2.2.2.2.2.2,
    F1_in_S := hdc.1, F2_in_S := hdc.2.1, F3_in_S := hdc.2.2.1,
    disj12 := hdc.2.2.2.1, disj13 := hdc.2.2.2.2.1, disj23 := hdc.2.2.2.2.2.1,
    disj_in_F := hdc.2.2.2.2.2.2.1, cover_S := hdc.2.2.2.2.2.2.2.1,
    F1_sub_npi_or_out := hdc.2.2.2.2.2.2.2.2.1,
    F2_sub_npi_or_out := hdc.2.2.2.2.2.2.2.2.2.1,
    F3_sub_npi := hdc.2.2.2.2.2.2.2.2.2.2,
    deg_le2 := fun v hv => (sc_deg_at_v B ⟨v, hv⟩).1,
    int_deg1_F1 := hid.1, int_deg1_F2 := hid.2,
    oddCycs_ok := hls.1, badPaths_ok := hls.2.1, fourCycs_ok := hls.2.2.1,
    oddCycs_disj := hls.2.2.2.1, badPaths_disj := hls.2.2.2.2.1, fourCycs_disj := hls.2.2.2.2.2.1,
    disj_oc_bp := hls.2.2.2.2.2.2.1, disj_oc_fc := hls.2.2.2.2.2.2.2.1, disj_bp_fc := hls.2.2.2.2.2.2.2.2.1,
    F3_cover := hls.2.2.2.2.2.2.2.2.2,
    twoBad_local := sc_twoBad_local hopt B,
    markedBP_local := sc_markedBP_local hopt B,
    zeroBad_local := sc_zeroBad_local hopt B }⟩

end SingleCompAssembly
end SingleComponentDecomp

section Lemma5Proof

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private lemma pairwise_flatMap_of_nodup {α β : Type*} {R : β → β → Prop}
    {l : List α} (hl : l.Nodup) (f : α → List β)
    (hself : ∀ a ∈ l, (f a).Pairwise R)
    (hcross : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, ∀ y ∈ f b, R x y) :
    (l.flatMap f).Pairwise R := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨hself a (List.mem_cons_self ..), ih hl.2
      (fun b hb => hself b (List.mem_cons_of_mem _ hb))
      (fun b hb c hc hbc => hcross b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc) hbc), ?_⟩
    intro x hx y hy
    obtain ⟨b, hb, hyb⟩ := List.mem_flatMap.mp hy
    exact hcross a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb)
      (fun h => hl.1 (h ▸ hb)) x hx y hyb

private lemma pairwise_attach_map {α β : Type*} {R : β → β → Prop} {S : α → α → Prop}
    {l : List α} (hl : l.Pairwise S) (f : {x // x ∈ l} → β)
    (hf : ∀ a b, S a.1 b.1 → R (f a) (f b)) : (l.attach.map f).Pairwise R := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    simp only [List.attach_cons, List.map_cons, List.map_map, List.pairwise_cons, List.mem_map]
    refine ⟨?_, ih hl.2 (fun x => f ⟨x.1, List.mem_cons_of_mem _ x.2⟩) (fun x y h => hf _ _ h)⟩
    rintro _ ⟨b, _, rfl⟩
    exact hf ⟨a, List.mem_cons_self ..⟩ ⟨b.1, List.mem_cons_of_mem _ b.2⟩ (hl.1 b.1 b.2)

/-- **Kostochka's Lemma 5 (1996, pp. 204–207):**
Every finite loopless `5`-regular multigraph `G` with a perfect matching admits a modified
perfect matching `π'`, a vertex bipartition `(V₁, V₁ᶜ)`, and an edge partition `(F₁, F₂, F₃)`
of `E(G) \ π'` satisfying all properties of `Lemma5Decomp`. -/
theorem lemma5_five_regular_decomp (G : Multigraph V E) (hloop : G.IsLoopless)
    (hreg : G.IsRegularOfDegree 5) (π₀ : Finset E) (hπ₀ : G.IsPerfectMatching π₀) :
    ∃ (π' : Finset E) (V₁ : Finset V) (F₁ F₂ F₃ : Finset E),
      Nonempty (Lemma5Decomp G hloop π' V₁ F₁ F₂ F₃) := by
  classical
  obtain ⟨π, V₁, hopt⟩ := lemma4_optimal_cut_matching G hloop hreg π₀ hπ₀
  let G_np : SimpleGraph V := (G.restrictEdges (Finset.univ \ π)).toSimpleGraph (fun e => hloop e.1)
  let Comp := G_np.ConnectedComponent
  let _ : Fintype Comp := Fintype.ofSurjective G_np.connectedComponentMk (fun c => c.exists_rep)
  let _ : DecidableEq Comp := Classical.decEq Comp
  let S (k : Comp) : Finset V := Finset.univ.filter fun v => G_np.connectedComponentMk v = k
  have hS_mem : ∀ (k : Comp) (v : V), v ∈ S k ↔ G_np.connectedComponentMk v = k := by
    intro k v; simp [S]
  have hS_ne : ∀ k : Comp, (S k).Nonempty := fun k => by
    obtain ⟨v, hv⟩ := k.exists_rep
    exact ⟨v, (hS_mem k v).mpr hv⟩
  have hS_disj : ∀ k₁ k₂ : Comp, k₁ ≠ k₂ → Disjoint (S k₁) (S k₂) := by
    intro k₁ k₂ hne; rw [Finset.disjoint_left]; intro v h1 h2
    exact hne (((hS_mem k₁ v).mp h1).symm.trans ((hS_mem k₂ v).mp h2))
  have hS_closed : ∀ (k : Comp) (e : E), e ∉ π → ∀ u v : V, G.ends e = s(u, v) → (u ∈ S k ↔ v ∈ S k) := by
    intro k e hnpi u v he
    have hadj : G_np.Adj u v := ⟨⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnpi⟩⟩, he⟩
    have hmk : G_np.connectedComponentMk u = G_np.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    simp only [hS_mem, hmk]
  have hS_conn : ∀ (k : Comp), ∀ u ∈ S k, ∀ v ∈ S k,
      ((G.restrictEdges (G.cutEdges V₁ \ π)).toSimpleGraph (fun e => hloop e.1)).Reachable u v := by
    intro k u hu v hv
    have hreach : G_np.Reachable u v :=
      SimpleGraph.ConnectedComponent.eq.mp (((hS_mem k u).mp hu).trans ((hS_mem k v).mp hv).symm)
    exact (hopt.same_comp u v).mp hreach
  let out (k : Comp) : SingleCompOutput G π V₁ (S k) :=
    (single_component_decomp G hloop hreg hopt (S k) (hS_ne k) (hS_closed k) (hS_conn k)).some
  -- Helper: any edge whose endpoints lie in both `S k₁` and `S k₂` forces `k₁ = k₂`.
  have hcomp_eq_of_in_S : ∀ {k₁ k₂ : Comp} {e : E},
      (∀ w ∈ G.ends e, w ∈ S k₁) → (∀ w ∈ G.ends e, w ∈ S k₂) → k₁ = k₂ := by
    intro k₁ k₂ e h1 h2
    induction he : G.ends e using Sym2.ind with
    | _ u v =>
      have hu1 : u ∈ S k₁ := h1 u (he ▸ Sym2.mem_mk_left u v)
      have hu2 : u ∈ S k₂ := h2 u (he ▸ Sym2.mem_mk_left u v)
      exact ((hS_mem k₁ u).mp hu1).symm.trans ((hS_mem k₂ u).mp hu2)
  have hfilter_biUnion_eq : ∀ (A : Comp → Finset E),
      (∀ k, ∀ e ∈ A k, ∀ w ∈ G.ends e, w ∈ S k) →
      ∀ (k : Comp) (v : V), v ∈ S k →
        ((Finset.univ.biUnion A).filter fun e => v ∈ G.ends e) = (A k).filter fun e => v ∈ G.ends e := by
    intro A hA k v hv
    ext e; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨k', hek'⟩, hve⟩
      have hvk' : v ∈ S k' := hA k' e hek' v hve
      have hkk' : k' = k := ((hS_mem k' v).mp hvk').symm.trans ((hS_mem k v).mp hv)
      exact ⟨hkk' ▸ hek', hve⟩
    · rintro ⟨hek, hve⟩; exact ⟨⟨k, hek⟩, hve⟩
  have hmem_biUnion_of_in_S : ∀ (A : Comp → Finset E),
      (∀ k, ∀ e ∈ A k, ∀ w ∈ G.ends e, w ∈ S k) →
      ∀ (k : Comp) (e : E), (∀ w ∈ G.ends e, w ∈ S k) →
        (e ∈ Finset.univ.biUnion A ↔ e ∈ A k) := by
    intro A hA k e heS
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k', hek'⟩
      have hkk' : k' = k := hcomp_eq_of_in_S (hA k' e hek') heS
      exact hkk' ▸ hek'
    · intro hek; exact ⟨k, hek⟩
  let swapOut : Finset E := Finset.univ.biUnion fun k => (out k).π_swap_out
  let swapIn : Finset E := Finset.univ.biUnion fun k => (out k).π_swap_in
  let π' : Finset E := (π \ swapOut) ∪ swapIn
  let F₁ : Finset E := Finset.univ.biUnion fun k => (out k).F₁_S
  let F₂ : Finset E := Finset.univ.biUnion fun k => (out k).F₂_S
  let F₃ : Finset E := Finset.univ.biUnion fun k => (out k).F₃_S
  have hswapOut_sub_pi : swapOut ⊆ π := by
    intro e he; obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp he
    exact (out k).swap_out_sub_pi hk
  have hswapOut_int : ∀ e ∈ swapOut, e ∉ G.cutEdges V₁ := by
    intro e he; obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp he
    exact (out k).swap_out_int e hk
  have hswapIn_npi : ∀ e ∈ swapIn, e ∉ π := by
    intro e he; obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp he
    exact (out k).swap_in_npi e hk
  have hswapIn_int : ∀ e ∈ swapIn, e ∉ G.cutEdges V₁ := by
    intro e he; obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp he
    exact (out k).swap_in_int e hk
  have hswap_disj : Disjoint (π \ swapOut) swapIn := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact hswapIn_npi e h2 (Finset.mem_sdiff.mp h1).1
  have hswapOut_disj_in : Disjoint swapOut swapIn := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact hswapIn_npi e h2 (hswapOut_sub_pi h1)
  -- Local `π'` equivalence on any edge inside `S k`:
  have hpi'_local : ∀ (k : Comp) (e : E), (∀ w ∈ G.ends e, w ∈ S k) →
      (e ∈ π' ↔ e ∈ (π \ (out k).π_swap_out) ∪ (out k).π_swap_in) := by
    intro k e heS
    simp only [π', swapOut, swapIn, Finset.mem_union, Finset.mem_sdiff,
      hmem_biUnion_of_in_S (fun k' => (out k').π_swap_out) (fun k' => (out k').swap_out_in_S) k e heS,
      hmem_biUnion_of_in_S (fun k' => (out k').π_swap_in) (fun k' => (out k').swap_in_in_S) k e heS]
  -- Every edge `e ∉ π'` has both endpoints in the same `S k`!
  have hnpi'_same_comp : ∀ (e : E), e ∉ π' → ∀ u v : V, G.ends e = s(u, v) →
      G_np.connectedComponentMk u = G_np.connectedComponentMk v := by
    intro e hnpi' u v he
    by_cases hpi : e ∈ π
    · have hout : e ∈ swapOut := by
        by_contra hnout
        exact hnpi' (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hpi, hnout⟩))
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hout
      have hu := (hS_mem k u).mp ((out k).swap_out_in_S e hk u (he ▸ Sym2.mem_mk_left u v))
      have hv := (hS_mem k v).mp ((out k).swap_out_in_S e hk v (he ▸ Sym2.mem_mk_right u v))
      exact hu.trans hv.symm
    · have hadj : G_np.Adj u v := ⟨⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpi⟩⟩, he⟩
      exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
  -- Helper: `G.cutEdges V₁ \ π' = G.cutEdges V₁ \ π`.
  have hcut_diff_eq : G.cutEdges V₁ \ π' = G.cutEdges V₁ \ π := by
    ext e; simp only [Finset.mem_sdiff, π', Finset.mem_union]
    constructor
    · rintro ⟨hcut, hn⟩
      refine ⟨hcut, fun hpi => hn (Or.inl ⟨hpi, fun hout => hswapOut_int e hout hcut⟩)⟩
    · rintro ⟨hcut, hnpi⟩
      refine ⟨hcut, fun h => ?_⟩
      rcases h with ⟨hpi, _⟩ | hin
      · exact hnpi hpi
      · exact hswapIn_int e hin hcut
  -- Prove `OptimalCutMatching G hloop π' V₁`!
  have hpi'_pm : G.IsPerfectMatching π' := by
    intro v
    set k := G_np.connectedComponentMk v
    have hvk : v ∈ S k := (hS_mem k v).mpr rfl
    have h1 : (π.filter fun e => v ∈ G.ends e).card = 1 := by
      have h0 := hopt.pm v; convert h0
    have hdeg_out : (swapOut.filter fun e => v ∈ G.ends e).card =
        (swapIn.filter fun e => v ∈ G.ends e).card := by
      rw [hfilter_biUnion_eq (fun k' => (out k').π_swap_out) (fun k' => (out k').swap_out_in_S) k v hvk,
          hfilter_biUnion_eq (fun k' => (out k').π_swap_in) (fun k' => (out k').swap_in_in_S) k v hvk]
      exact ((out k).swap_deg_eq v).symm
    have hsub_f : (swapOut.filter fun e => v ∈ G.ends e) ⊆ (π.filter fun e => v ∈ G.ends e) :=
      Finset.filter_subset_filter _ hswapOut_sub_pi
    have hsd : ((π \ swapOut).filter fun e => v ∈ G.ends e) =
        (π.filter fun e => v ∈ G.ends e) \ (swapOut.filter fun e => v ∈ G.ends e) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
    have huf : (π'.filter fun e => v ∈ G.ends e) =
        ((π \ swapOut).filter fun e => v ∈ G.ends e) ∪ (swapIn.filter fun e => v ∈ G.ends e) := by
      ext e; simp only [π', Finset.mem_filter, Finset.mem_union]; tauto
    have hres : (π'.filter fun e => v ∈ G.ends e).card = 1 := by
      rw [huf, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hswap_disj),
          hsd, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_f]
      have hle := Finset.card_le_card hsub_f
      omega
    convert hres
  have hopt' : G.OptimalCutMatching hloop π' V₁ := by
    refine ⟨hpi'_pm, hopt.deg1, hopt.deg2, ?_, ?_⟩
    · intro u v; constructor
      · intro hreach
        obtain ⟨p⟩ := hreach
        have hcomp_eq : ∀ {a b : V},
            ((G.restrictEdges (Finset.univ \ π')).toSimpleGraph (fun e => hloop e.1)).Walk a b →
            G_np.connectedComponentMk a = G_np.connectedComponentMk b := by
          intro a b q
          induction q with
          | nil => rfl
          | @cons a b c hab _ ih =>
            obtain ⟨⟨e, he⟩, hends⟩ := hab
            exact (hnpi'_same_comp e (Finset.mem_sdiff.mp he).2 a b hends).trans ih
        have hgnp : G_np.Reachable u v :=
          SimpleGraph.ConnectedComponent.eq.mp (hcomp_eq p)
        have hcut_r := (hopt.same_comp u v).mp hgnp
        rw [hcut_diff_eq]; exact hcut_r
      · intro hreach
        obtain ⟨p⟩ := hreach
        have hlift : ∀ {a b : V},
            ((G.restrictEdges (G.cutEdges V₁ \ π')).toSimpleGraph (fun e => hloop e.1)).Walk a b →
            ((G.restrictEdges (Finset.univ \ π')).toSimpleGraph (fun e => hloop e.1)).Reachable a b := by
          intro a b q
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a b c hab _ ih =>
            obtain ⟨⟨e, he⟩, hends⟩ := hab
            have hadj : ((G.restrictEdges (Finset.univ \ π')).toSimpleGraph (fun e => hloop e.1)).Adj a b :=
              ⟨⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp he).2⟩⟩, hends⟩
            exact hadj.reachable.trans ih
        exact hlift p
    · intro e hnpi' v₁ v₂ he hv₁ hv₂
      have he_cut : e ∈ G.cutEdges V₁ := (G.mem_cutEdges V₁ e).mpr ⟨v₁, v₂, he, hv₁, hv₂⟩
      have hnpi : e ∉ π := by
        have hmem : e ∈ G.cutEdges V₁ \ π' := Finset.mem_sdiff.mpr ⟨he_cut, hnpi'⟩
        rw [hcut_diff_eq] at hmem; exact (Finset.mem_sdiff.mp hmem).2
      -- At any `v`, internal degree in `E \ π'` equals internal degree in `E \ π`!
      have hint_deg_eq : ∀ (v : V) (Pside : V → Prop) [DecidablePred Pside],
          (∀ f : E, v ∈ G.ends f → f ∉ G.cutEdges V₁ → ∀ w ∈ G.ends f, Pside w) →
          (Finset.univ.filter fun f : E => f ∉ π' ∧ v ∈ G.ends f ∧ ∀ w ∈ G.ends f, Pside w).card =
          (Finset.univ.filter fun f : E => f ∉ π ∧ v ∈ G.ends f ∧ ∀ w ∈ G.ends f, Pside w).card := by
        intro v Pside _ hPside
        set k := G_np.connectedComponentMk v
        have hvk : v ∈ S k := (hS_mem k v).mpr rfl
        let A_pi : Finset E := Finset.univ.filter fun f => f ∉ π ∧ v ∈ G.ends f ∧ ∀ w ∈ G.ends f, Pside w
        let A_pi' : Finset E := Finset.univ.filter fun f => f ∉ π' ∧ v ∈ G.ends f ∧ ∀ w ∈ G.ends f, Pside w
        let O_v : Finset E := swapOut.filter fun f => v ∈ G.ends f
        let I_v : Finset E := swapIn.filter fun f => v ∈ G.ends f
        have hOI_eq : O_v.card = I_v.card := by
          dsimp only [O_v, I_v]
          rw [hfilter_biUnion_eq (fun k' => (out k').π_swap_out) (fun k' => (out k').swap_out_in_S) k v hvk,
              hfilter_biUnion_eq (fun k' => (out k').π_swap_in) (fun k' => (out k').swap_in_in_S) k v hvk]
          exact ((out k).swap_deg_eq v).symm
        have hI_sub : I_v ⊆ A_pi := by
          intro f hf; obtain ⟨hin, hvf⟩ := Finset.mem_filter.mp hf
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hswapIn_npi f hin, hvf, hPside f hvf (hswapIn_int f hin)⟩
        have hO_disj : Disjoint (A_pi \ I_v) O_v := by
          rw [Finset.disjoint_left]; intro f h1 h2
          exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2.1
            (hswapOut_sub_pi (Finset.mem_filter.mp h2).1)
        have hEq : A_pi' = (A_pi \ I_v) ∪ O_v := by
          ext f; simp only [A_pi', A_pi, I_v, O_v, π', Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hn, hvf, hside⟩
            by_cases hpi : f ∈ π
            · right
              have hout : f ∈ swapOut := by
                by_contra hnout; exact hn (Or.inl ⟨hpi, hnout⟩)
              exact ⟨hout, hvf⟩
            · left
              exact ⟨⟨hpi, hvf, hside⟩, fun ⟨hin, _⟩ => hn (Or.inr hin)⟩
          · rintro (⟨⟨hnpi_f, hvf, hside⟩, hni⟩ | ⟨hout, hvf⟩)
            · refine ⟨fun h => ?_, hvf, hside⟩
              rcases h with ⟨hpi, _⟩ | hin
              · exact hnpi_f hpi
              · exact hni ⟨hin, hvf⟩
            · refine ⟨fun h => ?_, hvf, hPside f hvf (hswapOut_int f hout)⟩
              rcases h with ⟨_, hnout⟩ | hin
              · exact hnout hout
              · exact hswapIn_npi f hin (hswapOut_sub_pi hout)
        change A_pi'.card = A_pi.card
        rw [hEq, Finset.card_union_of_disjoint hO_disj, Finset.card_sdiff,
            Finset.inter_eq_left.mpr hI_sub]
        have hle := Finset.card_le_card hI_sub
        omega
      have hP1 : ∀ f : E, v₁ ∈ G.ends f → f ∉ G.cutEdges V₁ → ∀ w ∈ G.ends f, w ∈ V₁ := by
        intro f hf hnc w hw
        obtain ⟨u, hu⟩ := G.ends_eq_otherEnd_any hf
        rw [hu, Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact hv₁
        · by_contra hnw; exact hnc ((G.mem_cutEdges V₁ f).mpr ⟨v₁, w, hu, hv₁, hnw⟩)
      have hP2 : ∀ f : E, v₂ ∈ G.ends f → f ∉ G.cutEdges V₁ → ∀ w ∈ G.ends f, w ∉ V₁ := by
        intro f hf hnc w hw
        obtain ⟨u, hu⟩ := G.ends_eq_otherEnd_any hf
        rw [hu, Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact hv₂
        · intro hw1; exact hnc ((G.mem_cutEdges V₁ f).mpr ⟨w, v₂, hu.trans Sym2.eq_swap, hw1, hv₂⟩)
      rw [hint_deg_eq v₁ (· ∈ V₁) hP1, hint_deg_eq v₂ (· ∉ V₁) hP2]
      exact hopt.no_deg2_cross e hnpi v₁ v₂ he hv₁ hv₂
  -- Global disjointness and cover for `(π', F₁, F₂, F₃)`:
  have hdisj12 : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨k₁, _, he1⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨k₂, _, he2⟩ := Finset.mem_biUnion.mp h2
    have hkk := hcomp_eq_of_in_S ((out k₁).F1_in_S e he1) ((out k₂).F2_in_S e he2)
    subst hkk; exact Finset.disjoint_left.mp (out k₁).disj12 he1 he2
  have hdisj13 : Disjoint F₁ F₃ := by
    rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨k₁, _, he1⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨k₂, _, he2⟩ := Finset.mem_biUnion.mp h2
    have hkk := hcomp_eq_of_in_S ((out k₁).F1_in_S e he1) ((out k₂).F3_in_S e he2)
    subst hkk; exact Finset.disjoint_left.mp (out k₁).disj13 he1 he2
  have hdisj23 : Disjoint F₂ F₃ := by
    rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨k₁, _, he1⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨k₂, _, he2⟩ := Finset.mem_biUnion.mp h2
    have hkk := hcomp_eq_of_in_S ((out k₁).F2_in_S e he1) ((out k₂).F3_in_S e he2)
    subst hkk; exact Finset.disjoint_left.mp (out k₁).disj23 he1 he2
  have hdisj_pi : Disjoint π' (F₁ ∪ F₂ ∪ F₃) := by
    rw [Finset.disjoint_left]; intro e hpi' hF
    have he_k : ∃ k : Comp, e ∈ (out k).F₁_S ∪ (out k).F₂_S ∪ (out k).F₃_S ∧
        (∀ w ∈ G.ends e, w ∈ S k) := by
      rcases Finset.mem_union.mp hF with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · obtain ⟨k, _, he1⟩ := Finset.mem_biUnion.mp h1
          exact ⟨k, Finset.mem_union_left _ (Finset.mem_union_left _ he1), (out k).F1_in_S e he1⟩
        · obtain ⟨k, _, he2⟩ := Finset.mem_biUnion.mp h2
          exact ⟨k, Finset.mem_union_left _ (Finset.mem_union_right _ he2), (out k).F2_in_S e he2⟩
      · obtain ⟨k, _, he3⟩ := Finset.mem_biUnion.mp h3
        exact ⟨k, Finset.mem_union_right _ he3, (out k).F3_in_S e he3⟩
    obtain ⟨k, hFk, heS⟩ := he_k
    have hpi_loc := (hpi'_local k e heS).mp hpi'
    rcases Finset.mem_union.mp hpi_loc with hpi_ns | hin
    · obtain ⟨hpi, hnout⟩ := Finset.mem_sdiff.mp hpi_ns
      rcases Finset.mem_union.mp hFk with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · rcases (out k).F1_sub_npi_or_out e h1 with hn | ho; exact hn hpi; exact hnout ho
        · rcases (out k).F2_sub_npi_or_out e h2 with hn | ho; exact hn hpi; exact hnout ho
      · exact (out k).F3_sub_npi e h3 hpi
    · exact Finset.disjoint_left.mp (out k).disj_in_F hin hFk
  have hcover : π' ∪ F₁ ∪ F₂ ∪ F₃ = Finset.univ := by
    ext e; simp only [Finset.mem_univ, iff_true]
    by_cases hpi' : e ∈ π'
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hpi'))
    · induction he : G.ends e using Sym2.ind with
      | _ u v =>
        set k := G_np.connectedComponentMk u
        have hvk : G_np.connectedComponentMk v = k := (hnpi'_same_comp e hpi' u v he).symm
        have heS : ∀ w ∈ G.ends e, w ∈ S k := by
          intro w hw; rw [he, Sym2.mem_iff] at hw
          rcases hw with hw | hw <;> rw [hw]
          · exact (hS_mem k u).mpr rfl
          · exact (hS_mem k v).mpr hvk
        have hmem_rhs : e ∈ (Finset.univ.filter fun e' => e' ∉ π ∧ ∀ w ∈ G.ends e', w ∈ S k) ∪ (out k).π_swap_out := by
          by_cases hpi : e ∈ π
          · exact Finset.mem_union_right _ (by
              have hloc : e ∉ (π \ (out k).π_swap_out) ∪ (out k).π_swap_in := fun h => hpi' ((hpi'_local k e heS).mpr h)
              by_contra hnout; exact hloc (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hpi, hnout⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi, heS⟩)
        rw [← (out k).cover_S] at hmem_rhs
        rcases Finset.mem_union.mp hmem_rhs with h12i | h3
        · rcases Finset.mem_union.mp h12i with h1i | h2
          · rcases Finset.mem_union.mp h1i with hin | h1
            · exact absurd ((hpi'_local k e heS).mpr (Finset.mem_union_right _ hin)) hpi'
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, h1⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, h3⟩)
  -- Helper: global `subDegree` in `F_i` at `v ∈ S k` equals local `subDegree` in `(out k).F_i_S`!
  have hsubDeg_F1 : ∀ (k : Comp) (v : V), v ∈ S k → G.subDegree F₁ v = G.subDegree (out k).F₁_S v := by
    intro k v hv; simp only [G.subDegree_eq_card_filter]
    rw [hfilter_biUnion_eq (fun k' => (out k').F₁_S) (fun k' => (out k').F1_in_S) k v hv]
  have hsubDeg_F2 : ∀ (k : Comp) (v : V), v ∈ S k → G.subDegree F₂ v = G.subDegree (out k).F₂_S v := by
    intro k v hv; simp only [G.subDegree_eq_card_filter]
    rw [hfilter_biUnion_eq (fun k' => (out k').F₂_S) (fun k' => (out k').F2_in_S) k v hv]
  have hsubDeg_F3 : ∀ (k : Comp) (v : V), v ∈ S k → G.subDegree F₃ v = G.subDegree (out k).F₃_S v := by
    intro k v hv; simp only [G.subDegree_eq_card_filter]
    rw [hfilter_biUnion_eq (fun k' => (out k').F₃_S) (fun k' => (out k').F3_in_S) k v hv]
  -- Lift raw `F₃` structures per component into global `BadOddCycle`, `BadPath`, `SpecialFourCycle` lists!
  let liftOC (k : Comp) : List (BadOddCycle G V₁ π' F₃) :=
    (out k).oddCycs.attach.map fun ⟨C, hC⟩ =>
      have hok := (out k).oddCycs_ok C hC
      { side := C.side, vs := C.vs, es := C.es,
        vs_nodup := hok.1, es_nodup := hok.2.1,
        len_ge := hok.2.2.1, len_odd := hok.2.2.2.1, len_eq := hok.2.2.2.2.1,
        vs_side := hok.2.2.2.2.2.2.1,
        es_in_F3 := fun e he => Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hok.2.2.2.2.2.2.2.1 e he⟩,
        es_not_pi := fun e he hpi' =>
          Finset.disjoint_left.mp hdisj_pi hpi'
            (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hok.2.2.2.2.2.2.2.1 e he⟩)),
        ends_ok := fun i hi => hok.2.2.2.2.2.2.2.2.2.1 i hi (by have := hok.2.2.2.2.1; omega) }
  let liftBP (k : Comp) : List (BadPath G V₁ π' F₁ F₂ F₃) :=
    (out k).badPaths.attach.map fun ⟨P, hP⟩ =>
      have hok := (out k).badPaths_ok P hP
      have hv1S : P.v₁ ∈ S k := hok.2.2.1 P.v₁ (by simp)
      have hv2S : P.v₂ ∈ S k := hok.2.2.1 P.v₂ (by simp)
      have hv3S : P.v₃ ∈ S k := hok.2.2.1 P.v₃ (by simp)
      have hv4S : P.v₄ ∈ S k := hok.2.2.1 P.v₄ (by simp)
      have he41S : ∀ w ∈ G.ends P.e₄₁, w ∈ S k := by
        intro w hw; rw [hok.2.2.2.2.2.2.2.1, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
      { side := P.side, v₁ := P.v₁, v₂ := P.v₂, v₃ := P.v₃, v₄ := P.v₄,
        e₁₂ := P.e₁₂, e₂₃ := P.e₂₃, e₃₄ := P.e₃₄, e₄₁ := P.e₄₁,
        nodup := hok.1, edges_nodup := hok.2.1, v_side := hok.2.2.2.1,
        e₁₂_ends := hok.2.2.2.2.1, e₂₃_ends := hok.2.2.2.2.2.1,
        e₃₄_ends := hok.2.2.2.2.2.2.1, e₄₁_ends := hok.2.2.2.2.2.2.2.1,
        e₁₂_F3 := Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hok.2.2.2.2.2.2.2.2.1⟩,
        e₂₃_F3 := Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hok.2.2.2.2.2.2.2.2.2.1⟩,
        e₃₄_F3 := Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hok.2.2.2.2.2.2.2.2.2.2.1⟩,
        e₄₁_pi := (hpi'_local k P.e₄₁ he41S).mpr
          (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
            ⟨hok.2.2.2.2.2.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)),
        deg_v1 := by
          rw [hsubDeg_F1 k P.v₁ hv1S, hsubDeg_F2 k P.v₁ hv1S]
          exact hok.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        deg_v2 := by
          rw [hsubDeg_F1 k P.v₂ hv2S, hsubDeg_F2 k P.v₂ hv2S]
          exact ⟨hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
        deg_v3 := by
          rw [hsubDeg_F1 k P.v₃ hv3S, hsubDeg_F2 k P.v₃ hv3S]
          exact ⟨hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
        deg_v4 := by
          rw [hsubDeg_F1 k P.v₄ hv4S, hsubDeg_F2 k P.v₄ hv4S]
          exact hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }
  let liftFC (k : Comp) : List (SpecialFourCycle G V₁ π' F₁ F₂ F₃) :=
    (out k).fourCycs.attach.map fun ⟨Q, hQ⟩ =>
      have hok := (out k).fourCycs_ok Q hQ
      have hF3_mem : ∀ e ∈ [Q.e₁₂, Q.e₂₃, Q.e₃₄, Q.e₄₁], e ∈ F₃ := fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hok.2.2.2.2.2.2.2.2.1⟩
        · exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hok.2.2.2.2.2.2.2.2.2.1⟩
        · exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hok.2.2.2.2.2.2.2.2.2.2.1⟩
        · exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hok.2.2.2.2.2.2.2.2.2.2.2.1⟩
      { side := Q.side, v₁ := Q.v₁, v₂ := Q.v₂, v₃ := Q.v₃, v₄ := Q.v₄,
        e₁₂ := Q.e₁₂, e₂₃ := Q.e₂₃, e₃₄ := Q.e₃₄, e₄₁ := Q.e₄₁,
        x := Q.x, y := Q.y, ex₁ := Q.ex₁, ex₃ := Q.ex₃, ey₂ := Q.ey₂, ey₄ := Q.ey₄,
        nodup := hok.1, edges_nodup := hok.2.1, v_side := hok.2.2.2.1,
        e₁₂_ends := hok.2.2.2.2.1, e₂₃_ends := hok.2.2.2.2.2.1,
        e₃₄_ends := hok.2.2.2.2.2.2.1, e₄₁_ends := hok.2.2.2.2.2.2.2.1,
        es_F3 := ⟨hF3_mem _ (by simp), hF3_mem _ (by simp), hF3_mem _ (by simp), hF3_mem _ (by simp)⟩,
        es_not_pi := ⟨fun h => Finset.disjoint_left.mp hdisj_pi h (Finset.mem_union_right _ (hF3_mem _ (by simp))),
                      fun h => Finset.disjoint_left.mp hdisj_pi h (Finset.mem_union_right _ (hF3_mem _ (by simp))),
                      fun h => Finset.disjoint_left.mp hdisj_pi h (Finset.mem_union_right _ (hF3_mem _ (by simp))),
                      fun h => Finset.disjoint_left.mp hdisj_pi h (Finset.mem_union_right _ (hF3_mem _ (by simp)))⟩,
        x_not_mem := hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        y_not_mem := hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        ex₁_ends := hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        ex₃_ends := hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        ey₂_ends := hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        ey₄_ends := hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        ext_in_Fi := by
          have hext := hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          cases hs : Q.side <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hext ⊢
          · exact ⟨Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hext.1⟩,
                   Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hext.2.1⟩,
                   Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hext.2.2.1⟩,
                   Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hext.2.2.2⟩⟩
          · exact ⟨Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hext.1⟩,
                   Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hext.2.1⟩,
                   Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hext.2.2.1⟩,
                   Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hext.2.2.2⟩⟩ }
  let compList : List Comp := (Finset.univ : Finset Comp).toList
  have hcompList_nodup : compList.Nodup := Finset.nodup_toList _
  let oddCycles := compList.flatMap liftOC
  let badPaths := compList.flatMap liftBP
  let fourCycles := compList.flatMap liftFC
  refine ⟨π', V₁, F₁, F₂, F₃, ⟨{
    opt := hopt', disj12 := hdisj12, disj13 := hdisj13, disj23 := hdisj23,
    disj_pi := hdisj_pi, cover := hcover,
    deg_le2 := ?_, int_deg1_F1 := ?_, int_deg1_F2 := ?_,
    oddCycles := oddCycles, badPaths := badPaths, fourCycles := fourCycles,
    oddCycles_nodup := ?_, badPaths_nodup := ?_, fourCycles_nodup := ?_,
    disj_odd_path := ?_, disj_odd_four := ?_, disj_path_four := ?_,
    F3_edges_cover := ?_, oddCycle_deg1 := ?_, fourCycle_deg1 := ?_,
    twoBad_diff := ?_, markedBadPath_edges := ?_, zeroBad_not_special := ?_ }⟩⟩
  · intro v
    set k := G_np.connectedComponentMk v; have hvk : v ∈ S k := (hS_mem k v).mpr rfl
    rw [hsubDeg_F1 k v hvk, hsubDeg_F2 k v hvk, hsubDeg_F3 k v hvk]
    exact (out k).deg_le2 v hvk
  · intro v hv1 e₁ he₁ e₂ he₂ hv_e1 h1_V1 hv_e2 h2_V1
    set k := G_np.connectedComponentMk v; have hvk : v ∈ S k := (hS_mem k v).mpr rfl
    have he1_k : e₁ ∈ (out k).F₁_S := by
      have hf : e₁ ∈ F₁.filter (fun e => v ∈ G.ends e) := Finset.mem_filter.mpr ⟨he₁, hv_e1⟩
      rw [hfilter_biUnion_eq (fun k' => (out k').F₁_S) (fun k' => (out k').F1_in_S) k v hvk] at hf
      exact (Finset.mem_filter.mp hf).1
    have he2_k : e₂ ∈ (out k).F₁_S := by
      have hf : e₂ ∈ F₁.filter (fun e => v ∈ G.ends e) := Finset.mem_filter.mpr ⟨he₂, hv_e2⟩
      rw [hfilter_biUnion_eq (fun k' => (out k').F₁_S) (fun k' => (out k').F1_in_S) k v hvk] at hf
      exact (Finset.mem_filter.mp hf).1
    exact (out k).int_deg1_F1 v hv1 e₁ he1_k e₂ he2_k hv_e1 h1_V1 hv_e2 h2_V1
  · intro v hv1 e₁ he₁ e₂ he₂ hv_e1 h1_V1 hv_e2 h2_V1
    set k := G_np.connectedComponentMk v; have hvk : v ∈ S k := (hS_mem k v).mpr rfl
    have he1_k : e₁ ∈ (out k).F₂_S := by
      have hf : e₁ ∈ F₂.filter (fun e => v ∈ G.ends e) := Finset.mem_filter.mpr ⟨he₁, hv_e1⟩
      rw [hfilter_biUnion_eq (fun k' => (out k').F₂_S) (fun k' => (out k').F2_in_S) k v hvk] at hf
      exact (Finset.mem_filter.mp hf).1
    have he2_k : e₂ ∈ (out k).F₂_S := by
      have hf : e₂ ∈ F₂.filter (fun e => v ∈ G.ends e) := Finset.mem_filter.mpr ⟨he₂, hv_e2⟩
      rw [hfilter_biUnion_eq (fun k' => (out k').F₂_S) (fun k' => (out k').F2_in_S) k v hvk] at hf
      exact (Finset.mem_filter.mp hf).1
    exact (out k).int_deg1_F2 v hv1 e₁ he1_k e₂ he2_k hv_e1 h1_V1 hv_e2 h2_V1
  · refine pairwise_flatMap_of_nodup hcompList_nodup liftOC (fun k _ => ?_) (fun k₁ _ k₂ _ hne C₁ hC₁ C₂ hC₂ => ?_)
    · exact pairwise_attach_map (out k).oddCycs_disj _ fun _ _ h => h
    · obtain ⟨⟨r₁, hr₁⟩, _, rfl⟩ := List.mem_map.mp hC₁
      obtain ⟨⟨r₂, hr₂⟩, _, rfl⟩ := List.mem_map.mp hC₂
      intro v hv1 hv2
      exact Finset.disjoint_left.mp (hS_disj k₁ k₂ hne)
        (((out k₁).oddCycs_ok r₁ hr₁).2.2.2.2.2.1 v hv1)
        (((out k₂).oddCycs_ok r₂ hr₂).2.2.2.2.2.1 v hv2)
  · refine pairwise_flatMap_of_nodup hcompList_nodup liftBP (fun k _ => ?_) (fun k₁ _ k₂ _ hne P₁ hP₁ P₂ hP₂ => ?_)
    · exact pairwise_attach_map (out k).badPaths_disj _ fun _ _ h => h
    · obtain ⟨⟨r₁, hr₁⟩, _, rfl⟩ := List.mem_map.mp hP₁
      obtain ⟨⟨r₂, hr₂⟩, _, rfl⟩ := List.mem_map.mp hP₂
      intro v hv1 hv2
      exact Finset.disjoint_left.mp (hS_disj k₁ k₂ hne)
        (((out k₁).badPaths_ok r₁ hr₁).2.2.1 v hv1)
        (((out k₂).badPaths_ok r₂ hr₂).2.2.1 v hv2)
  · refine pairwise_flatMap_of_nodup hcompList_nodup liftFC (fun k _ => ?_) (fun k₁ _ k₂ _ hne Q₁ hQ₁ Q₂ hQ₂ => ?_)
    · exact pairwise_attach_map (out k).fourCycs_disj _ fun _ _ h => h
    · obtain ⟨⟨r₁, hr₁⟩, _, rfl⟩ := List.mem_map.mp hQ₁
      obtain ⟨⟨r₂, hr₂⟩, _, rfl⟩ := List.mem_map.mp hQ₂
      intro v hv1 hv2
      exact Finset.disjoint_left.mp (hS_disj k₁ k₂ hne)
        (((out k₁).fourCycs_ok r₁ hr₁).2.2.1 v hv1)
        (((out k₂).fourCycs_ok r₂ hr₂).2.2.1 v hv2)
  · intro C hC P hP v hvC hvP
    obtain ⟨k₁, _, hCk⟩ := List.mem_flatMap.mp hC
    obtain ⟨⟨rC, hrC⟩, _, rfl⟩ := List.mem_map.mp hCk
    obtain ⟨k₂, _, hPk⟩ := List.mem_flatMap.mp hP
    obtain ⟨⟨rP, hrP⟩, _, rfl⟩ := List.mem_map.mp hPk
    by_cases hkk : k₁ = k₂
    · subst hkk; exact (out k₁).disj_oc_bp rC hrC rP hrP v hvC hvP
    · exact Finset.disjoint_left.mp (hS_disj k₁ k₂ hkk)
        (((out k₁).oddCycs_ok rC hrC).2.2.2.2.2.1 v hvC)
        (((out k₂).badPaths_ok rP hrP).2.2.1 v hvP)
  · intro C hC Q hQ v hvC hvQ
    obtain ⟨k₁, _, hCk⟩ := List.mem_flatMap.mp hC
    obtain ⟨⟨rC, hrC⟩, _, rfl⟩ := List.mem_map.mp hCk
    obtain ⟨k₂, _, hQk⟩ := List.mem_flatMap.mp hQ
    obtain ⟨⟨rQ, hrQ⟩, _, rfl⟩ := List.mem_map.mp hQk
    by_cases hkk : k₁ = k₂
    · subst hkk; exact (out k₁).disj_oc_fc rC hrC rQ hrQ v hvC hvQ
    · exact Finset.disjoint_left.mp (hS_disj k₁ k₂ hkk)
        (((out k₁).oddCycs_ok rC hrC).2.2.2.2.2.1 v hvC)
        (((out k₂).fourCycs_ok rQ hrQ).2.2.1 v hvQ)
  · intro P hP Q hQ v hvP hvQ
    obtain ⟨k₁, _, hPk⟩ := List.mem_flatMap.mp hP
    obtain ⟨⟨rP, hrP⟩, _, rfl⟩ := List.mem_map.mp hPk
    obtain ⟨k₂, _, hQk⟩ := List.mem_flatMap.mp hQ
    obtain ⟨⟨rQ, hrQ⟩, _, rfl⟩ := List.mem_map.mp hQk
    by_cases hkk : k₁ = k₂
    · subst hkk; exact (out k₁).disj_bp_fc rP hrP rQ hrQ v hvP hvQ
    · exact Finset.disjoint_left.mp (hS_disj k₁ k₂ hkk)
        (((out k₁).badPaths_ok rP hrP).2.2.1 v hvP)
        (((out k₂).fourCycs_ok rQ hrQ).2.2.1 v hvQ)
  · intro e; constructor
    · intro he3
      obtain ⟨k, _, hek⟩ := Finset.mem_biUnion.mp he3
      have hk_in : k ∈ compList := Finset.mem_toList.mpr (Finset.mem_univ k)
      rcases ((out k).F3_cover e).mp hek with ⟨rC, hrC, heC⟩ | ⟨rP, hrP, heP⟩ | ⟨rQ, hrQ, heQ⟩
      · left; exact ⟨_, List.mem_flatMap.mpr ⟨k, hk_in, List.mem_map.mpr ⟨⟨rC, hrC⟩, List.mem_attach _ _, rfl⟩⟩, heC⟩
      · right; left; exact ⟨_, List.mem_flatMap.mpr ⟨k, hk_in, List.mem_map.mpr ⟨⟨rP, hrP⟩, List.mem_attach _ _, rfl⟩⟩, heP⟩
      · right; right; exact ⟨_, List.mem_flatMap.mpr ⟨k, hk_in, List.mem_map.mpr ⟨⟨rQ, hrQ⟩, List.mem_attach _ _, rfl⟩⟩, heQ⟩
    · rintro (⟨C, hC, heC⟩ | ⟨P, hP, heP⟩ | ⟨Q, hQ, heQ⟩)
      · exact C.es_in_F3 e heC
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at heP
        rcases heP with rfl | rfl | rfl; exact P.e₁₂_F3; exact P.e₂₃_F3; exact P.e₃₄_F3
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at heQ
        rcases heQ with rfl | rfl | rfl | rfl
        exact Q.es_F3.1; exact Q.es_F3.2.1; exact Q.es_F3.2.2.1; exact Q.es_F3.2.2.2
  · intro C hC v hv
    obtain ⟨k, _, hCk⟩ := List.mem_flatMap.mp hC
    obtain ⟨⟨rC, hrC⟩, _, rfl⟩ := List.mem_map.mp hCk
    have hok := (out k).oddCycs_ok rC hrC
    have hvS := hok.2.2.2.2.2.1 v hv
    rw [hsubDeg_F1 k v hvS, hsubDeg_F2 k v hvS]
    exact hok.2.2.2.2.2.2.2.2.2.2 v hv
  · intro Q hQ v hv
    obtain ⟨k, _, hQk⟩ := List.mem_flatMap.mp hQ
    obtain ⟨⟨rQ, hrQ⟩, _, rfl⟩ := List.mem_map.mp hQk
    have hok := (out k).fourCycs_ok rQ hrQ
    have hvS := hok.2.2.1 v hv
    rw [hsubDeg_F1 k v hvS, hsubDeg_F2 k v hvS]
    exact hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 v hv
  · intro v₁ v₂ v₃ v₄ m₁ m₂ e₁₂ e₃₄ hnd hside hm₁ hm₂ he₁₂ he₃₄ hm1_e hm2_e he12_e he34_e hreach
    set k := G_np.connectedComponentMk v₁
    have hv1S : v₁ ∈ S k := (hS_mem k v₁).mpr rfl
    have hv2S : v₂ ∈ S k := (hS_mem k v₂).mpr (hnpi'_same_comp e₁₂ he₁₂ v₁ v₂ he12_e).symm
    have hv3S : v₃ ∈ S k := by
      have hcut_r := (hopt'.same_comp v₁ v₃).mp hreach
      rw [hcut_diff_eq] at hcut_r
      have hgnp := (hopt.same_comp v₁ v₃).mpr hcut_r
      exact (hS_mem k v₃).mpr (SimpleGraph.ConnectedComponent.eq.mpr hgnp).symm
    have hv4S : v₄ ∈ S k := by
      have h34 := hnpi'_same_comp e₃₄ he₃₄ v₃ v₄ he34_e
      exact (hS_mem k v₄).mpr (h34.symm.trans ((hS_mem k v₃).mp hv3S))
    have hallS : ∀ v ∈ [v₁, v₂, v₃, v₄], v ∈ S k := fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption
    have hm1S : ∀ w ∈ G.ends m₁, w ∈ S k := fun w hw => by rw [hm1_e, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
    have hm2S : ∀ w ∈ G.ends m₂, w ∈ S k := fun w hw => by rw [hm2_e, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
    have he12S : ∀ w ∈ G.ends e₁₂, w ∈ S k := fun w hw => by rw [he12_e, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
    have he34S : ∀ w ∈ G.ends e₃₄, w ∈ S k := fun w hw => by rw [he34_e, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
    rcases (out k).twoBad_local v₁ v₂ v₃ v₄ m₁ m₂ e₁₂ e₃₄ hnd hallS hside
        ((hpi'_local k m₁ hm1S).mp hm₁) ((hpi'_local k m₂ hm2S).mp hm₂)
        (fun h => he₁₂ ((hpi'_local k e₁₂ he12S).mpr h))
        (fun h => he₃₄ ((hpi'_local k e₃₄ he34S).mpr h))
        hm1_e hm2_e he12_e he34_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, h1⟩,
                    Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, h2⟩⟩
    · exact Or.inr ⟨Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, h1⟩,
                    Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, h2⟩⟩
  · intro side v₁ v₂ v₃ v₄ m e₁₂ e₂₃ e₃₄ hnd hside hm he₁₂ he₂₃ he₃₄ hm_e he12_e he23_e he34_e hnF3
    set k := G_np.connectedComponentMk v₁
    have hv1S : v₁ ∈ S k := (hS_mem k v₁).mpr rfl
    have hv2S : v₂ ∈ S k := (hS_mem k v₂).mpr (hnpi'_same_comp e₁₂ he₁₂ v₁ v₂ he12_e).symm
    have hv3S : v₃ ∈ S k := (hS_mem k v₃).mpr ((hnpi'_same_comp e₂₃ he₂₃ v₂ v₃ he23_e).symm.trans ((hS_mem k v₂).mp hv2S))
    have hv4S : v₄ ∈ S k := (hS_mem k v₄).mpr ((hnpi'_same_comp e₃₄ he₃₄ v₃ v₄ he34_e).symm.trans ((hS_mem k v₃).mp hv3S))
    have hallS : ∀ v ∈ [v₁, v₂, v₃, v₄], v ∈ S k := fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption
    have hmS : ∀ w ∈ G.ends m, w ∈ S k := fun w hw => by rw [hm_e, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
    have he12S : ∀ w ∈ G.ends e₁₂, w ∈ S k := fun w hw => by rw [he12_e, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
    have he23S : ∀ w ∈ G.ends e₂₃, w ∈ S k := fun w hw => by rw [he23_e, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
    have he34S : ∀ w ∈ G.ends e₃₄, w ∈ S k := fun w hw => by rw [he34_e, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
    have hloc := (out k).markedBP_local side v₁ v₂ v₃ v₄ m e₁₂ e₂₃ e₃₄ hnd hallS hside
      ((hpi'_local k m hmS).mp hm)
      (fun h => he₁₂ ((hpi'_local k e₁₂ he12S).mpr h))
      (fun h => he₂₃ ((hpi'_local k e₂₃ he23S).mpr h))
      (fun h => he₃₄ ((hpi'_local k e₃₄ he34S).mpr h))
      hm_e he12_e he23_e he34_e
      (fun h => hnF3 (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, h⟩))
    cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hloc ⊢
    · exact ⟨Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hloc.1⟩,
             Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hloc.2.1⟩,
             Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hloc.2.2⟩⟩
    · exact ⟨Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hloc.1⟩,
             Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hloc.2.1⟩,
             Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hloc.2.2⟩⟩
  · intro side v₁ v₂ v₃ v₄ e₁₂ e₂₃ e₃₄ e₄₁ hnd hside he₁₂ he₂₃ he₃₄ he₄₁ he12_e he23_e he34_e he41_e hnF3
    rintro ⟨x, y, ex₁, ex₃, ey₂, ey₄, hx, hy, hex1, hex3, hey2, hey4, hext⟩
    set k := G_np.connectedComponentMk v₁
    have hv1S : v₁ ∈ S k := (hS_mem k v₁).mpr rfl
    have hv2S : v₂ ∈ S k := (hS_mem k v₂).mpr (hnpi'_same_comp e₁₂ he₁₂ v₁ v₂ he12_e).symm
    have hv3S : v₃ ∈ S k := (hS_mem k v₃).mpr ((hnpi'_same_comp e₂₃ he₂₃ v₂ v₃ he23_e).symm.trans ((hS_mem k v₂).mp hv2S))
    have hv4S : v₄ ∈ S k := (hS_mem k v₄).mpr ((hnpi'_same_comp e₃₄ he₃₄ v₃ v₄ he34_e).symm.trans ((hS_mem k v₃).mp hv3S))
    have hallS : ∀ v ∈ [v₁, v₂, v₃, v₄], v ∈ S k := fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption
    have he12S : ∀ w ∈ G.ends e₁₂, w ∈ S k := fun w hw => by rw [he12_e, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
    have he23S : ∀ w ∈ G.ends e₂₃, w ∈ S k := fun w hw => by rw [he23_e, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
    have he34S : ∀ w ∈ G.ends e₃₄, w ∈ S k := fun w hw => by rw [he34_e, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
    have he41S : ∀ w ∈ G.ends e₄₁, w ∈ S k := fun w hw => by rw [he41_e, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
    have hF1_loc : ∀ (v : V) (e : E), v ∈ S k → v ∈ G.ends e → e ∈ F₁ → e ∈ (out k).F₁_S := fun v e hvS hve he => by
      have hf : e ∈ F₁.filter (fun e => v ∈ G.ends e) := Finset.mem_filter.mpr ⟨he, hve⟩
      rw [hfilter_biUnion_eq (fun k' => (out k').F₁_S) (fun k' => (out k').F1_in_S) k v hvS] at hf
      exact (Finset.mem_filter.mp hf).1
    have hF2_loc : ∀ (v : V) (e : E), v ∈ S k → v ∈ G.ends e → e ∈ F₂ → e ∈ (out k).F₂_S := fun v e hvS hve he => by
      have hf : e ∈ F₂.filter (fun e => v ∈ G.ends e) := Finset.mem_filter.mpr ⟨he, hve⟩
      rw [hfilter_biUnion_eq (fun k' => (out k').F₂_S) (fun k' => (out k').F2_in_S) k v hvS] at hf
      exact (Finset.mem_filter.mp hf).1
    refine (out k).zeroBad_local side v₁ v₂ v₃ v₄ e₁₂ e₂₃ e₃₄ e₄₁ hnd hallS hside
      (fun h => he₁₂ ((hpi'_local k e₁₂ he12S).mpr h))
      (fun h => he₂₃ ((hpi'_local k e₂₃ he23S).mpr h))
      (fun h => he₃₄ ((hpi'_local k e₃₄ he34S).mpr h))
      (fun h => he₄₁ ((hpi'_local k e₄₁ he41S).mpr h))
      he12_e he23_e he34_e he41_e
      (fun h => hnF3 (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, h⟩))
      ⟨x, y, ex₁, ex₃, ey₂, ey₄, hx, hy, hex1, hex3, hey2, hey4, ?_⟩
    cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hext ⊢
    · exact ⟨hF2_loc v₁ ex₁ hv1S (hex1 ▸ Sym2.mem_mk_right _ _) hext.1,
             hF2_loc v₃ ex₃ hv3S (hex3 ▸ Sym2.mem_mk_right _ _) hext.2.1,
             hF2_loc v₂ ey₂ hv2S (hey2 ▸ Sym2.mem_mk_right _ _) hext.2.2.1,
             hF2_loc v₄ ey₄ hv4S (hey4 ▸ Sym2.mem_mk_right _ _) hext.2.2.2⟩
    · exact ⟨hF1_loc v₁ ex₁ hv1S (hex1 ▸ Sym2.mem_mk_right _ _) hext.1,
             hF1_loc v₃ ex₃ hv3S (hex3 ▸ Sym2.mem_mk_right _ _) hext.2.1,
             hF1_loc v₂ ey₂ hv2S (hey2 ▸ Sym2.mem_mk_right _ _) hext.2.2.1,
             hF1_loc v₄ ey₄ hv4S (hey4 ▸ Sym2.mem_mk_right _ _) hext.2.2.2⟩

end Lemma5Proof

end Multigraph
