module

public import SantaClausGap2.Chains

/-! Greedy token sets for the matching complex. Maximizing the Hall deficit
over row subsets lets us compare both arguments by one lattice inequality.
We keep a set with the same deficit as the whole prefix. Thus the marked
tokens themselves pass Hall's test on every feasible face. -/

@[expose] public section

open Finset
noncomputable section
namespace SantaClausGap2.Matching

variable {V I : Type*} [DecidableEq I] (A : V → Finset I) (b : V → ℕ)

/-- The slot Hall inequalities, with all copies of a row grouped together. -/
def complex : Simplicial.Complex V where
  mem S := ∀ U ⊆ S, ∑ u ∈ U, b u ≤ (U.biUnion A).card
  empty U h := by simp [subset_empty.mp h]
  subset h hs U hu := hs U (hu.trans h)

private def deficit (J : Finset I) (U : Finset V) : ℤ :=
  ↑(∑ u ∈ U, b u) - ↑((U.biUnion A ∩ J).card)

private def deficiency (S : Finset V) (J : Finset I) : ℤ :=
  (S.powerset.image (deficit A b J)).max' ((powerset_nonempty S).image _)

private theorem maximizer (S : Finset V) (J : Finset I) :
    ∃ U ⊆ S, deficiency A b S J = deficit A b J U := by
  obtain ⟨U, hu, he⟩ := mem_image.mp (max'_mem _ ((powerset_nonempty S).image
    (deficit A b J)))
  exact ⟨U, mem_powerset.mp hu, he.symm⟩

private theorem le_deficiency {S U : Finset V} (J : Finset I) (h : U ⊆ S) :
    deficit A b J U ≤ deficiency A b S J :=
  le_max' _ _ (mem_image_of_mem _ (mem_powerset.mpr h))

private theorem antitone_tokens (S : Finset V) {J L : Finset I} (h : J ⊆ L) :
    deficiency A b S L ≤ deficiency A b S J := by
  obtain ⟨U, hu, e⟩ := maximizer A b S L
  rw [e]
  apply le_trans _ (le_deficiency A b J hu)
  exact sub_le_sub_left (Int.ofNat_le.mpr (card_le_card (inter_subset_inter
    (Subset.refl _) h))) _

variable [DecidableEq V]

private theorem coverage (U W : Finset V) (J L : Finset I) :
    (((U ∪ W).biUnion A) ∩ (J ∩ L)).card + (((U ∩ W).biUnion A) ∩ (J ∪ L)).card ≤
      ((U.biUnion A) ∩ J).card + ((W.biUnion A) ∩ L).card := by
  rw [← card_union_add_card_inter, ← card_union_add_card_inter (U.biUnion A ∩ J)]
  apply Nat.add_le_add <;> apply card_le_card
  · intro i hi
    simp only [mem_union, mem_inter, mem_biUnion] at hi ⊢
    rcases hi with ⟨⟨v, hv | hv, h⟩, hj, hl⟩ | ⟨⟨v, ⟨hu, hw⟩, h⟩, hj | hl⟩
    · exact Or.inl ⟨⟨v, hv, h⟩, hj⟩
    · exact Or.inr ⟨⟨v, hv, h⟩, hl⟩
    · exact Or.inl ⟨⟨v, hu, h⟩, hj⟩
    · exact Or.inr ⟨⟨v, hw, h⟩, hl⟩
  · intro i hi
    simp only [mem_inter, mem_biUnion] at hi ⊢
    obtain ⟨⟨_, hj, hl⟩, ⟨v, ⟨hu, hw⟩, h⟩, _⟩ := hi
    exact ⟨⟨⟨v, hu, h⟩, hj⟩, ⟨⟨v, hw, h⟩, hl⟩⟩

/-- Supermodularity with the token order reversed. -/
private theorem lattice (S T : Finset V) (J L : Finset I) :
    deficiency A b S J + deficiency A b T L ≤
      deficiency A b (S ∪ T) (J ∩ L) + deficiency A b (S ∩ T) (J ∪ L) := by
  obtain ⟨U, hu, eu⟩ := maximizer A b S J
  obtain ⟨W, hw, ew⟩ := maximizer A b T L
  rw [eu, ew]
  refine le_trans ?_ (add_le_add (le_deficiency A b _ (union_subset_union hu hw))
    (le_deficiency A b _ (inter_subset_inter hu hw)))
  have hc := coverage A U W J L
  have hb := sum_union_inter (s₁ := U) (s₂ := W) (f := b)
  unfold deficit
  omega

omit [DecidableEq V] in
private theorem step (S : Finset V) (J : Finset I) (i : I) :
    deficiency A b S J ≤ deficiency A b S (insert i J) + 1 := by
  obtain ⟨U, hu, eu⟩ := maximizer A b S J
  have h : U.biUnion A ∩ insert i J ⊆ insert i (U.biUnion A ∩ J) := by
    intro a ha
    simp only [mem_insert, mem_inter] at ha ⊢
    exact ha.2.imp_right fun h => ⟨ha.1, h⟩
  have hc := (card_le_card h).trans (card_insert_le _ _)
  have := le_deficiency A b (insert i J) hu
  rw [eu]
  unfold deficit at *
  omega

/-- A token which reduces deficiency still does so with more rows or fewer
previous tokens. -/
private theorem persists {S T : Finset V} {J L : Finset I} {i : I} (hi : i ∉ J)
    (hs : S ⊆ T) (hl : L ⊆ J)
    (h : deficiency A b S (insert i J) < deficiency A b S J) :
    deficiency A b T (insert i L) < deficiency A b T L := by
  have he : J ∩ insert i L = L := by
    ext a
    simp only [mem_inter, mem_insert]
    exact ⟨fun ⟨ha, hx⟩ => hx.resolve_left (fun e => hi (e ▸ ha)),
      fun ha => ⟨hl ha, Or.inr ha⟩⟩
  have h' := lattice A b S T J (insert i L)
  rw [he, union_eq_right.mpr hs, inter_eq_left.mpr hs, union_insert,
    union_eq_left.mpr hl] at h'
  omega

private theorem prefixes (J : Finset I) :
    ∃ H : Finset V → Finset I, Monotone H ∧ ∀ S, H S ⊆ J ∧
      deficiency A b S (H S) = deficiency A b S J ∧
      ((H S).card : ℤ) + deficiency A b S J = ↑(∑ v ∈ S, b v) := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ∅, monotone_const, fun S => ⟨Subset.rfl, rfl, ?_⟩⟩
    obtain ⟨U, hu, e⟩ := maximizer A b S ∅
    have hl := le_deficiency A b (∅ : Finset I) (Subset.refl S)
    have hu' := sum_le_sum_of_subset (f := b) hu
    simp only [deficit, inter_empty, card_empty, Nat.cast_zero, sub_zero, zero_add] at e hl ⊢
    omega
  | @insert i J hi ih =>
    obtain ⟨H, hm, hh⟩ := ih
    let gains (S : Finset V) := deficiency A b S (insert i J) < deficiency A b S J
    classical
    refine ⟨fun S => if gains S then insert i (H S) else H S, ?_, ?_⟩
    · intro S T h
      change S ⊆ T at h
      dsimp only
      by_cases hs : gains S
      · have ht : gains T := persists A b hi h (Subset.refl J) hs
        simp only [hs, ht, ite_true]
        exact insert_subset_insert i (hm h)
      simp only [hs, ite_false]
      split
      · exact (hm h).trans (subset_insert _ _)
      exact hm h
    intro S
    obtain ⟨hsub, he, hc⟩ := hh S
    have hle := step A b S J i
    have hmono := antitone_tokens A b S (subset_insert i J)
    dsimp only
    split
    · next h =>
      have hg := persists A b hi (Subset.refl S) hsub h
      have hl := antitone_tokens A b S (insert_subset_insert i hsub)
      have hnot : i ∉ H S := fun h => hi (hsub h)
      rw [card_insert_of_notMem hnot]
      unfold gains at h
      exact ⟨insert_subset_insert i hsub, by omega, by omega⟩
    · next h =>
      unfold gains at h
      exact ⟨hsub.trans (subset_insert _ _), by omega, by omega⟩

variable [Fintype I]

/-- Simultaneous monotone masks, with Hall certificates on faces and
a strict quota deficit off the complex. -/
structure Masks (H : Finset V → Finset I) : Prop where
  mono : Monotone H
  hall : ∀ S, (complex A b).mem S → ∀ U ⊆ S, ∑ v ∈ U, b v ≤ (U.biUnion A ∩ H S).card
  full : ∀ S, (complex A b).mem S → (H S).card = ∑ v ∈ S, b v
  short : ∀ S, ¬ (complex A b).mem S → (H S).card < ∑ v ∈ S, b v
  forced : ∀ S, ¬ (complex A b).mem S → ∀ v, (complex A b).mem (S.erase v) → A v ⊆ H S

theorem masks_exist : ∃ H, Masks A b H := by
  obtain ⟨H, hm, hh⟩ := prefixes A b univ
  have zero (S : Finset V) (hs : (complex A b).mem S) : deficiency A b S univ = 0 := by
    obtain ⟨U, hu, e⟩ := maximizer A b S univ
    have hl := le_deficiency A b univ (empty_subset S)
    have := hs U hu
    simp [deficit] at hl
    rw [deficit, inter_univ] at e
    omega
  have pos (S : Finset V) (hs : ¬ (complex A b).mem S) : 0 < deficiency A b S univ := by
    by_contra! h
    apply hs
    intro U hu
    have := (le_deficiency A b univ hu).trans h
    rw [deficit, inter_univ] at this
    omega
  refine ⟨H, hm, ?_, ?_, ?_, ?_⟩
  · intro S hs U hu
    have h := le_deficiency A b (H S) hu
    rw [(hh S).2.1, zero S hs] at h
    unfold deficit at h
    omega
  · intro S hs
    have := (hh S).2.2
    rw [zero S hs] at this
    omega
  · intro S hs
    have hc := (hh S).2.2
    have hp := pos S hs
    omega
  intro S hs v hv i hi
  obtain ⟨U, hu, e⟩ := maximizer A b S univ
  rw [deficit, inter_univ] at e
  have hp := pos S hs
  have hmem : v ∈ U := by
    by_contra h
    have := hv U (subset_erase.mpr ⟨hu, h⟩)
    omega
  by_contra hn
  have hlt : U.biUnion A ∩ H S ⊂ U.biUnion A :=
    ⟨inter_subset_left, fun h => hn (mem_inter.mp (h (mem_biUnion.mpr ⟨v, hmem, hi⟩))).2⟩
  have hc := card_lt_card hlt
  have he := le_deficiency A b (H S) hu
  rw [(hh S).2.1, deficit] at he
  omega

end SantaClausGap2.Matching
