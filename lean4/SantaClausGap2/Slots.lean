module

public import SantaClausGap2.Prefixes
public import Mathlib.Combinatorics.Hall.Finite

/-! Hall's theorem with several slots per row. -/

@[expose] public section
open Finset
namespace SantaClausGap2.Matching

variable {V I : Type*} [DecidableEq V] [DecidableEq I]
  {A : V → Finset I} {b : V → ℕ} {S : Finset V}

/-- Distinct tokens for the slots of S, using only tokens from J. -/
theorem slots (J : Finset I)
    (h : ∀ U ⊆ S, ∑ v ∈ U, b v ≤ (U.biUnion A ∩ J).card) :
    ∃ D : V → Finset I, (∀ v ∈ S, D v ⊆ A v ∩ J ∧ (D v).card = b v) ∧
      (↑S : Set V).PairwiseDisjoint D := by
  let X := Σ v : V, Fin (b v)
  let L : Finset X := S.sigma fun _ => univ
  let N : L → Finset I := fun x => A x.val.1 ∩ J
  have hall : ∀ s : Finset L, s.card ≤ (s.biUnion N).card := by
    intro s
    let U := s.image fun x => x.val.1
    have hu : U ⊆ S := by
      intro v hv
      obtain ⟨x, _, rfl⟩ := mem_image.mp hv
      exact (mem_sigma.mp x.property).1
    calc
      s.card ≤ (U.sigma fun v => (univ : Finset (Fin (b v)))).card := by
        apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
        exact fun x hx => mem_sigma.mpr ⟨mem_image_of_mem _ hx, mem_univ _⟩
      _ = ∑ v ∈ U, b v := by simp [card_sigma]
      _ ≤ _ := (h U hu).trans (card_le_card (by
        intro i hi
        obtain ⟨hv, hj⟩ := mem_inter.mp hi
        obtain ⟨v, hv', hm⟩ := mem_biUnion.mp hv
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hv'
        exact mem_biUnion.mpr ⟨x, hx, mem_inter.mpr ⟨hm, hj⟩⟩))
  obtain ⟨g, hg, hn⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  let slot (v : V) (hv : v ∈ S) (j : Fin (b v)) : L :=
    ⟨⟨v, j⟩, mem_sigma.mpr ⟨hv, mem_univ _⟩⟩
  let D (v : V) := if hv : v ∈ S then univ.image (fun j => g (slot v hv j)) else ∅
  refine ⟨D, ?_, ?_⟩
  · intro v hv
    simp only [D, dite_eq_left hv]
    refine ⟨image_subset_iff.mpr (fun j _ => hn (slot v hv j)), ?_⟩
    rw [card_image_of_injective, card_univ, Fintype.card_fin]
    intro j k e
    have he := congrArg Subtype.val (hg e)
    exact Sigma.mk.inj he |>.2 |> eq_of_heq
  intro u hu v hv huv
  change u ∈ S at hu
  change v ∈ S at hv
  change Disjoint (D u) (D v)
  simp only [D, dite_eq_left hu, dite_eq_left hv]
  apply disjoint_left.mpr
  intro i hi hi'
  obtain ⟨j, _, rfl⟩ := mem_image.mp hi
  obtain ⟨k, _, e⟩ := mem_image.mp hi'
  exact huv (congrArg (fun x : L => x.val.1) (hg e.symm))

theorem bundles (hs : (complex A b).mem S) :
    ∃ D : V → Finset I, (∀ v ∈ S, D v ⊆ A v ∧ (D v).card = b v) ∧
      (↑S : Set V).PairwiseDisjoint D := by
  classical
  let J := S.biUnion A
  have hall (U) (hu : U ⊆ S) : ∑ v ∈ U, b v ≤ (U.biUnion A ∩ J).card := by
    rw [inter_eq_left.mpr (biUnion_subset_biUnion_of_subset_left A hu)]
    exact hs U hu
  obtain ⟨D, hd, hp⟩ := slots J hall
  exact ⟨D, fun v hv => ⟨(hd v hv).1.trans inter_subset_left, (hd v hv).2⟩, hp⟩

/-- The marked set on a face is exactly the union of a slot matching. -/
theorem realize {H : Finset V → Finset I} (hm : Masks A b H) (hs : (complex A b).mem S) :
    ∃ D : V → Finset I, (∀ v ∈ S, D v ⊆ A v ∧ (D v).card = b v) ∧
      (↑S : Set V).PairwiseDisjoint D ∧ S.biUnion D = H S := by
  obtain ⟨D, hd, hp⟩ := slots (H S) (hm.hall S hs)
  refine ⟨D, fun v hv => ⟨(hd v hv).1.trans inter_subset_left, (hd v hv).2⟩, hp, ?_⟩
  apply eq_of_subset_of_card_le
  · exact biUnion_subset.mpr fun v hv => (hd v hv).1.trans inter_subset_right
  rw [card_biUnion hp, hm.full S hs]
  exact le_of_eq (sum_congr rfl fun v hv => (hd v hv).2.symm)

end SantaClausGap2.Matching
