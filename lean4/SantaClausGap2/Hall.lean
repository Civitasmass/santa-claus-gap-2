module

public import SantaClausGap2.Columns
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma

/-! Hall's criterion tested on the item side, in real arithmetic. -/

@[expose] public section
open Finset
namespace SantaClausGap2

variable {L I : Type*} [Fintype L] [DecidableEq I]

theorem item_hall (N : L → Finset I)
    (h : ∀ J : Finset I, (∑ l, if N l ⊆ J then (1 : ℝ) else 0) ≤ J.card) :
    ∃ g : L → I, Function.Injective g ∧ ∀ l, g l ∈ N l := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' N).mp
  intro s
  have hs : s ⊆ univ.filter (fun l => N l ⊆ s.biUnion N) := by
    intro l hl
    exact mem_filter.mpr ⟨mem_univ _, fun i hi => mem_biUnion.mpr ⟨l, hl, hi⟩⟩
  have he := h (s.biUnion N)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at he
  exact (card_le_card hs).trans (Nat.cast_le.mp he)

end SantaClausGap2
