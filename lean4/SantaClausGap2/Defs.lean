module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Core definitions for the restricted max-min fair allocation (Santa Claus) problem:
`Instance`, `CLPFeasible`, and `HasAllocation`.

These match the public specification in `santa-claus-gap-3` verbatim.
-/

@[expose] public section

open Finset

namespace SantaClausGap2

structure Instance (P I : Type*) [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I] where
  val : I → ℝ
  val_nonneg : ∀ i, 0 ≤ val i
  desires : P → Finset I

variable {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
  (inst : Instance P I)

/-- Configuration LP feasibility at threshold `T`, extending weights by zero outside
each player's valid configurations. -/
def CLPFeasible (T : ℝ) : Prop :=
  ∃ x : P → Finset I → ℝ, (∀ p C, 0 ≤ x p C) ∧
    (∀ p C, x p C ≠ 0 → C ⊆ inst.desires p ∧ T ≤ ∑ i ∈ C, inst.val i) ∧
    (∀ p, 1 ≤ ∑ C, x p C) ∧
    ∀ i : I, (∑ p, ∑ C : Finset I with i ∈ C, x p C) ≤ 1

/-- Existence of a disjoint integral allocation giving every player value at least `t`. -/
def HasAllocation (t : ℝ) : Prop :=
  ∃ S : P → Finset I, (∀ p, S p ⊆ inst.desires p) ∧
    (∀ p q, p ≠ q → Disjoint (S p) (S q)) ∧
    ∀ p, t ≤ ∑ i ∈ S p, inst.val i

end SantaClausGap2
