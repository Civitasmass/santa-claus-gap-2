module

public import SantaClausGap2.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith

/-! Positive columns of a configuration LP. Player sums may exceed one. -/

@[expose] public section
noncomputable section
open Finset
namespace SantaClausGap2

variable {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
  {inst : Instance P I} {T : ℝ} {x : P → Finset I → ℝ}

theorem empty_allocation (ht : T ≤ 0) : HasAllocation inst T :=
  ⟨fun _ => ∅, fun _ => empty_subset _, fun _ _ _ => disjoint_empty_left _,
    fun _ => by simpa using ht⟩

/-- The four conditions in CLPFeasible, retaining the particular witness. -/
structure Solution (inst : Instance P I) (T : ℝ) (x : P → Finset I → ℝ) : Prop where
  nn : ∀ p C, 0 ≤ x p C
  valid : ∀ p C, x p C ≠ 0 → C ⊆ inst.desires p ∧ T ≤ ∑ i ∈ C, inst.val i
  cover : ∀ p, 1 ≤ ∑ C, x p C
  cap : ∀ i, (∑ p, ∑ C with i ∈ C, x p C) ≤ 1

theorem solution_of_feasible (h : CLPFeasible inst T) : ∃ x, Solution inst T x := by
  obtain ⟨x, h0, hv, hp, hi⟩ := h
  exact ⟨x, h0, hv, hp, hi⟩

abbrev Row (x : P → Finset I → ℝ) := {v : P × Finset I // 0 < x v.1 v.2}

namespace Row

def player (v : Row x) := v.val.1
def items (v : Row x) := v.val.2
def wt (v : Row x) := x v.player v.items

omit [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I] in
theorem pos (v : Row x) : 0 < v.wt := v.property

end Row

namespace Solution

variable (hx : Solution inst T x)
include hx

theorem row_valid (v : Row x) :
    v.items ⊆ inst.desires v.player ∧ T ≤ ∑ i ∈ v.items, inst.val i :=
  hx.valid _ _ v.pos.ne'

theorem row_sum (f : P → Finset I → ℝ) :
    ∑ v : Row x, v.wt * f v.player v.items = ∑ p, ∑ C, x p C * f p C := by
  let F (v : P × Finset I) := x v.1 v.2 * f v.1 v.2
  let s := univ.filter fun v : P × Finset I => 0 < x v.1 v.2
  rw [← Fintype.sum_prod_type' (fun p C => x p C * f p C)]
  change (∑ v : Row x, F v.val) = ∑ v, F v
  rw [← sum_subtype s (fun v => by simp [s]) F]
  apply sum_subset (subset_univ _)
  intro v _ hv
  have hz : x v.1 v.2 = 0 := le_antisymm (not_lt.mp (fun h =>
    hv (mem_filter.mpr ⟨mem_univ _, h⟩))) (hx.nn _ _)
  simp [F, hz]

theorem row_cover (p : P) : 1 ≤ ∑ v : Row x with v.player = p, v.wt := by
  have h := hx.row_sum (fun q _ => if q = p then 1 else 0)
  simp [mul_ite, ← sum_filter] at h
  rw [h]
  exact hx.cover _

theorem row_cap (i : I) : (∑ v : Row x with i ∈ v.items, v.wt) ≤ 1 := by
  have h := hx.row_sum (fun _ C => if i ∈ C then 1 else 0)
  simp [mul_ite, ← sum_filter] at h
  rw [h]
  exact hx.cap _

end Solution
end SantaClausGap2
