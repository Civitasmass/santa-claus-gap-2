module

public import SantaClausGap2.Selection
public import SantaClausGap2.Columns
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

/-! Configuration rounding by local counts. An item carries the same
divisor in every selected core, including divisor one on large items. -/

@[expose] public section
open Finset
namespace SantaClausGap2

variable {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
  {inst : Instance P I} {T t : ℝ} {x : P → Finset I → ℝ}

theorem round_cores (hx : Solution inst T x) (d : I → ℕ)
    (h : ∀ v : Row x, ∃ (A : Finset I) (b r : ℕ), A ⊆ v.items ∧
      (0 < r ∧ b ≤ r ∧ r + b ≤ A.card + 1) ∧ (∀ i ∈ A, d i = r) ∧
      ∀ D ⊆ A, D.card = b → t ≤ ∑ i ∈ D, inst.val i) :
    HasAllocation inst t := by
  choose A b r hA hr hd hv using h
  have hl (i : I) : Matching.load A Row.wt univ i ≤ 1 := by
    apply le_trans _ (hx.row_cap i)
    apply sum_le_sum_of_subset_of_nonneg
    · intro v h
      exact mem_filter.mpr ⟨mem_univ _, hA v (mem_filter.mp h).2⟩
    exact fun v _ _ => v.pos.le
  have same (v u : Row x) (i : I) (hi : i ∈ A v) (hj : i ∈ A u) : r v = r u :=
    (hd v i hi).symm.trans (hd u i hj)
  obtain ⟨g, D, hg, hp⟩ := Matching.select_scaled Row.player Row.wt r Row.pos
    hx.row_cover hl hr same
  refine ⟨D, fun p => ?_, hp, fun p => hv _ _ (hg p).2.1 (hg p).2.2⟩
  have hsub := (hx.row_valid (g p)).1
  rw [(hg p).1] at hsub
  exact (hg p).2.1.trans ((hA _).trans hsub)

/-- Deleting at most r-1 items costs at most T-t. -/
private theorem deletion {r : ℕ} (ht : t ≤ T)
    {C : Finset I} (hc : C.card < r) (h : ∀ i ∈ C, ((r : ℝ) - 1) * inst.val i ≤ T - t) :
    ∑ i ∈ C, inst.val i ≤ T - t := by
  rcases C.eq_empty_or_nonempty with e | hn
  · simpa [e] using sub_nonneg.mpr ht
  obtain ⟨j, hj, hmax⟩ := exists_max_image C inst.val hn
  have hcr : (C.card : ℝ) + 1 ≤ r := by exact_mod_cast hc
  calc
    _ ≤ ∑ _i ∈ C, inst.val j := sum_le_sum hmax
    _ = (C.card : ℝ) * inst.val j := by simp
    _ ≤ ((r : ℝ) - 1) * inst.val j :=
      mul_le_mul_of_nonneg_right (by linarith) (inst.val_nonneg _)
    _ ≤ _ := h j hj

/-- Common count criterion. The actual quota can be smaller than the
divisor when the entire column has fewer than 2r-1 positive items. -/
theorem common_count (r : ℕ) (hr : 0 < r) (ht : t ≤ T)
    (h : ∀ i, 0 < inst.val i → inst.val i < t →
      t ≤ r * inst.val i ∧ ((r : ℝ) - 1) * inst.val i ≤ T - t)
    (hclp : CLPFeasible inst T) : HasAllocation inst t := by
  rcases le_or_gt t 0 with ht0 | ht0
  · exact empty_allocation ht0
  obtain ⟨x, hx⟩ := solution_of_feasible hclp
  apply round_cores hx (fun i => if t ≤ inst.val i then 1 else r)
  intro v
  by_cases hf : ∃ i ∈ v.items, t ≤ inst.val i
  · obtain ⟨i, hi, he⟩ := hf
    refine ⟨{i}, 1, 1, singleton_subset_iff.mpr hi, by simp, by simp [he], ?_⟩
    intro D hD hc
    have e := eq_of_subset_of_card_le hD (by simp [hc])
    simpa [e] using he
  push Not at hf
  let C := v.items.filter fun i => 0 < inst.val i
  have hc : T ≤ ∑ i ∈ C, inst.val i := by
    have e : ∑ i ∈ C, inst.val i = ∑ i ∈ v.items, inst.val i := by
      apply sum_subset (filter_subset _ _)
      intro i hi hn
      exact le_antisymm (not_lt.mp fun h => hn (mem_filter.mpr ⟨hi, h⟩)) (inst.val_nonneg i)
    rw [e]
    exact (hx.row_valid v).2
  have hu (i) (hi : i ∈ C) := h i (mem_filter.mp hi).2 (hf i (mem_filter.mp hi).1)
  have hn : r ≤ C.card := by
    by_contra! hlt
    have := deletion (inst := inst) ht hlt (fun i hi => (hu i hi).2)
    linarith
  refine ⟨C, min r (C.card + 1 - r), r, filter_subset _ _, ⟨hr, min_le_left _ _, by omega⟩,
    fun i hi => ite_eq_right (hf i (mem_filter.mp hi).1).not_ge, ?_⟩
  intro D hD he
  rcases le_total r (C.card + 1 - r) with hle | hle
  · rw [min_eq_left hle] at he
    have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    calc
      t ≤ ∑ _i ∈ D, t / r := by simp [he, mul_div_cancel₀ _ hr'.ne']
      _ ≤ _ := sum_le_sum fun i hi => (div_le_iff₀' hr').mpr (hu i (hD hi)).1
  · rw [min_eq_right hle] at he
    have hs : (C \ D).card < r := by rw [card_sdiff_of_subset hD]; omega
    have := deletion (inst := inst) ht hs (fun i hi => (hu i (mem_sdiff.mp hi).1).2)
    rw [← sum_sdiff hD] at hc
    linarith

theorem spread (κ u : ℝ) (hk : 1 ≤ κ) (hu : 0 < u)
    (h : ∀ i, 0 < inst.val i → inst.val i < T / (1 + κ) →
      u ≤ inst.val i ∧ inst.val i ≤ κ * u)
    (hclp : CLPFeasible inst T) : HasAllocation inst (T / (1 + κ)) := by
  have hp : 0 < 1 + κ := by linarith
  let t := T / (1 + κ)
  rcases le_or_gt t 0 with ht | ht
  · exact empty_allocation ht
  have he : t * (1 + κ) = T := div_mul_cancel₀ _ hp.ne'
  have hk' : 0 ≤ κ := by linarith
  have htt : t ≤ T := by linarith [mul_nonneg ht.le hk']
  let r := ⌈t / u⌉₊
  have hr : 0 < r := Nat.ceil_pos.mpr (div_pos ht hu)
  refine common_count r hr htt (fun i hi hi' => ?_) hclp
  obtain ⟨hl, hu'⟩ := h i hi hi'
  have h1 : t ≤ r * u := (div_le_iff₀ hu).mp (Nat.le_ceil _)
  have h2 : ((r : ℝ) - 1) * u < t := (lt_div_iff₀ hu).mp
    (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (div_pos ht hu).le))
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  refine ⟨h1.trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)), ?_⟩
  calc
    _ ≤ ((r : ℝ) - 1) * (κ * u) := mul_le_mul_of_nonneg_left hu' (sub_nonneg.mpr hr')
    _ = κ * (((r : ℝ) - 1) * u) := mul_left_comm _ _ _
    _ ≤ κ * t := mul_le_mul_of_nonneg_left h2.le hk'
    _ = T - t := by linarith

end SantaClausGap2
