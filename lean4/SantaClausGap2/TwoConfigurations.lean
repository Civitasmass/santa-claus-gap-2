module

public import SantaClausGap2.Pairs

/-! Promote weights above one half to one, preserve ties, discard
smaller weights. This preserves capacity on every item. -/

@[expose] public section
noncomputable section
open Finset
namespace SantaClausGap2.Selector

private def promote (a : ℝ) := if 1 / 2 < a then 1 else if a = 1 / 2 then (1 / 2 : ℝ) else 0

private theorem promote_nn (a : ℝ) : 0 ≤ promote a := by
  unfold promote
  split_ifs <;> norm_num

private theorem promote_half (a : ℝ) (h : 0 < promote a) : 1 / 2 ≤ promote a := by
  unfold promote at h ⊢
  split_ifs at h ⊢ <;> norm_num at *

private theorem promote_zero {a : ℝ} (h : a < 1 / 2) : promote a = 0 := by
  rw [promote, ite_eq_right h.not_gt, ite_eq_right h.ne]

private theorem capacity {L : Type*} [Fintype L] [DecidableEq L] (a : L → ℝ)
    (hn : ∀ l, 0 ≤ a l) (hc : ∑ l, a l ≤ 1) : ∑ l, promote (a l) ≤ 1 := by
  by_cases h : ∃ l, 1 / 2 < a l
  · obtain ⟨l, hl⟩ := h
    rw [sum_eq_single l]
    · simp only [promote, hl, ite_true, le_refl]
    · intro j _ hj
      have he : a l + a j ≤ 1 := by
        apply le_trans _ hc
        rw [← add_sum_erase _ _ (mem_univ l)]
        exact add_le_add_right (single_le_sum (f := a) (fun k _ => hn k)
          (mem_erase.mpr ⟨hj, mem_univ j⟩)) _
      exact promote_zero (by linarith)
    simp
  push Not at h
  apply le_trans _ hc
  apply sum_le_sum
  intro l _
  rcases (h l).eq_or_lt with he | he
  · simp [promote, he]
  rw [promote_zero he]
  exact hn l

private theorem coverage {L : Type*} [Fintype L] (a : L → ℝ)
    (hn : ∀ l, 0 ≤ a l) (hc : 1 ≤ ∑ l, a l)
    (hs : (univ.filter fun l => 0 < a l).card ≤ 2) : 1 ≤ ∑ l, promote (a l) := by
  by_cases h : ∃ l, 1 / 2 < a l
  · obtain ⟨l, hl⟩ := h
    apply le_trans _ (single_le_sum (f := fun l => promote (a l))
      (fun _ _ => promote_nn _) (mem_univ l))
    simp only [promote, hl, ite_true, le_refl]
  push Not at h
  let S := univ.filter fun l => 0 < a l
  have he : ∑ l ∈ S, a l = ∑ l, a l := by
    apply sum_subset (subset_univ _)
    intro l _ hl
    exact le_antisymm (not_lt.mp fun h => hl (mem_filter.mpr ⟨mem_univ _, h⟩)) (hn l)
  have hsum : ∑ _l ∈ S, (1 / 2 : ℝ) ≤ 1 := by
    have hcard : (S.card : ℝ) ≤ 2 := by exact_mod_cast hs
    rw [sum_const, nsmul_eq_mul]
    linarith
  rw [← he] at hc
  apply hc.trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun l _ _ => promote_nn (a l)))
  refine sum_le_sum fun l hl => ?_
  have ht : a l = 1 / 2 := by
    by_contra hne
    have hlt := sum_lt_sum (s := S) (f := a) (g := fun _ => 1 / 2)
      (fun j _ => h j) ⟨l, hl, lt_of_le_of_ne (h l) hne⟩
    exact hlt.not_ge (hsum.trans hc)
  simp [promote, ht]

variable {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
  {inst : Instance P I} {T : ℝ} {x : P → Finset I → ℝ}

theorem two (hx : Solution inst T x)
    (hs : ∀ p, (univ.filter fun C => 0 < x p C).card ≤ 2) : HasAllocation inst (T / 2) := by
  let y (p : P) (C : Finset I) := promote (x p C)
  have hz : promote 0 = 0 := promote_zero (by norm_num)
  have hy : Solution inst T y := by
    refine ⟨fun _ _ => promote_nn _, ?_, fun p => coverage (x p) (hx.nn p) (hx.cover p)
      (hs p), ?_⟩
    · intro p C h
      exact hx.valid p C (fun he => h (by simp [y, he, hz]))
    intro i
    let a (v : P × Finset I) := if i ∈ v.2 then x v.1 v.2 else 0
    have hn (v) : 0 ≤ a v := by
      unfold a
      split
      · exact hx.nn _ _
      exact le_rfl
    have hc : ∑ v, a v ≤ 1 := by
      rw [Fintype.sum_prod_type]
      simp only [a, ← sum_filter]
      exact hx.cap i
    have h := capacity a hn hc
    rw [Fintype.sum_prod_type] at h
    simpa only [a, apply_ite promote, hz, ← sum_filter] using h
  exact half hy fun p C => promote_half (x p C)

end SantaClausGap2.Selector
