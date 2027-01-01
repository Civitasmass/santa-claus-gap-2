module

public import SantaClausGap2.Columns
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.Ring

/-! The sharp cluster example. There are d+1 pools of d+1 small items
and d common large items. Each pool has a resident and a second player.
The common items are available only to second players. -/

@[expose] public section
noncomputable section
open Finset
namespace SantaClausGap2.Sharp

private theorem uniform_feasible {P I J : Type*} [Fintype P] [DecidableEq P]
    [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]
    {inst : Instance P I} {T : ℝ} (C : P → J → Finset I)
    (hv : ∀ p j, C p j ⊆ inst.desires p ∧ T ≤ ∑ i ∈ C p j, inst.val i)
    (hl : ∀ i : I, (∑ p, ∑ j, if i ∈ C p j then (1 : ℝ) else 0) ≤ Fintype.card J) :
    CLPFeasible inst T := by
  let w := (Fintype.card J : ℝ)⁻¹
  have hpos : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he : (Fintype.card J : ℝ) * w = 1 := mul_inv_cancel₀ hpos.ne'
  let x (p : P) (D : Finset I) := ∑ j with C p j = D, w
  refine ⟨x, fun _ _ => sum_nonneg fun _ _ => (inv_pos.mpr hpos).le, ?_, ?_, ?_⟩
  · intro p D h
    obtain ⟨j, hj, _⟩ := exists_ne_zero_of_sum_ne_zero h
    rw [← (mem_filter.mp hj).2]
    exact hv _ _
  · intro p
    unfold x
    rw [sum_fiberwise, sum_const, card_univ, nsmul_eq_mul, he]
  intro i
  have hsum (p) : (∑ D with i ∈ D, x p D) = (∑ j, if i ∈ C p j then (1 : ℝ) else 0) * w := by
    simp only [x, sum_filter (p := fun j => C p j = _)]
    rw [sum_comm, sum_mul]
    simp [ite_mul]
  simp_rw [hsum, ← sum_mul]
  exact (mul_le_mul_of_nonneg_right (hl i) (inv_pos.mpr hpos).le).trans_eq he

abbrev Index (d : ℕ) := Option (Fin d)
abbrev Player (d : ℕ) := Index d × Bool
abbrev Item (d : ℕ) := (Index d × Index d) ⊕ Fin d

variable {d : ℕ}

def pool (p : Index d) : Finset (Item d) := univ.image fun j => Sum.inl (p, j)

private theorem card_pool (p : Index d) : (pool p).card = d + 1 := by
  have hi : Function.Injective (fun j : Index d => (Sum.inl (p, j) : Item d)) :=
    fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2
  rw [pool, card_image_of_injective _ hi, card_univ, Fintype.card_option, Fintype.card_fin]

def cluster (d : ℕ) (u : ℝ) (hu : 0 < u) : Instance (Player d) (Item d) where
  val := Sum.elim (fun _ => u) (fun _ => d * u)
  val_nonneg i := by
    cases i
    · exact hu.le
    exact mul_nonneg (Nat.cast_nonneg _) hu.le
  desires p := if p.2 then pool p.1 ∪ univ.image Sum.inr else pool p.1

private def choice (p : Player d) (j : Index d) : Finset (Item d) :=
  if p.2 then j.elim (pool p.1) (fun k => {Sum.inr k})
  else (pool p.1).erase (Sum.inl (p.1, j))

private theorem count (i : Item d) :
    (∑ p : Player d, ∑ j : Index d, if i ∈ choice p j then (1 : ℝ) else 0) =
      Fintype.card (Index d) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rcases i with ⟨p, k⟩ | i
  · rw [sum_eq_single p]
    · have hr : (∑ j, if Sum.inl (p, k) ∈ choice (p, false) j then (1 : ℝ) else 0) = d := by
        have e : univ.filter (fun j => Sum.inl (p, k) ∈ choice (p, false) j) =
            univ.erase k := by
          ext j
          simp [choice, pool, ne_comm]
        rw [← sum_filter, e, sum_const, card_erase_of_mem (mem_univ _), card_univ,
          Fintype.card_option, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      rw [hr, Fintype.sum_option]
      simp [choice, pool, Option.elim, Index, add_comm]
    · intro q _ hq
      rw [Fintype.sum_option]
      simp [choice, pool, Option.elim, hq, Ne.symm hq]
    simp
  have h (p : Index d) :
      (∑ j, if Sum.inr i ∈ choice (p, true) j then (1 : ℝ) else 0) = 1 := by
    rw [Fintype.sum_option]
    simp [choice, pool, Option.elim]
  simp_rw [h]
  simp [choice, pool]

variable {u : ℝ} (hu : 0 < u)

private theorem small_sum (p : Index d) {D : Finset (Item d)} (hs : D ⊆ pool p) :
    ∑ i ∈ D, (cluster d u hu).val i = (D.card : ℝ) * u := by
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro i hi
  obtain ⟨j, _, rfl⟩ := mem_image.mp (hs hi)
  rfl

theorem feasible (d : ℕ) : CLPFeasible (cluster d u hu) (d * u) := by
  apply uniform_feasible choice _ (fun i => (count i).le)
  rintro ⟨p, b⟩ j
  cases b
  · have hj : (Sum.inl (p, j) : Item d) ∈ pool p :=
      mem_image_of_mem (fun k => Sum.inl (p, k)) (mem_univ _)
    refine ⟨erase_subset _ _, ?_⟩
    change _ ≤ ∑ i ∈ (pool p).erase (Sum.inl (p, j)), _
    rw [small_sum hu p (erase_subset _ _), card_erase_of_mem hj, card_pool, Nat.add_sub_cancel]
  cases j with
  | none =>
    refine ⟨subset_union_left, ?_⟩
    change _ ≤ ∑ i ∈ pool p, _
    rw [small_sum hu p (Subset.refl _), card_pool, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact le_add_of_nonneg_right hu.le
  | some j =>
    refine ⟨singleton_subset_iff.mpr (mem_union_right _ (mem_image_of_mem _ (mem_univ j))), ?_⟩
    change _ ≤ ∑ i ∈ ({Sum.inr j} : Finset (Item d)), _
    rw [sum_singleton]
    exact le_rfl

/-- At least one second player misses the common items. Both players in
that pool must then split its 2r+1 small items. -/
theorem upper (r : ℕ) {t : ℝ} (h : HasAllocation (cluster (2*r) u hu) t) :
    t ≤ (r : ℝ) * u := by
  obtain ⟨D, hd, hp, hv⟩ := h
  have miss : ∃ p, D (p, true) ⊆ pool p := by
    by_contra! hn
    have hall (p : Index (2*r)) : ∃ j, Sum.inr j ∈ D (p, true) := by
      obtain ⟨i, hi, hi'⟩ := not_subset.mp (hn p)
      have hs : i ∈ pool p ∪ univ.image Sum.inr := hd (p, true) hi
      obtain ⟨j, _, rfl⟩ := mem_image.mp ((mem_union.mp hs).resolve_left hi')
      exact ⟨j, hi⟩
    choose f hf using hall
    have hi : Function.Injective f := by
      intro p q he
      by_contra hne
      exact disjoint_left.mp (hp (p, true) (q, true) (by simp [hne]))
        (hf p) (by rw [he]; exact hf q)
    have := Fintype.card_le_of_injective f hi
    simp [Index] at this
  obtain ⟨p, hsub⟩ := miss
  have hres : D (p, false) ⊆ pool p := hd _
  have hc := card_le_card (union_subset hres hsub)
  rw [card_union_of_disjoint (hp _ _ (by simp)), card_pool] at hc
  have val (b : Bool) (hs : D (p, b) ⊆ pool p) (hle : (D (p, b)).card ≤ r) : t ≤ r * u := by
    have h := hv (p, b)
    rw [small_sum hu _ hs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hu.le)
  by_cases he : (D (p, false)).card ≤ r
  · exact val false hres he
  exact val true hsub (by omega)

end SantaClausGap2.Sharp
