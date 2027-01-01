module

public import SantaClausGap2.Hall
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Sorted slots without interval arithmetic. A slot ending at integer j can
take any item whose strictly higher prefix has mass less than j. This
handles ties directly and rounds every prefix down by less than one. -/

@[expose] public section
noncomputable section
open Finset
namespace SantaClausGap2.SortedSlots

variable {I : Type*} [DecidableEq I]

/-- Sum the prefix inequalities by peeling off the lowest value layer. -/
private theorem layers (s : Finset I) (v a : I → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hv : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ B)
    (h : ∀ t : ℝ, 0 < t → (∑ i ∈ s with t ≤ v i, a i) ≤ 1) :
    ∑ i ∈ s, v i * a i ≤ B := by
  induction s using Finset.strongInductionOn generalizing v B with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e | hn
    · simpa [e] using hB
    obtain ⟨i, hi, hm⟩ := exists_min_image s v hn
    have hlo : v i * (∑ j ∈ s, a j) ≤ v i := by
      rcases (hv i hi).1.eq_or_lt with e | hp
      · simp [← e]
      have he := h (v i) hp
      rw [filter_true_of_mem hm] at he
      exact mul_le_of_le_one_right hp.le he
    have hu : ∑ j ∈ s.erase i, (v j - v i) * a j ≤ B - v i := by
      refine ih (s.erase i) (erase_ssubset hi) (fun j => v j - v i) (B - v i)
        (sub_nonneg.mpr (hv i hi).2) ?_ ?_
      · intro j hj
        have hjs := mem_of_mem_erase hj
        exact ⟨sub_nonneg.mpr (hm j hjs), sub_le_sub_right (hv j hjs).2 _⟩
      intro t ht
      have he : (s.erase i).filter (fun j => t ≤ v j - v i) =
          s.filter (fun j => t + v i ≤ v j) := by
        ext j
        simp only [mem_filter, mem_erase, le_sub_iff_add_le]
        exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h =>
          ⟨⟨fun e => by subst j; linarith [h.2], h.1⟩, h.2⟩⟩
      rw [he]
      exact h _ (add_pos_of_pos_of_nonneg ht (hv i hi).1)
    rw [sum_erase_eq_sub hi, sub_self, zero_mul, sub_zero] at hu
    simp only [sub_mul, sum_sub_distrib, ← mul_sum] at hu
    linarith

variable (v m : I → ℝ) (s : Finset I)

private def count := ⌊∑ i ∈ s, m i⌋₊

private def neighbors (j : Fin (count m s)) :=
  s.filter fun i => (∑ u ∈ s with v i < v u, m u) < (j.val : ℝ) + 1

private theorem cost (hm : ∀ i, 0 ≤ m i) (J : Finset I) :
    (∑ j, if neighbors v m s j ⊆ J then (1 : ℝ) else 0) ≤ ∑ i ∈ J, m i := by
  let L := univ.filter (fun j => neighbors v m s j ⊆ J)
  have hle (j : Fin (count m s)) (hj : j ∈ L) : (j.val : ℝ) + 1 ≤ ∑ i ∈ J, m i := by
    by_cases hs : s ⊆ J
    · have hj' : j.val + 1 ≤ count m s := j.isLt
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (f := m) (fun i _ _ => hm i))
      have hsum := Nat.floor_le (sum_nonneg (s := s) fun i _ => hm i)
      exact le_trans (by exact_mod_cast hj') hsum
    obtain ⟨i, hi, hmax⟩ := exists_max_image (s \ J) v (sdiff_nonempty.mpr hs)
    obtain ⟨his, hij⟩ := mem_sdiff.mp hi
    have hsub : s.filter (fun u => v i < v u) ⊆ J := by
      intro u hu
      obtain ⟨hus, hgt⟩ := mem_filter.mp hu
      exact by_contra fun hn => hgt.not_ge (hmax u (mem_sdiff.mpr ⟨hus, hn⟩))
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (f := m) (fun u _ _ => hm u))
    exact not_lt.mp fun h => hij ((mem_filter.mp hj).2 (mem_filter.mpr ⟨his, h⟩))
  have hnn := sum_nonneg (s := J) fun i _ => hm i
  have hcard : L.card ≤ ⌊∑ i ∈ J, m i⌋₊ := by
    rw [← card_range ⌊∑ i ∈ J, m i⌋₊]
    refine card_le_card_of_injOn Fin.val (fun j hj => mem_range.mpr ?_) Fin.val_injective.injOn
    exact (Nat.le_floor_iff hnn).mpr (by simpa using hle j hj)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact le_trans (Nat.cast_le.mpr hcard) (Nat.floor_le hnn)

private theorem guarantee (hm : ∀ i, 0 ≤ m i) {D : Finset I} (hs : D ⊆ s)
    (g : Fin (count m s) → I) (hg : Function.Injective g)
    (hn : ∀ j, g j ∈ neighbors v m s j ∧ g j ∈ D)
    (B : ℝ) (hB : 0 ≤ B) (hv : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ B) :
    (∑ i ∈ s, m i * v i) ≤ (∑ i ∈ D, v i) + B := by
  let a (i : I) := m i - if i ∈ D then 1 else 0
  have h (t : ℝ) (_ht : 0 < t) : (∑ i ∈ s with t ≤ v i, a i) ≤ 1 := by
    let U := s.filter fun i => t ≤ v i
    let n := ⌊∑ i ∈ U, m i⌋₊
    have hfloor : (n : ℝ) ≤ ∑ i ∈ U, m i := Nat.floor_le (sum_nonneg fun i _ => hm i)
    have hle : n ≤ count m s :=
      Nat.floor_mono (sum_le_sum_of_subset_of_nonneg (filter_subset _ s) fun i _ _ => hm i)
    have hcard : n ≤ (U.filter (· ∈ D)).card := by
      rw [← Fintype.card_fin n, ← card_univ]
      apply card_le_card_of_injOn (fun j : Fin n => g (Fin.castLE hle j)) _
        (hg.comp (Fin.castLE_injective hle)).injOn
      intro j _
      let l := Fin.castLE hle j
      obtain ⟨hmem, hd⟩ := hn l
      obtain ⟨hls, hlt⟩ := mem_filter.mp hmem
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hls, ?_⟩, hd⟩
      by_contra! hlt'
      have hsub : U ⊆ s.filter (fun i => v (g l) < v i) := by
        intro i hi
        obtain ⟨his, hv⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨his, hlt'.trans_le hv⟩
      have h1 : (l.val : ℝ) + 1 ≤ n := by
        exact_mod_cast (show l.val + 1 ≤ n from j.isLt)
      exact hlt.not_ge ((h1.trans hfloor).trans
        (sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hm i))
    have hc : (n : ℝ) ≤ (U.filter (· ∈ D)).card := Nat.cast_le.mpr hcard
    change ∑ i ∈ U, a i ≤ 1
    simp only [a, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have he : (∑ i ∈ U, m i) < n + (1 : ℝ) := Nat.lt_floor_add_one _
    linarith
  have hsum := layers s v a B hB hv h
  have he : s.filter (· ∈ D) = D := by
    ext i
    exact mem_filter.trans ⟨And.right, fun h => ⟨hs h, h⟩⟩
  simp only [a, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, ← sum_filter,
    he] at hsum
  simp_rw [mul_comm (m _) _]
  linarith

variable {P : Type*} [Fintype P] [DecidableEq P] [Fintype I]
  {inst : Instance P I} {T : ℝ}

theorem round (x : P → I → ℝ) (hx : ∀ p i, 0 ≤ x p i)
    (hc : ∀ i, (∑ p, x p i) ≤ 1)
    (hp : ∀ p, T ≤ ∑ i ∈ inst.desires p, x p i * inst.val i)
    (B : ℝ) (hB : 0 ≤ B) (hv : ∀ i, inst.val i ≤ B) : HasAllocation inst (T - B) := by
  let L (p : P) := Fin (count (x p) (inst.desires p))
  let N (l : Σ p, L p) := neighbors inst.val (x l.1) (inst.desires l.1) l.2
  have hall (J : Finset I) : (∑ l, if N l ⊆ J then (1 : ℝ) else 0) ≤ J.card := by
    rw [Fintype.sum_sigma]
    apply le_trans (sum_le_sum fun p _ => cost inst.val (x p) (inst.desires p) (hx p) J)
    rw [sum_comm]
    simpa using sum_le_sum (s := J) fun i _ => hc i
  obtain ⟨g, hg, hn⟩ := item_hall N hall
  let f (p : P) (j : L p) := g ⟨p, j⟩
  let D (p : P) := univ.image (f p)
  have hsub (p : P) : D p ⊆ inst.desires p :=
    image_subset_iff.mpr fun j _ => (mem_filter.mp (hn ⟨p, j⟩)).1
  refine ⟨D, hsub, ?_, fun p => ?_⟩
  · intro p q h
    apply disjoint_left.mpr
    intro i hi hi'
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    obtain ⟨k, _, e⟩ := mem_image.mp hi'
    exact h (congrArg Sigma.fst (hg e.symm))
  · have hinj : Function.Injective (f p) := fun _ _ e => eq_of_heq (Sigma.mk.inj (hg e)).2
    exact sub_le_iff_le_add.mpr ((hp p).trans (guarantee inst.val _ _ (hx p) (hsub p)
      (f p) hinj (fun j => ⟨hn ⟨p, j⟩, mem_image_of_mem _ (mem_univ _)⟩)
      B hB (fun i _ => ⟨inst.val_nonneg i, hv i⟩)))

/-- LP marginals meet the fractional value target on the desired items. -/
theorem from_clp (hclp : CLPFeasible inst T) (B : ℝ) (hB : 0 ≤ B)
    (hv : ∀ i, inst.val i ≤ B) (ht : 0 ≤ T) : HasAllocation inst (T - B) := by
  obtain ⟨x, hx⟩ := solution_of_feasible hclp
  let m (p : P) (i : I) := ∑ C with i ∈ C, x p C
  apply round m (fun p i => sum_nonneg fun C _ => hx.nn p C) hx.cap _ B hB hv
  intro p
  calc
    T ≤ ∑ C, x p C * T := by
      rw [← sum_mul]
      exact le_mul_of_one_le_left ht (hx.cover p)
    _ ≤ ∑ C, ∑ i ∈ inst.desires p, if i ∈ C then x p C * inst.val i else 0 := by
      apply sum_le_sum
      intro C _
      by_cases h : x p C = 0
      · simp [h]
      obtain ⟨hs, he⟩ := hx.valid _ _ h
      have eq : (inst.desires p).filter (· ∈ C) = C := by
        ext i
        exact mem_filter.trans ⟨And.right, fun h => ⟨hs h, h⟩⟩
      rw [← sum_filter, eq, ← mul_sum]
      exact mul_le_mul_of_nonneg_left he (hx.nn _ _)
    _ = _ := by
      rw [sum_comm]
      simp only [m, sum_mul, sum_filter, ite_mul, zero_mul]

end SantaClausGap2.SortedSlots
