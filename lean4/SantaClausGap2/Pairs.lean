module

public import SantaClausGap2.Selector
public import Mathlib.Data.Finset.Max

/-! Pair consecutive items after the largest. The induction removes the
two largest and joins the second to the distinguished item of the tail. -/

@[expose] public section
open Finset
namespace SantaClausGap2.Selector

variable {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
  {inst : Instance P I} {T : ℝ} {x : P → Finset I → ℝ}

private theorem pairs (inst : Instance P I) (C : Finset I) (hn : C.Nonempty) :
    ∃ a ∈ C, ∃ B : Finset (Finset I),
      (∀ b ∈ B, b.Nonempty ∧ b ⊆ C.erase a) ∧
      (∀ i, (∑ b ∈ B, uniform b i) ≤ if i ∈ C.erase a then (1 / 2 : ℝ) else 0) ∧
      ∀ D : Finset I, (∀ b ∈ B, ∃ i ∈ b, i ∈ D) →
        (∑ i ∈ C, inst.val i) ≤ 2 * (inst.val a + ∑ i ∈ D, inst.val i) := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    obtain ⟨a, ha, hmax⟩ := exists_max_image C inst.val hn
    refine ⟨a, ha, ?_⟩
    by_cases hc : C.card ≤ 2
    · refine ⟨∅, by simp, fun i => ?_, fun D _ => ?_⟩
      · rw [sum_empty]
        split <;> norm_num
      have ht := sum_le_sum hmax
      rw [sum_const, nsmul_eq_mul] at ht
      have hle : (C.card : ℝ) ≤ 2 := by exact_mod_cast hc
      have hD := sum_nonneg (s := D) fun i _ => inst.val_nonneg i
      linarith [mul_le_mul_of_nonneg_right hle (inst.val_nonneg a)]
    have hn' : (C.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha]; omega)
    obtain ⟨m, hm, hm'⟩ := exists_max_image (C.erase a) inst.val hn'
    let E := (C.erase a).erase m
    have hE : E.Nonempty :=
      card_pos.mp (by unfold E; rw [card_erase_of_mem hm, card_erase_of_mem ha]; omega)
    obtain ⟨u, hu, B, hb, hw, hv⟩ := ih E
      (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset ha)) hE
    have hum := (mem_erase.mp hu).1
    have hsub : E.erase u ⊆ C.erase a :=
      (erase_subset _ _).trans (erase_subset _ _)
    have hpair : ({m, u} : Finset I) ⊆ C.erase a := by
      exact insert_subset hm (singleton_subset_iff.mpr (mem_of_mem_erase hu))
    have hdis (i : I) (hi : i ∈ ({m, u} : Finset I)) : i ∉ E.erase u := by
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [E]
    have hnew : ({m, u} : Finset I) ∉ B :=
      fun h => hdis m (by simp) ((hb _ h).2 (by simp))
    refine ⟨insert {m, u} B, ?_, ?_, ?_⟩
    · intro b h
      rcases mem_insert.mp h with rfl | h
      · exact ⟨by simp, hpair⟩
      exact ⟨(hb b h).1, (hb b h).2.trans hsub⟩
    · intro i
      rw [sum_insert hnew]
      specialize hw i
      by_cases hi : i ∈ ({m, u} : Finset I)
      · rw [ite_eq_right (hdis _ hi)] at hw
        rw [uniform, ite_eq_left hi, ite_eq_left (hpair hi), card_pair hum.symm,
          Nat.cast_ofNat]
        exact add_le_of_nonpos_right hw
      rw [uniform, ite_eq_right hi, zero_add]
      apply hw.trans
      by_cases he : i ∈ E.erase u
      · simp [he, hsub he]
      rw [ite_eq_right he]
      split <;> norm_num
    intro D hD
    obtain ⟨i, hi, hid⟩ := hD {m, u} (mem_insert_self _ _)
    have hval : inst.val u ≤ inst.val i := by
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hm' u (mem_of_mem_erase hu)
      exact le_rfl
    have htail : ∀ b ∈ B, ∃ j ∈ b, j ∈ D.erase i := by
      intro b h
      obtain ⟨j, hj, hd⟩ := hD b (mem_insert_of_mem h)
      exact ⟨j, hj, mem_erase.mpr ⟨fun e => hdis _ hi (e ▸ (hb _ h).2 hj), hd⟩⟩
    specialize hv _ htail
    unfold E at hv
    rw [sum_erase_eq_sub hm, sum_erase_eq_sub ha, sum_erase_eq_sub hid] at hv
    linarith [hmax m (mem_of_mem_erase hm)]

/-- Positive old weights pay for the player slot. A half unit pays for
each occurrence of an item in a retained pair. -/
theorem half (hx : Solution inst T x)
    (hh : ∀ p C, 0 < x p C → 1 / 2 ≤ x p C) : HasAllocation inst (T / 2) := by
  rcases le_or_gt T 0 with ht | ht
  · exact empty_allocation (by linarith)
  have hn (v : Row x) : v.items.Nonempty := by
    by_contra! he
    have h := (hx.row_valid v).2
    rw [he, sum_empty] at h
    exact ht.not_ge h
  choose a ha B hb hw hv using fun v : Row x => pairs inst v.items (hn v)
  apply select Row.player Row.wt a B (fun v => v.pos.le) hx.row_cover
    (fun v => (hx.row_valid v).1 (ha v))
    (fun v b h => ⟨(hb v b h).1,
      (hb v b h).2.trans ((erase_subset _ _).trans (hx.row_valid v).1)⟩)
  · intro i
    apply le_trans _ (hx.row_cap i)
    rw [sum_filter]
    apply sum_le_sum
    intro v _
    apply (add_le_add_right (hw v i) (if a v = i then v.wt else 0)).trans
    by_cases h : a v = i
    · subst i
      simp [ha v]
    rw [ite_eq_right h, zero_add]
    by_cases hi : i ∈ v.items
    · rw [ite_eq_left hi, ite_eq_left (mem_erase.mpr ⟨Ne.symm h, hi⟩)]
      exact hh _ _ v.pos
    simp [hi]
  intro v D hd hD
  have hhit : ∀ b ∈ B v, ∃ j ∈ b, j ∈ D.erase (a v) := by
    intro b h
    obtain ⟨j, hj, hj'⟩ := hD b h
    exact ⟨j, hj, mem_erase.mpr ⟨(mem_erase.mp ((hb v b h).2 hj)).1, hj'⟩⟩
  have he := (hx.row_valid v).2.trans (hv v _ hhit)
  rw [add_sum_erase _ _ hd] at he
  linarith

end SantaClausGap2.Selector
