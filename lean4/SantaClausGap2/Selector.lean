module

public import SantaClausGap2.Hall
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The Selector Lemma. There is one slot per player and one per block
of every occurrence. The index type V permits repeated candidates. -/

@[expose] public section
noncomputable section
open Finset
namespace SantaClausGap2.Selector

variable {P I V : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
  [Fintype V] {inst : Instance P I} {t : ℝ}

def uniform (B : Finset I) (i : I) : ℝ := if i ∈ B then 1 / (B.card : ℝ) else 0

def cost (q : ℝ) (a : I) (blocks : Finset (Finset I)) (i : I) :=
  (if a = i then q else 0) + ∑ B ∈ blocks, uniform B i

omit [Fintype I] in
private theorem block_bound (J B : Finset I) (hn : B.Nonempty) :
    (if B ⊆ J then (1 : ℝ) else 0) ≤ ∑ i ∈ J, uniform B i := by
  have hb : 0 < (B.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
  by_cases h : B ⊆ J
  · have e : J.filter (· ∈ B) = B := by
      ext i
      exact mem_filter.trans ⟨And.right, fun hi => ⟨h hi, hi⟩⟩
    simp only [ite_eq_left h, uniform, ← sum_filter, e, sum_const, nsmul_eq_mul]
    simp [hb.ne']
  rw [ite_eq_right h]
  exact sum_nonneg fun _ _ => by
    unfold uniform
    split
    · exact div_nonneg zero_le_one hb.le
    exact le_rfl

omit [Fintype I] in
private theorem player_bound (label : V → P) (q : V → ℝ) (a : V → I)
    (hq : ∀ v, 0 ≤ q v) (hc : ∀ p, 1 ≤ ∑ v with label v = p, q v) (J : Finset I) :
    (∑ p, if (univ.filter fun v => label v = p).image a ⊆ J then (1 : ℝ) else 0) ≤
      ∑ i ∈ J, ∑ v, if a v = i then q v else 0 := by
  let f (v : V) := if a v ∈ J then q v else 0
  have e : ∑ i ∈ J, ∑ v, (if a v = i then q v else 0) = ∑ v, f v := by
    rw [sum_comm]
    simp [f]
  rw [e, ← sum_fiberwise univ label f]
  apply sum_le_sum
  intro p _
  split
  · next h =>
    apply (hc p).trans
    exact sum_le_sum fun v hv => le_of_eq (ite_eq_left (h (mem_image_of_mem a hv))).symm
  exact sum_nonneg fun v _ => by
    unfold f
    split
    · exact hq v
    exact le_rfl

/-- Any target guaranteed by the distinguished item and one representative
from each block of the selected occurrence is attainable simultaneously. -/
theorem select (label : V → P) (q : V → ℝ) (a : V → I) (B : V → Finset (Finset I))
    (hq : ∀ v, 0 ≤ q v) (hc : ∀ p, 1 ≤ ∑ v with label v = p, q v)
    (ha : ∀ v, a v ∈ inst.desires (label v))
    (hb : ∀ v, ∀ b ∈ B v, b.Nonempty ∧ b ⊆ inst.desires (label v))
    (hl : ∀ i, (∑ v, cost (q v) (a v) (B v) i) ≤ 1)
    (hv : ∀ v, ∀ D : Finset I, a v ∈ D → (∀ b ∈ B v, ∃ i ∈ b, i ∈ D) →
      t ≤ ∑ i ∈ D, inst.val i) :
    HasAllocation inst t := by
  classical
  let L := Σ v, ↥(B v)
  let N : P ⊕ L → Finset I := Sum.elim
    (fun p => (univ.filter fun v => label v = p).image a) (fun l => l.2.val)
  have hall (J : Finset I) : (∑ l, if N l ⊆ J then (1 : ℝ) else 0) ≤ J.card := by
    have hsum : (∑ i ∈ J, ∑ v, cost (q v) (a v) (B v) i) ≤ J.card := by
      simpa using sum_le_sum (s := J) fun i _ => hl i
    simp only [cost, sum_add_distrib] at hsum
    rw [Fintype.sum_sum_type]
    apply le_trans _ hsum
    apply add_le_add (player_bound label q a hq hc J)
    rw [Fintype.sum_sigma, sum_comm (s := J)]
    refine sum_le_sum fun v _ => ?_
    rw [sum_comm (s := J), sum_subtype (B v) (fun b => Iff.rfl)]
    exact sum_le_sum fun b _ => block_bound J b.val (hb v b.val b.property).1
  obtain ⟨g, hg, hn⟩ := item_hall N hall
  have top (p : P) : ∃ v, label v = p ∧ a v = g (Sum.inl p) := by
    obtain ⟨v, hv, e⟩ := mem_image.mp (hn (Sum.inl p))
    exact ⟨v, (mem_filter.mp hv).2, e⟩
  choose c hlabel htop using top
  let slots (p : P) : Finset (P ⊕ L) :=
    insert (Sum.inl p) (univ.image (fun b : ↥(B (c p)) => Sum.inr ⟨c p, b⟩))
  let owner : P ⊕ L → P := Sum.elim id (fun l => label l.1)
  have owns (p) (l) (h : l ∈ slots p) : owner l = p := by
    rcases mem_insert.mp h with rfl | h
    · rfl
    obtain ⟨b, _, rfl⟩ := mem_image.mp h
    exact hlabel p
  refine ⟨fun p => (slots p).image g, ?_, ?_, ?_⟩
  · intro p
    apply image_subset_iff.mpr
    intro l hl
    rcases mem_insert.mp hl with rfl | h
    · rw [← htop]
      simpa [hlabel] using ha (c p)
    obtain ⟨b, _, rfl⟩ := mem_image.mp h
    have he := (hb _ _ b.property).2 (hn (Sum.inr ⟨c p, b⟩))
    rwa [hlabel] at he
  · intro p q h
    rw [disjoint_image hg]
    exact disjoint_left.mpr fun l hp hq => h ((owns p l hp).symm.trans (owns q l hq))
  intro p
  apply hv (c p)
  · rw [htop]
    exact mem_image_of_mem _ (mem_insert_self _ _)
  intro b h
  let l : P ⊕ L := Sum.inr ⟨c p, ⟨b, h⟩⟩
  exact ⟨g l, hn l, mem_image_of_mem g (mem_insert_of_mem
    (mem_image_of_mem _ (mem_univ (⟨b, h⟩ : ↥(B (c p))))))⟩

end SantaClausGap2.Selector
