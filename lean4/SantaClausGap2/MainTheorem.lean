module

public import SantaClausGap2.Bands
public import SantaClausGap2.Sharp
public import SantaClausGap2.SortedSlots
public import SantaClausGap2.TwoConfigurations

/-! Configuration LP rounding theorems and the standalone matching-complex
bound. All allocation thresholds and item values are in the original units. -/

public section
open Finset
namespace SantaClausGap2

section Quotas

open Simplicial Matching

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- Equation (7). The cochain has positive energy, so dividing by its energy
gives the normalized moment. The masks mark a matching on every face. -/
theorem matching_complex_quota_bound_weighted
    (A : V → Finset I) (b : V → ℕ) (w : V → ℝ) (k : ℕ)
    (hw : ∀ v, 0 < w v) (h : Nonbounding (Matching.complex A b) Set.univ k) :
    ∃ H f, Masks A b H ∧ f ∈ chains (Matching.complex A b) Set.univ k ∧
      0 < energy w f ∧
      (∑ v, w v * ((A v).card - (b v : ℝ) + 1)) * energy w f ≤
        moment w f (fun S => ∑ i ∈ H S, ∑ v with i ∈ A v, w v) := by
  rw [← coe_univ] at h
  obtain ⟨H, f, hm, hf, hn, he⟩ := weighted_moment hw h
  rw [coe_univ] at hf
  exact ⟨H, f, hm, hf, energy_pos hw hn, he⟩

/-- A nonbounding augmented cycle of size k forces total credit at most rk.
The conclusion includes rows with more slots than neighbors. -/
theorem matching_complex_quota_bound
    (A : V → Finset I) (b : V → ℕ) (w : V → ℝ) (r k : ℕ)
    (hw : ∀ v, 0 < w v) (hb : ∀ v, b v ≤ r)
    (hl : ∀ i, (∑ v with i ∈ A v, w v) ≤ 1)
    (h : Nonbounding (Matching.complex A b) Set.univ k) :
    (∑ v, w v * ((A v).card - (b v : ℝ) + 1)) ≤ (r : ℝ) * k := by
  rw [← coe_univ] at h
  obtain ⟨S, _, hs, D, hd, _, he⟩ := weighted_bound hw h
  apply he.trans
  calc
    _ ≤ ∑ _v ∈ S, (r : ℝ) := by
      refine sum_le_sum fun v hv => ?_
      apply le_trans (sum_le_sum (s := D v) fun i _ => hl i)
      simpa [(hd v hv).2] using (Nat.cast_le (α := ℝ)).mpr (hb v)
    _ = _ := by simp [hs, mul_comm]

end Quotas

variable {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]

/-- One reciprocal band below the half threshold. -/
theorem santa_claus_single_band_gap_two
    (inst : Instance P I) (T : ℝ) (r : ℕ) (hr : 2 ≤ r)
    (hband : ∀ i : I, 0 < inst.val i → inst.val i < T / 2 →
      T ≤ 2 * (r : ℝ) * inst.val i ∧ 2 * ((r : ℝ) - 1) * inst.val i < T)
    (hclp : CLPFeasible inst T) :
    HasAllocation inst (T / 2) := by
  rcases le_or_gt T 0 with ht | ht
  · exact empty_allocation (by linarith)
  refine common_count r (by omega) (by linarith) (fun i hi hi' => ?_) hclp
  obtain ⟨hl, hu⟩ := hband i hi hi'
  constructor <;> linarith

/-- Sorted-slot rounding when no item reaches half the LP target. -/
theorem santa_claus_no_fat_gap_two
    (inst : Instance P I) (T : ℝ)
    (hsmall : ∀ i : I, inst.val i < T / 2)
    (hclp : CLPFeasible inst T) :
    HasAllocation inst (T / 2) := by
  rcases le_or_gt T 0 with ht | ht
  · exact empty_allocation (by linarith)
  simpa only [sub_half] using SortedSlots.from_clp hclp (T / 2) (by linarith)
    (fun i => (hsmall i).le) ht.le

/-- Arbitrary large items, and a multiplicative spread bound on the rest. -/
theorem santa_claus_bounded_spread
    (inst : Instance P I) (T κ umin : ℝ)
    (hκ1 : 1 ≤ κ) (hκ2 : κ < 2) (hu : 0 < umin)
    (hspread : ∀ i : I, 0 < inst.val i → inst.val i < T / (1 + κ) →
      umin ≤ inst.val i ∧ inst.val i ≤ κ * umin)
    (hclp : CLPFeasible inst T) :
    HasAllocation inst (T / (1 + κ)) := by
  have hk : κ ∈ Set.Ico (1 : ℝ) 2 := ⟨hκ1, hκ2⟩
  exact spread κ umin hk.1 hu hspread hclp

/-- Adjacent bands [1/(r+1), 1/(r-1)) in units of the output threshold. -/
theorem santa_claus_adjacent_bands
    (inst : Instance P I) (T : ℝ) (r : ℕ) (hr : 2 ≤ r)
    (hband : ∀ i, 0 < inst.val i → inst.val i < T / (2 + 1 / ((r : ℝ) - 1)) →
      T / (2 + 1 / ((r : ℝ) - 1)) ≤ ((r : ℝ) + 1) * inst.val i ∧
      ((r : ℝ) - 1) * inst.val i < T / (2 + 1 / ((r : ℝ) - 1)))
    (hclp : CLPFeasible inst T) :
    HasAllocation inst (T / (2 + 1 / ((r : ℝ) - 1))) := by
  let t := T / (2 + 1 / ((r : ℝ) - 1))
  rcases le_or_gt t 0 with ht | ht
  · exact empty_allocation ht
  have hp : 0 < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hq := div_pos zero_lt_one hp
  have he : t * (2 + 1 / ((r : ℝ) - 1)) = T := div_mul_cancel₀ _ (by linarith)
  have hle : t ≤ T := by linarith [mul_pos ht hq]
  refine common_count (r + 1) (Nat.succ_pos _) hle (fun i hi hi' => ?_) hclp
  obtain ⟨hl, hu⟩ := hband i hi hi'
  change ((r : ℝ) - 1) * inst.val i < t at hu
  have hv : inst.val i < t / ((r : ℝ) - 1) := (lt_div_iff₀' hp).mpr hu
  rw [show t / ((r : ℝ) - 1) = t * (1 / ((r : ℝ) - 1)) by rw [← mul_div_assoc, mul_one]] at hv
  rw [Nat.cast_add, Nat.cast_one]
  exact ⟨hl, by linarith⟩

/-- Every instance with at most two positive item values. -/
theorem santa_claus_two_value_gap_two
    (inst : Instance P I) (T a b : ℝ)
    (htwo : ∀ i : I, 0 < inst.val i → inst.val i = a ∨ inst.val i = b)
    (hclp : CLPFeasible inst T) :
    HasAllocation inst (T / 2) := by
  rcases le_or_gt T 0 with ht | ht
  · exact empty_allocation (by linarith)
  by_cases h : ∀ i, inst.val i < T / 2
  · exact santa_claus_no_fat_gap_two inst T h hclp
  push Not at h
  obtain ⟨j, hj⟩ := h
  by_cases hthin : ∃ i, 0 < inst.val i ∧ inst.val i < T / 2
  · obtain ⟨u, hu, hu'⟩ := hthin
    have he : 1 + (1 : ℝ) = 2 := by norm_num
    rw [← he]
    refine spread 1 (inst.val u) le_rfl hu (fun i hi hi' => ?_) hclp
    rw [he] at hi'
    have eq : inst.val i = inst.val u := by
      rcases htwo j (by linarith) with h | h <;>
        rcases htwo u hu with h' | h' <;> rcases htwo i hi with h'' | h'' <;> linarith
    simp [eq]
  exact santa_claus_single_band_gap_two inst T 2 le_rfl
    (fun i hi hi' => (hthin ⟨i, hi, hi'⟩).elim) hclp

/-- At threshold one, one full item or two thirds suffice. -/
theorem santa_claus_one_third_two_thirds
    (inst : Instance P I)
    (hvals : ∀ i : I, 0 < inst.val i → inst.val i = 1 ∨ inst.val i = 1 / 3)
    (hclp : CLPFeasible inst 1) :
    HasAllocation inst (2 / 3) := by
  refine common_count 2 (by decide) (by norm_num) (fun i hi hi' => ?_) hclp
  rcases hvals i hi with h | h
  · linarith
  norm_num [h]

/-- Selector Lemma. Each candidate v distinguishes a desired item a v and
specifies disjoint blocks B v of other desired items. The block lower bounds
y can be taken to be the respective minimum item values. -/
theorem santa_claus_selector_lemma
    {V : Type*} [Fintype V] (inst : Instance P I) (t : ℝ)
    (label : V → P) (q : V → ℝ) (a : V → I) (B : V → Finset (Finset I))
    (y : V → Finset I → ℝ)
    (hq : ∀ v, 0 ≤ q v) (hc : ∀ p, 1 ≤ ∑ v with label v = p, q v)
    (ha : ∀ v, a v ∈ inst.desires (label v))
    (hb : ∀ v, ∀ b ∈ B v, b.Nonempty ∧ b ⊆ (inst.desires (label v)).erase (a v))
    (hd : ∀ v, (↑(B v) : Set (Finset I)).PairwiseDisjoint id)
    (hl : ∀ i, (∑ v, ((if a v = i then q v else 0) +
      ∑ b ∈ B v, if i ∈ b then 1 / (b.card : ℝ) else 0)) ≤ 1)
    (hy : ∀ v, ∀ b ∈ B v, ∀ i ∈ b, y v b ≤ inst.val i)
    (ht : ∀ v, t ≤ inst.val (a v) + ∑ b ∈ B v, y v b) :
    HasAllocation inst t := by
  apply Selector.select label q a B hq hc ha
    (fun v b h => ⟨(hb v b h).1, (hb v b h).2.trans (erase_subset _ _)⟩) hl
  intro v D htop hit
  let F (b : Finset I) := b ∩ D
  have hp : (↑(B v) : Set (Finset I)).PairwiseDisjoint F :=
    fun _ h _ h' ne => Disjoint.mono inter_subset_left inter_subset_left (hd v h h' ne)
  have hs : (B v).biUnion F ⊆ D.erase (a v) := by
    refine biUnion_subset.mpr fun b h i hi => ?_
    obtain ⟨hib, hid⟩ := mem_inter.mp hi
    exact mem_erase.mpr ⟨(mem_erase.mp ((hb v b h).2 hib)).1, hid⟩
  rw [← add_sum_erase _ _ htop]
  apply (ht v).trans
  apply add_le_add_right
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => inst.val_nonneg i))
  rw [sum_biUnion hp]
  refine sum_le_sum fun b h => ?_
  obtain ⟨i, hib, hid⟩ := hit b h
  exact (hy v b h i hib).trans (single_le_sum (fun j _ => inst.val_nonneg j)
    (mem_inter.mpr ⟨hib, hid⟩))

/-- A half-integral LP witness. The player constraints may have slack. -/
theorem santa_claus_half_integral_gap_two
    (inst : Instance P I) (T : ℝ)
    (hclp : ∃ x : P → Finset I → ℝ, (∀ p C, ∃ n : ℕ, x p C = (n : ℝ) / 2) ∧
      (∀ p C, x p C ≠ 0 → C ⊆ inst.desires p ∧ T ≤ ∑ i ∈ C, inst.val i) ∧
      (∀ p, 1 ≤ ∑ C, x p C) ∧
      ∀ i : I, (∑ p, ∑ C : Finset I with i ∈ C, x p C) ≤ 1) :
    HasAllocation inst (T / 2) := by
  obtain ⟨x, hh, hv, hp, hi⟩ := hclp
  have hn (p C) : 0 ≤ x p C := by
    obtain ⟨n, e⟩ := hh p C
    rw [e]
    exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
  apply Selector.half (x := x) (T := T) ⟨hn, hv, hp, hi⟩
  intro p C h
  obtain ⟨n, e⟩ := hh p C
  have hpos : 0 < n := Nat.cast_pos (α := ℝ) |>.mp (by linarith)
  have : (1 : ℝ) ≤ n := by exact_mod_cast hpos
  linarith

/-- A normalized witness supported on at most two configurations per player. -/
theorem santa_claus_two_config_gap_two
    (inst : Instance P I) (T : ℝ)
    (hclp : ∃ x : P → Finset I → ℝ, (∀ p C, 0 ≤ x p C) ∧
      (∀ p C, x p C ≠ 0 → C ⊆ inst.desires p ∧ T ≤ ∑ i ∈ C, inst.val i) ∧
      (∀ p, ∑ C, x p C = 1) ∧
      (∀ i : I, (∑ p, ∑ C : Finset I with i ∈ C, x p C) ≤ 1) ∧
      ∀ p, (univ.filter fun C => 0 < x p C).card ≤ 2) :
    HasAllocation inst (T / 2) := by
  obtain ⟨x, hn, hv, hp, hi, hs⟩ := hclp
  exact Selector.two (x := x) (T := T) ⟨hn, hv, fun p => (hp p).ge, hi⟩ hs

/-- Disjoint bands in a single supported solution. A global item index d
makes the quota consistent wherever a core item is shared. Large singletons
are allowed with d = 1. Each core may use a different band. -/
theorem santa_claus_disjoint_multi_band_gap_two
    (inst : Instance P I) (T : ℝ) (d : I → ℕ)
    (hclp : ∃ x : P → Finset I → ℝ, (∀ p C, 0 ≤ x p C) ∧
      (∀ p C, x p C ≠ 0 → C ⊆ inst.desires p ∧ T ≤ ∑ i ∈ C, inst.val i) ∧
      (∀ p, 1 ≤ ∑ C, x p C) ∧
      (∀ i : I, (∑ p, ∑ C : Finset I with i ∈ C, x p C) ≤ 1) ∧
      ∀ p C, 0 < x p C → ∃ A ⊆ C, ∃ r : ℕ, 0 < r ∧ 2 * r ≤ A.card + 1 ∧
        (∀ i ∈ A, d i = r) ∧ ∀ D ⊆ A, D.card = r → T / 2 ≤ ∑ i ∈ D, inst.val i) :
    HasAllocation inst (T / 2) := by
  obtain ⟨x, hn, hv, hp, hi, hc⟩ := hclp
  apply round_cores (x := x) (T := T) ⟨hn, hv, hp, hi⟩ d
  intro v
  obtain ⟨A, ha, r, hr, he, hd, h⟩ := hc _ _ v.pos
  exact ⟨A, r, r, ha, ⟨hr, le_rfl, by omega⟩, hd, h⟩

/-- Sharpness for every band and every positive choice of units. Taking
u = 1/(2r) gives values 1 and 1/(2r). Both optima are attained. -/
theorem santa_claus_gap_two_sharp (r : ℕ) (hr : 2 ≤ r) (u : ℝ) (hu : 0 < u) :
    ∃ (P I : Type) (_ : Fintype P) (_ : DecidableEq P) (_ : Fintype I) (_ : DecidableEq I)
      (inst : Instance P I),
      (∀ i, inst.val i = u ∨ inst.val i = 2 * r * u) ∧
      (∃ i, inst.val i = u ∧ inst.val i < (2 * r * u) / 2) ∧
      (∃ i, inst.val i = 2 * r * u) ∧
      (∀ i, 0 < inst.val i → inst.val i < (2 * r * u) / 2 →
        2 * r * u ≤ 2 * r * inst.val i ∧ 2 * ((r : ℝ) - 1) * inst.val i < 2 * r * u) ∧
      IsGreatest {T | CLPFeasible inst T} (2 * r * u) ∧
      IsGreatest {t | HasAllocation inst t} (r * u) := by
  let X := Sharp.cluster (2*r) u hu
  have hc : CLPFeasible X (2 * r * u) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Sharp.feasible hu (2*r)
  have hv (i) : X.val i = u ∨ X.val i = 2 * r * u := by
    cases i
    · exact Or.inl rfl
    exact Or.inr (by simp [X, Sharp.cluster])
  have ht (T) (h : CLPFeasible X T) : HasAllocation X (T / 2) :=
    santa_claus_two_value_gap_two X T u _ (fun i _ => hv i) h
  refine ⟨Sharp.Player (2*r), Sharp.Item (2*r), inferInstance, inferInstance, inferInstance,
    inferInstance, X, hv, ?_, ?_, ?_, ⟨hc, ?_⟩, ⟨?_, fun _ h => Sharp.upper hu r h⟩⟩
  · refine ⟨Sum.inl (none, none), rfl, ?_⟩
    change u < 2 * r * u / 2
    have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith [mul_le_mul_of_nonneg_right hr' hu.le]
  · exact ⟨Sum.inr ⟨0, by omega⟩, by simp [X, Sharp.cluster]⟩
  · intro i hi hs
    rcases hv i with h | h
    · rw [h]
      exact ⟨le_rfl, by linarith⟩
    linarith
  · intro T h
    have := Sharp.upper hu r (ht T h)
    linarith
  · change HasAllocation X (r * u)
    rw [show (r : ℝ) * u = 2 * r * u / 2 by ring]
    exact ht _ hc

end SantaClausGap2
