module

public import SantaClausGap2.Colorful
public import SantaClausGap2.Quota

/-! Turning the weighted bound into a simultaneous choice of quota bundles. -/

@[expose] public section
open Finset
namespace SantaClausGap2.Matching

variable {V I P : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype P] [DecidableEq P] {A : V → Finset I} {b : V → ℕ} {w : V → ℝ}

/-- A unit of credit per label and a unit upper bound on the load of any
quota bundle give a colorful matchable family. -/
theorem select (label : V → P) (hw : ∀ v, 0 < w v)
    (hc : ∀ p, 1 ≤ ∑ v with label v = p, credit A b w v)
    (hl : ∀ v D, D ⊆ A v → D.card = b v → (∑ i ∈ D, load A w univ i) ≤ 1) :
    ∃ g : P → V, ∃ D : P → Finset I,
      (∀ p, label (g p) = p ∧ D p ⊆ A (g p) ∧ (D p).card = b (g p)) ∧
      ∀ p q, p ≠ q → Disjoint (D p) (D q) := by
  have fill (Q : Finset P) (k : ℕ) (he : Q.card = k + 1) :
      ¬ Simplicial.Nonbounding (complex A b) {v | label v ∈ Q} k := by
    let R := univ.filter fun v => label v ∈ Q
    have hR : (↑R : Set V) = {v | label v ∈ Q} := by ext; simp [R]
    rw [← hR]
    intro h
    obtain ⟨S, _, hs, D, hd, _, hbound⟩ := weighted_bound hw h
    have hsum : (Q.card : ℝ) ≤ ∑ v ∈ R, credit A b w v := by
      rw [← sum_fiberwise_of_maps_to (g := label) (t := Q) (s := R)
        (fun _ hv => (mem_filter.mp hv).2)]
      calc
        _ = ∑ _p ∈ Q, (1 : ℝ) := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro p hp
          have e : R.filter (fun v => label v = p) = univ.filter (fun v => label v = p) := by
            ext v
            simp [R, and_iff_right_of_imp (show label v = p → label v ∈ Q from fun e => e ▸ hp)]
          rw [e]
          exact hc p
    have hle : (Q.card : ℝ) ≤ S.card := by
      apply (hsum.trans hbound).trans
      calc
        _ ≤ ∑ _v ∈ S, (1 : ℝ) := by
          apply sum_le_sum
          intro v hv
          refine le_trans (sum_le_sum fun i _ => ?_) (hl v (D v) (hd v hv).1 (hd v hv).2)
          apply sum_le_sum_of_subset_of_nonneg
          · exact filter_subset_filter _ (subset_univ R)
          exact fun u _ _ => (hw u).le
        _ = _ := by simp
    rw [he, hs, Nat.cast_add, Nat.cast_one] at hle
    exact (lt_add_one _).not_ge hle
  obtain ⟨S, hs, h⟩ := Simplicial.colorful (complex A b) label fill
  choose g hg hg' using h
  obtain ⟨D, hd, hp⟩ := bundles hs
  refine ⟨g, fun p => D (g p), fun p => ⟨hg' p, hd _ (hg p)⟩, fun p q hne =>
    hp (hg p) (hg q) ?_⟩
  exact fun e => hne ((hg' p).symm.trans ((congrArg label e).trans (hg' q)))

/-- Divide each row weight by a positive integer common to all rows using
the same item. A singleton on a large item can use divisor one. -/
theorem select_scaled (label : V → P) (x : V → ℝ) (d : V → ℕ)
    (hx : ∀ v, 0 < x v) (hc : ∀ p, 1 ≤ ∑ v with label v = p, x v)
    (hl : ∀ i, load A x univ i ≤ 1)
    (hd : ∀ v, 0 < d v ∧ b v ≤ d v ∧ d v + b v ≤ (A v).card + 1)
    (hs : ∀ v u i, i ∈ A v → i ∈ A u → d v = d u) :
    ∃ g : P → V, ∃ D : P → Finset I,
      (∀ p, label (g p) = p ∧ D p ⊆ A (g p) ∧ (D p).card = b (g p)) ∧
      ∀ p q, p ≠ q → Disjoint (D p) (D q) := by
  have pos (v) : 0 < (d v : ℝ) := Nat.cast_pos.mpr (hd v).1
  apply select (w := fun v => x v / d v) label (fun v => div_pos (hx v) (pos v))
  · intro p
    apply (hc p).trans
    apply sum_le_sum
    intro v _
    have hcard : (d v : ℝ) + b v ≤ (A v).card + 1 := by exact_mod_cast (hd v).2.2
    calc
      x v = x v / d v * d v := (div_mul_cancel₀ _ (pos v).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (div_pos (hx v) (pos v)).le
  intro v D hD hcard
  calc
    _ ≤ ∑ _i ∈ D, 1 / (d v : ℝ) := by
      refine sum_le_sum fun i hi => ?_
      apply le_trans _ (div_le_div_of_nonneg_right (hl i) (pos v).le)
      unfold load
      simp only [div_eq_mul_inv, sum_mul]
      refine sum_le_sum fun u hu => ?_
      rw [hs u v i (mem_filter.mp hu).2 (hD hi)]
    _ = (b v : ℝ) / d v := by simp [hcard, div_eq_mul_inv]
    _ ≤ 1 := (div_le_one (pos v)).mpr (Nat.cast_le.mpr (hd v).2.1)

end SantaClausGap2.Matching
