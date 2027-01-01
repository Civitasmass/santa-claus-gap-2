module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Augmented chains on a finite complex. The grading is face size.
All restrictions use a single ambient orientation, including at size zero.
The signed coordinate operators follow SantaClausGap.Topology. -/

@[expose] public section

noncomputable section
open Finset
namespace SantaClausGap2.Simplicial

variable {V : Type*} [Fintype V]

/-- Coordinates in the full augmented simplex, with one orientation per face.
    A face of cardinality n is in simplicial degree n - 1. -/
abbrev Chain (V : Type*) := Finset V → ℝ

/-- A fixed enumeration orients every face in increasing order. -/
def sign (u : V) (S : Finset V) : ℝ :=
  ∏ v ∈ S, if Fintype.equivFin V v < Fintype.equivFin V u then (-1 : ℝ) else 1

theorem sign_eq (u : V) (S : Finset V) :
    sign u S = (-1 : ℝ) ^ (S.filter fun v =>
      Fintype.equivFin V v < Fintype.equivFin V u).card := by
  simp [sign, prod_ite]

@[simp] theorem sign_mul (u : V) (S : Finset V) : sign u S * sign u S = 1 := by
  rw [sign_eq, ← mul_pow, neg_mul_neg, one_mul, one_pow]

theorem sign_ne (u : V) (S : Finset V) : sign u S ≠ 0 := by
  rw [sign_eq]
  simp

variable [DecidableEq V]

private theorem signs {u v : V} {S : Finset V} (hne : u ≠ v) (hu : u ∉ S) (hv : v ∉ S) :
    sign u S * sign v (insert u S) = -(sign v S * sign u (insert v S)) := by
  unfold sign
  rw [prod_insert hu, prod_insert hv]
  rcases lt_or_gt_of_ne ((Fintype.equivFin V).injective.ne hne) with h | h
  · rw [ite_eq_left h, ite_eq_right (not_lt_of_ge h.le)]
    ring
  · rw [ite_eq_left h, ite_eq_right (not_lt_of_ge h.le)]
    ring

/-- The signed term deleting u, on coefficients. -/
def down (u : V) : Chain V →ₗ[ℝ] Chain V where
  toFun c S := if u ∈ S then 0 else sign u S * c (insert u S)
  map_add' c b := by ext S; simp [mul_add, ite_add_ite]
  map_smul' r c := by ext S; simp [mul_left_comm, mul_ite]

/-- Prefix u to a face, killing repetitions. -/
def up (u : V) : Chain V →ₗ[ℝ] Chain V where
  toFun c S := if u ∈ S then sign u (S.erase u) * c (S.erase u) else 0
  map_add' c b := by ext S; simp [mul_add, ite_add_ite]
  map_smul' r c := by ext S; simp [mul_left_comm, mul_ite]

theorem down_apply (u : V) (c : Chain V) (S : Finset V) :
    down u c S = if u ∈ S then 0 else sign u S * c (insert u S) := rfl

theorem up_apply (u : V) (c : Chain V) (S : Finset V) :
    up u c S = if u ∈ S then sign u (S.erase u) * c (S.erase u) else 0 := rfl

@[simp] theorem up_down (u : V) (c : Chain V) (S : Finset V) :
    up u (down u c) S = if u ∈ S then c S else 0 := by
  by_cases h : u ∈ S
  · simp [up_apply, down_apply, h, insert_erase h, ← mul_assoc]
  · simp [up_apply, h]

theorem anticomm_down (u v : V) (c : Chain V) :
    down u (down v c) = - down v (down u c) := by
  ext S
  by_cases h : u = v
  · simp [down_apply, h]
  by_cases hu : u ∈ S
  · simp [down_apply, hu]
  by_cases hv : v ∈ S
  · simp [down_apply, hv]
  simp only [down_apply, Pi.neg_apply, mem_insert, h, Ne.symm h, hu, hv, or_self, ite_false]
  rw [← mul_assoc, signs h hu hv, insert_comm, neg_mul, mul_assoc]

theorem anticomm_up (u v : V) (c : Chain V) :
    down u (up v c) + up v (down u c) = if u = v then c else 0 := by
  ext S
  by_cases h : u = v
  · subst v
    by_cases hu : u ∈ S
    · simp [down_apply, hu]
    · simp [down_apply, up_apply, hu, erase_insert hu, ← mul_assoc]
  by_cases hu : u ∈ S
  · simp [down_apply, up_apply, hu, h]
  by_cases hv : v ∈ S
  · have hu' : u ∉ S.erase v := fun m => hu (erase_subset _ _ m)
    simp only [down_apply, up_apply, h, Ne.symm h, hu, hv, hu', mem_insert, or_true,
      ite_true, ite_false, Pi.add_apply, Pi.zero_apply, erase_insert_of_ne h]
    have hs := signs h hu' (notMem_erase v S)
    rw [insert_erase hv] at hs
    apply mul_left_cancel₀ (sign_ne u (S.erase v))
    rw [mul_add, mul_zero, mul_left_comm _ (sign u S), ← mul_assoc (sign u (S.erase v)), hs,
      mul_left_comm _ (sign v (S.erase v)), ← mul_assoc (sign u (S.erase v)), sign_mul, one_mul,
      neg_mul, mul_neg, ← mul_assoc, mul_left_comm (sign u S) (sign v (S.erase v)),
      sign_mul, mul_one, neg_add_cancel]
  · simp [down_apply, up_apply, h, Ne.symm h, hv]

/-- Weighted boundary with deletions restricted to B. -/
def lower (w : V → ℝ) (B : Finset V) : Chain V →ₗ[ℝ] Chain V := ∑ u ∈ B, w u • down u

theorem lower_apply (w : V → ℝ) (B : Finset V) (x : Chain V) :
    lower w B x = ∑ u ∈ B, w u • down u x := by
  simp [lower, LinearMap.sum_apply]

/-- Ordinary augmented boundary. -/
def boundary : Chain V →ₗ[ℝ] Chain V := lower (fun _ => 1) univ

theorem boundary_apply (c : Chain V) : boundary c = ∑ u, down u c := by
  simp [boundary, lower_apply]

theorem boundary_boundary (c : Chain V) : boundary (boundary c) = 0 := by
  have h : boundary (boundary c) = -boundary (boundary c) := by
    simp only [boundary_apply, map_sum, ← sum_neg_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => anticomm_down u v c
  ext S
  have := congrFun h S
  simp only [Pi.neg_apply] at this
  rw [Pi.zero_apply]
  linarith

theorem lower_up (w : V → ℝ) {B : Finset V} {v : V} (hv : v ∈ B) (x : Chain V) :
    lower w B (up v x) + up v (lower w B x) = w v • x := by
  simp only [lower_apply, map_sum, map_smul, ← sum_add_distrib, ← smul_add,
    anticomm_up, smul_ite, smul_zero, sum_ite_eq', hv, ite_true]

theorem boundary_up (v : V) (c : Chain V) :
    boundary (up v c) + up v (boundary c) = c := by
  simpa only [boundary, one_smul] using lower_up (fun _ => 1) (mem_univ v) c

/-- A downward closed family. A vertex need not be a face. -/
structure Complex (V : Type*) where
  mem : Finset V → Prop
  empty : mem ∅
  subset : ∀ {S T}, S ⊆ T → mem T → mem S

def simplex (V : Type*) : Complex V := ⟨fun _ => True, trivial, fun _ _ => trivial⟩

/-- Chains supported on faces of H inside A. -/
def chains (H : Complex V) (A : Set V) (n : ℕ) : Submodule ℝ (Chain V) where
  carrier := {c | ∀ S, c S ≠ 0 → S.card = n ∧ H.mem S ∧ (↑S : Set V) ⊆ A}
  zero_mem' := fun _ h => (h rfl).elim
  add_mem' := by
    intro c b hc hb S h
    by_cases h' : c S = 0
    · exact hb S (by simpa [h'] using h)
    · exact hc S h'
  smul_mem' := by
    intro a c hc S h
    exact hc S fun e => h (by simp [e])

variable {H : Complex V} {A : Set V} {n : ℕ} {c : Chain V}

omit [Fintype V] [DecidableEq V] in
theorem supported (hc : c ∈ chains H A n) {S : Finset V} (h : c S ≠ 0) :
    S.card = n ∧ H.mem S ∧ (↑S : Set V) ⊆ A := hc S h

omit [Fintype V] [DecidableEq V] in
theorem chains_mono {B : Set V} (ha : A ⊆ B) :
    chains H A n ≤ chains H B n := by
  intro c hc S h
  obtain ⟨hs, hi, ht⟩ := supported hc h
  exact ⟨hs, hi, ht.trans ha⟩

theorem down_support {u : V} {S : Finset V} (h : down u c S ≠ 0) :
    u ∉ S ∧ c (insert u S) ≠ 0 := by
  by_cases m : u ∈ S
  · simp [down_apply, m] at h
  · exact ⟨m, fun e => h (by simp [down_apply, m, e])⟩

theorem up_support {u : V} {S : Finset V} (h : up u c S ≠ 0) :
    u ∈ S ∧ c (S.erase u) ≠ 0 := by
  by_cases m : u ∈ S
  · exact ⟨m, fun e => h (by simp [up_apply, e])⟩
  · simp [up_apply, m] at h

theorem down_mem (u : V) (hc : c ∈ chains H A (n+1)) : down u c ∈ chains H A n := by
  intro S h
  obtain ⟨hu, h'⟩ := down_support h
  obtain ⟨hs, hi, ht⟩ := supported hc h'
  rw [card_insert_of_notMem hu] at hs
  exact ⟨Nat.succ.inj hs, H.subset (subset_insert _ _) hi, fun _ m => ht (mem_insert_of_mem m)⟩

theorem boundary_mem (hc : c ∈ chains H A (n+1)) : boundary c ∈ chains H A n := by
  rw [boundary_apply]
  exact Submodule.sum_mem _ fun u _ => down_mem u hc

theorem boundary_aug (hc : c ∈ chains H A 0) : boundary c = 0 := by
  rw [boundary_apply]
  refine sum_eq_zero fun u _ => ?_
  ext S
  by_contra h
  obtain ⟨hu, h'⟩ := down_support (show down u c S ≠ 0 from h)
  have := (supported hc h').1
  simp [card_insert_of_notMem hu] at this

theorem cone_fill {u : V} (hu : u ∈ A) (hc : c ∈ chains (simplex V) A n)
    (hz : boundary c = 0) :
    ∃ y ∈ chains (simplex V) A (n+1), boundary y = c := by
  refine ⟨up u c, ?_, by simpa [hz] using boundary_up u c⟩
  intro S h
  obtain ⟨hm, h'⟩ := up_support h
  obtain ⟨hs, _, ht⟩ := supported hc h'
  refine ⟨by rw [← hs, card_erase_add_one hm], trivial, fun v hv => ?_⟩
  by_cases e : v = u
  · exact e ▸ hu
  exact ht (mem_erase.mpr ⟨e, hv⟩)

/-- The positively oriented basis vector. In particular `face ∅` spans degree -1. -/
def face (S : Finset V) : Chain V := fun T => if S = T then 1 else 0

omit [Fintype V] in
@[simp] theorem face_self (S : Finset V) : face S S = 1 := by simp [face]

omit [Fintype V] in
theorem face_mem {S : Finset V} (hi : H.mem S) (ha : (↑S : Set V) ⊆ A) :
    face S ∈ chains H A S.card := by
  intro T h
  have : S = T := by simpa [face] using h
  subst T
  exact ⟨rfl, hi, ha⟩

omit [Fintype V] in
theorem empty_mem : face ∅ ∈ chains H A 0 := face_mem H.empty (by simp)

@[simp] theorem boundary_empty : boundary (face (∅ : Finset V)) = 0 :=
  boundary_aug (H := simplex V) (A := Set.univ) empty_mem

/-- Alternating deletion in the chosen orientation. By `sign_eq` the exponent
    is the number of vertices strictly preceding u. -/
theorem boundary_face (S : Finset V) :
    boundary (face S) = ∑ u ∈ S, sign u (S.erase u) • face (S.erase u) := by
  rw [boundary_apply]
  calc
    _ = ∑ u ∈ S, down u (face S) := by
      symm
      apply sum_subset (subset_univ S)
      intro u _ hu
      ext T
      have h : S ≠ insert u T := fun e => hu (e.symm ▸ mem_insert_self u T)
      simp [down_apply, face, h]
    _ = _ := by
      refine sum_congr rfl fun u hu => ?_
      ext T
      by_cases h : S.erase u = T
      · subst T
        simp [down_apply, insert_erase hu]
      have hzero : down u (face S) T = 0 := by
        by_contra hn
        obtain ⟨hm, hs⟩ := down_support hn
        have he : S = insert u T := by simpa [face] using hs
        exact h (by rw [he, erase_insert hm])
      simp [hzero, face, h]

/-- A real augmented cycle of size k with no filling inside the indicated restriction. -/
def Nonbounding (K : Complex V) (A : Set V) (k : ℕ) : Prop :=
  ∃ z ∈ chains K A k, boundary z = 0 ∧ ¬ ∃ y ∈ chains K A (k+1), boundary y = z

end SantaClausGap2.Simplicial
