module

public import SantaClausGap2.Chains
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Weighted adjoints on the ambient simplex. The diagonal product of
vertex weights identifies weighted cycles with ordinary cycles. -/

@[expose] public section

noncomputable section
open Finset
namespace SantaClausGap2.Simplicial

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {K : Complex V} {A : Set V} {j : ℕ}

section Pairing

variable (w : V → ℝ)

/-- The metric gives a basis face S squared length ∏ v ∈ S, w v. -/
def pairing : Chain V →ₗ[ℝ] Chain V →ₗ[ℝ] ℝ where
  toFun x := {
    toFun y := ∑ S, (∏ v ∈ S, w v) * (x S * y S)
    map_add' := by intros; simp [mul_add, sum_add_distrib]
    map_smul' := by intros; simp [mul_sum, mul_left_comm] }
  map_add' := by intros; ext; simp [add_mul, mul_add, sum_add_distrib]
  map_smul' := by intros; ext; simp [mul_sum, mul_assoc, mul_left_comm]

theorem pairing_apply (x y : Chain V) :
    pairing w x y = ∑ S, (∏ v ∈ S, w v) * (x S * y S) := rfl

theorem pairing_comm (x y : Chain V) : pairing w x y = pairing w y x := by
  simp [pairing_apply, mul_comm]

theorem pairing_face (x : Chain V) (S : Finset V) :
    pairing w x (face S) = (∏ v ∈ S, w v) * x S := by
  simp [pairing_apply, face, mul_ite]

def mass (x : Chain V) (S : Finset V) : ℝ := (∏ v ∈ S, w v) * x S ^ 2

def energy (x : Chain V) := ∑ S, mass w x S

theorem pairing_self (x : Chain V) : pairing w x x = energy w x := by
  simp [pairing_apply, energy, mass, sq]

variable {w}

omit [Fintype V] [DecidableEq V] in
theorem mass_nonneg (hw : ∀ v, 0 < w v) (x : Chain V) (S : Finset V) : 0 ≤ mass w x S :=
  mul_nonneg (prod_nonneg fun v _ => (hw v).le) (sq_nonneg _)

omit [DecidableEq V] in
theorem energy_nonneg (hw : ∀ v, 0 < w v) (x : Chain V) : 0 ≤ energy w x :=
  sum_nonneg fun _ _ => mass_nonneg hw _ _

omit [DecidableEq V] in
theorem energy_pos (hw : ∀ v, 0 < w v) {x : Chain V} (hx : x ≠ 0) : 0 < energy w x := by
  obtain ⟨S, hs⟩ := Function.ne_iff.mp hx
  exact sum_pos' (fun _ _ => mass_nonneg hw _ _) ⟨S, mem_univ _,
    mul_pos (prod_pos fun v _ => hw v) (sq_pos_of_ne_zero hs)⟩

/-- Orthogonally project onto a subspace by solving the restricted pairing.
    Its map into the dual is injective by positivity, hence surjective. -/
private theorem projection (hw : ∀ v, 0 < w v) (B : Submodule ℝ (Chain V)) (x : Chain V) :
    ∃ b ∈ B, ∀ y ∈ B, pairing w (x - b) y = 0 := by
  let F : B →ₗ[ℝ] Module.Dual ℝ B := {
    toFun b := (pairing w b.val).comp B.subtype
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro b hb
    have hz : pairing w b.val b.val = 0 := DFunLike.congr_fun hb b
    rw [pairing_self] at hz
    apply Subtype.ext
    exact by_contra fun h => (energy_pos (x := b.val) hw h).ne hz.symm
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := F) Subspace.dual_finrank_eq.symm).mp hinj
  obtain ⟨b, hb⟩ := hsurj ((pairing w x).comp B.subtype)
  refine ⟨b.val, b.property, fun y hy => ?_⟩
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  exact (DFunLike.congr_fun hb (⟨y, hy⟩ : B)).symm

end Pairing

variable (w : V → ℝ)

theorem adjoint (u : V) (x y : Chain V) :
    pairing w (w u • down u x) y = pairing w x (up u y) := by
  have hd (S : Finset V) :
      down u x S = if u ∉ S then sign u S * x (insert u S) else 0 := by
    rw [down_apply, ite_not]
  simp only [pairing_apply, Pi.smul_apply, smul_eq_mul, hd, up_apply, ite_mul, mul_ite,
    zero_mul, mul_zero, ← sum_filter]
  refine sum_bij' (fun S _ => insert u S) (fun T _ => T.erase u)
    (by simp) (by simp) (fun S h => erase_insert (mem_filter.mp h).2)
    (fun T h => insert_erase (mem_filter.mp h).2) ?_
  intro S h
  rw [erase_insert (mem_filter.mp h).2, prod_insert (mem_filter.mp h).2]
  ring

/-- Ordinary coboundary with insertions restricted to B. -/
def delta (B : Finset V) : Chain V →ₗ[ℝ] Chain V := ∑ u ∈ B, up u

theorem delta_apply (B : Finset V) (x : Chain V) : delta B x = ∑ u ∈ B, up u x := by
  simp [delta, LinearMap.sum_apply]

theorem lower_adjoint (B : Finset V) (x y : Chain V) :
    pairing w (lower w B x) y = pairing w x (delta B y) := by
  rw [pairing_comm, lower_apply, delta_apply, map_sum, map_sum]
  exact sum_congr rfl fun u _ => (pairing_comm _ _ _).trans (adjoint w u x y)

theorem laplacian (B : Finset V) (x : Chain V) :
    lower w B (delta B x) + delta B (lower w B x) = (∑ u ∈ B, w u) • x := by
  rw [delta_apply, delta_apply, map_sum, ← sum_add_distrib, sum_smul]
  exact sum_congr rfl fun _ hu => lower_up w hu x

theorem delta_energy (B : Finset V) (x : Chain V) :
    energy w (delta B x) + energy w (lower w B x) = (∑ u ∈ B, w u) * energy w x := by
  rw [← pairing_self, ← pairing_self, ← pairing_self, pairing_comm w x,
    ← lower_adjoint, lower_adjoint w B x, pairing_comm w x, ← LinearMap.add_apply,
    ← map_add, laplacian, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- Diagonal change of basis on the augmented simplex. -/
def scale (a : V → ℝ) (x : Chain V) : Chain V := fun S => (∏ u ∈ S, a u) * x S

omit [Fintype V] [DecidableEq V] in
theorem scale_mem (a : V → ℝ) {x : Chain V} (hx : x ∈ chains K A j) :
    scale a x ∈ chains K A j :=
  fun _ h => supported hx (right_ne_zero_of_mul h)

theorem scale_lower (a : V → ℝ) (x : Chain V) :
    scale a (lower a univ x) = boundary (scale a x) := by
  ext S
  simp only [scale, lower_apply, boundary_apply, Chain, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : u ∈ S
  · simp [down_apply, hu]
  rw [down_apply, down_apply, ite_eq_right hu, ite_eq_right hu, scale, prod_insert hu]
  ring

omit [Fintype V] [DecidableEq V] in
theorem scale_injective {a : V → ℝ} (ha : ∀ u, a u ≠ 0) : Function.Injective (scale a) := by
  intro x y he
  ext S
  exact mul_left_cancel₀ (prod_ne_zero_iff.mpr fun v _ => ha v) (congrFun he S)

omit [Fintype V] [DecidableEq V] in
theorem scale_inv {a : V → ℝ} (ha : ∀ u, a u ≠ 0) (x : Chain V) :
    scale a (scale (fun u => (a u)⁻¹) x) = x := by
  ext S
  have hp : ∏ u ∈ S, a u ≠ 0 := prod_ne_zero_iff.mpr fun u _ => ha u
  simp [scale, prod_inv_distrib, hp]

private theorem weighted_class {a : V → ℝ} (ha : ∀ u, a u ≠ 0) (hj : Nonbounding K A j) :
    ∃ x ∈ chains K A j, lower a univ x = 0 ∧
      x ∉ (chains K A (j+1)).map (lower a univ) := by
  obtain ⟨z, hz, hd, hn⟩ := hj
  refine ⟨scale (fun u => (a u)⁻¹) z, scale_mem _ hz, ?_, ?_⟩
  · apply scale_injective ha
    rw [scale_lower, scale_inv ha, hd]
    ext S
    simp [scale]
  · rintro ⟨y, hy, he⟩
    apply hn
    exact ⟨scale a y, scale_mem _ hy, by rw [← scale_lower, he, scale_inv ha]⟩

theorem delta_support {R : Finset V} {f : Chain V} (hf : f ∈ chains K (↑R : Set V) j)
    {S : Finset V} (hs : delta R f S ≠ 0) : S.card = j + 1 ∧ S ⊆ R := by
  simp only [delta_apply, Chain, Finset.sum_apply] at hs
  obtain ⟨v, hv, h⟩ := exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨hmem, hne⟩ := up_support h
  obtain ⟨he, _, hsub⟩ := supported hf hne
  refine ⟨by rw [← he, card_erase_add_one hmem], fun u hu => ?_⟩
  by_cases e : u = v
  · exact e ▸ hv
  exact hsub (mem_erase.mpr ⟨e, hu⟩)

/-- Harmonic representative for a restriction. The two operator equations
hold in the ambient space, with the second tested on faces of K. -/
theorem harmonic {w : V → ℝ} (hw : ∀ u, 0 < w u) {R : Finset V}
    (hj : Nonbounding K (↑R : Set V) j) :
    ∃ f ∈ chains K (↑R : Set V) j, f ≠ 0 ∧ lower w R f = 0 ∧
      ∀ S, K.mem S → delta R f S = 0 := by
  have ha : ∀ u, w u ≠ 0 := fun u => (hw u).ne'
  obtain ⟨x, hx, hd, hn⟩ := weighted_class ha hj
  let B := (chains K (↑R : Set V) (j+1)).map (lower w univ)
  obtain ⟨b, hb, hperp⟩ := projection hw B x
  have hbm : b ∈ chains K (↑R : Set V) j := by
    obtain ⟨y, hy, rfl⟩ := hb
    rw [lower_apply]
    exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (down_mem u hy)
  have hbd : lower w univ b = 0 := by
    obtain ⟨y, _, rfl⟩ := hb
    apply scale_injective ha
    rw [scale_lower, scale_lower, boundary_boundary]
    ext S
    simp [scale]
  have eq {n : ℕ} {y : Chain V} (hy : y ∈ chains K (↑R : Set V) n) :
      lower w R y = lower w univ y := by
    rw [lower_apply, lower_apply]
    apply sum_subset (subset_univ R)
    intro u _ hu
    have : down u y = 0 := by
      ext S
      by_contra h
      have hy' := (down_support (show down u y S ≠ 0 from h)).2
      exact hu ((supported hy hy').2.2 (mem_insert_self _ _))
    rw [this, smul_zero]
  have hg := (chains K (↑R : Set V) j).sub_mem hx hbm
  refine ⟨x - b, hg, fun he => hn (sub_eq_zero.mp he ▸ hb), ?_, ?_⟩
  · rw [eq hg, map_sub, hd, hbd, sub_zero]
  intro S hi
  by_contra h
  have hm : face S ∈ chains K (↑R : Set V) (j+1) := by
    obtain ⟨he, hs⟩ := delta_support hg h
    rw [← he]
    exact face_mem hi (coe_subset.mpr hs)
  have hzero := hperp _ ⟨face S, hm, (eq hm).symm⟩
  rw [pairing_comm, lower_adjoint, pairing_comm, pairing_face] at hzero
  exact h ((mul_eq_zero.mp hzero).resolve_left (prod_ne_zero_iff.mpr fun u _ => ha u))

end SantaClausGap2.Simplicial
