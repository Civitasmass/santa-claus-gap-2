module

public import SantaClausGap2.Moments
public import SantaClausGap2.Slots

/-! Weighted cochain connectivity of the matching complex. The estimates are
local to a set R of allowed rows. No change of orientation is needed on
restriction. We keep the positive squared norm as a common factor. -/

@[expose] public section
noncomputable section
open Finset
namespace SantaClausGap2.Matching
open Simplicial

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {A : V → Finset I} {b : V → ℕ} {R : Finset V} {w : V → ℝ}
  {H : Finset V → Finset I} {k : ℕ} {f : Chain V}

/-- Row credit is signed, including when the row is itself infeasible. -/
def credit (A : V → Finset I) (b : V → ℕ) (w : V → ℝ) (v : V) :=
  w v * ((A v).card - (b v : ℝ) + 1)

def load (A : V → Finset I) (w : V → ℝ) (R : Finset V) (i : I) :=
  ∑ v ∈ R with i ∈ A v, w v

private def hit (H : Finset V → Finset I) (i : I) (S : Finset V) : ℝ :=
  if i ∈ H S then 1 else 0

omit [Fintype V] [DecidableEq V] in
private theorem load_sum (A : V → Finset I) (R : Finset V) (w : V → ℝ) :
    ∑ i, load A w R i = ∑ v ∈ R, w v * (A v).card := by
  simp only [load, sum_filter]
  rw [sum_comm]
  simp [mul_comm]

omit [DecidableEq V] in
private theorem hits (H : Finset V → Finset I) (f : Chain V) (w : V → ℝ) (c : I → ℝ) :
    ∑ i, c i * moment w f (hit H i) =
      moment w f (fun S => ∑ i ∈ H S, c i) := by
  have e (S : Finset V) : ∑ i, c i * hit H i S = ∑ i ∈ H S, c i := by
    simp [hit, mul_ite]
  simp_rw [← e]
  rw [moment_sum univ (fun i S => c i * hit H i S)]
  exact sum_congr rfl fun i _ => by simp [moment, mul_sum, mul_left_comm]

omit [DecidableEq V] in
private theorem hit_count (H : Finset V → Finset I) (f : Chain V) (w : V → ℝ) :
    ∑ i, moment w f (hit H i) = moment w f (fun S => ((H S).card : ℝ)) := by
  simpa using hits H f w (fun _ => 1)

omit [Fintype I] in
/-- Rearranged projection inequality for a single token. -/
private theorem token (hw : ∀ v, 0 < w v) (hm : Masks A b H)
    (hf : f ∈ chains (complex A b) (↑R : Set V) k) (hd : lower w R f = 0)
    (hz : ∀ S, (complex A b).mem S → delta R f S = 0) (i : I) :
    load A w R i * energy w f + (∑ v ∈ R, w v) * moment w f (hit H i) -
      load A w R i * moment w f (hit H i) ≤ moment w (delta R f) (hit H i) := by
  let B := R.filter fun v => i ∉ A v
  have h := projected_energy (f := f) hw B (filter_subset _ R) (fun S => i ∈ H S)
  have he (S : Finset V) (hs : delta R f S ≠ 0) (hi : i ∉ H S)
      (v : V) (hv : v ∈ R) (hne : up v f S ≠ 0) : v ∈ B ∧ i ∉ H (S.erase v) := by
    have hface := (supported hf (up_support hne).2).2.1
    have hbad : ¬ (complex A b).mem S := fun h => hs (hz S h)
    exact ⟨mem_filter.mpr ⟨hv, fun h => hi (hm.forced S hbad v hface h)⟩,
      fun h => hi (hm.mono (erase_subset v S) h)⟩
  specialize h he
  rw [keep_energy, keep_energy, cycle_energy hd] at h
  have hb : (∑ v ∈ B, w v) = (∑ v ∈ R, w v) - load A w R i := by
    exact eq_sub_of_add_eq (by rw [add_comm]; exact sum_filter_add_sum_filter_not R _ _)
  rw [hb] at h
  unfold hit
  linarith only [h]

/-- The sum of the token lower estimates, before bounding token loads. -/
private theorem lower_count (hw : ∀ v, 0 < w v) (hm : Masks A b H)
    (hf : f ∈ chains (complex A b) (↑R : Set V) k) (hd : lower w R f = 0)
    (hz : ∀ S, (complex A b).mem S → delta R f S = 0) :
    (∑ v ∈ R, w v * (A v).card) * energy w f +
      (∑ v ∈ R, w v) * moment w f (fun S => ∑ v ∈ S, (b v : ℝ)) -
      moment w f (fun S => ∑ i ∈ H S, load A w R i) ≤
      moment w (delta R f) (fun S => ((H S).card : ℝ)) := by
  have h := sum_le_sum (s := univ) fun i _ => token hw hm hf hd hz i
  have he : moment w f (fun S => ((H S).card : ℝ)) =
      moment w f (fun S => ∑ v ∈ S, (b v : ℝ)) := by
    apply moment_congr
    intro S hs
    simp [hm.full S (supported hf hs).2.1]
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, load_sum, ← mul_sum, hit_count,
    he, hits, hit_count] at h
  exact h

omit [Fintype I] in
private theorem upper_count (hw : ∀ v, 0 < w v) (hm : Masks A b H)
    (hf : f ∈ chains (complex A b) (↑R : Set V) k) (hd : lower w R f = 0)
    (hz : ∀ S, (complex A b).mem S → delta R f S = 0) :
    moment w (delta R f) (fun S => ((H S).card : ℝ)) ≤
      (∑ v ∈ R, w v) * moment w f (fun S => ∑ v ∈ S, (b v : ℝ)) +
      (∑ v ∈ R, w v * b v) * energy w f - (∑ v ∈ R, w v) * energy w f := by
  rw [← quota_moment hf hd (fun v => (b v : ℝ)), ← cycle_energy hd, le_sub_iff_add_le,
    moment, energy, moment, ← sum_add_distrib]
  apply sum_le_sum
  intro S _
  by_cases h : delta R f S = 0
  · simp [mass, h]
  have hlt := hm.short S fun hs => h (hz S hs)
  simpa only [mul_add, mul_one] using
    mul_le_mul_of_nonneg_left (show ((H S).card : ℝ) + 1 ≤ ∑ v ∈ S, (b v : ℝ) by
      exact_mod_cast hlt) (mass_nonneg hw (delta R f) S)

/-- Equation (7) with the normalization factor on the left. -/
theorem weighted_moment (hw : ∀ v, 0 < w v)
    (h : Nonbounding (complex A b) (↑R : Set V) k) :
    ∃ H f, Masks A b H ∧ f ∈ chains (complex A b) (↑R : Set V) k ∧ f ≠ 0 ∧
      (∑ v ∈ R, credit A b w v) * energy w f ≤
        moment w f (fun S => ∑ i ∈ H S, load A w R i) := by
  obtain ⟨H, hm⟩ := masks_exist A b
  obtain ⟨f, hf, hn, hd, hz⟩ := harmonic hw h
  refine ⟨H, f, hm, hf, hn, ?_⟩
  have he : ∑ v ∈ R, credit A b w v =
      (∑ v ∈ R, w v * (A v).card) - (∑ v ∈ R, w v * b v) + ∑ v ∈ R, w v := by
    simp [credit, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [he]
  linarith only [lower_count hw hm hf hd hz, upper_count hw hm hf hd hz]

/-- Some feasible size-k face has a matching carrying at least the total
credit in token loads. This form avoids mentioning cochain coordinates. -/
theorem weighted_bound (hw : ∀ v, 0 < w v)
    (h : Nonbounding (complex A b) (↑R : Set V) k) :
    ∃ S ⊆ R, S.card = k ∧ ∃ D : V → Finset I,
      (∀ v ∈ S, D v ⊆ A v ∧ (D v).card = b v) ∧ (↑S : Set V).PairwiseDisjoint D ∧
      (∑ v ∈ R, credit A b w v) ≤ ∑ v ∈ S, ∑ i ∈ D v, load A w R i := by
  obtain ⟨H, f, hm, hf, hn, he⟩ := weighted_moment hw h
  obtain ⟨T, ht⟩ := Function.ne_iff.mp hn
  let c (S : Finset V) := ∑ i ∈ H S, load A w R i
  obtain ⟨S, hs, hmax⟩ := exists_max_image (univ.filter fun S => f S ≠ 0) c
    ⟨T, mem_filter.mpr ⟨mem_univ _, ht⟩⟩
  obtain ⟨hk, hface, hsub⟩ := supported hf (mem_filter.mp hs).2
  obtain ⟨D, hd, hp, hu⟩ := realize hm hface
  refine ⟨S, coe_subset.mp hsub, hk, D, hd, hp, ?_⟩
  rw [← sum_biUnion hp, hu]
  apply le_of_mul_le_mul_right _ (energy_pos hw hn)
  apply he.trans
  rw [energy, mul_sum]
  apply sum_le_sum
  intro U _
  by_cases hne : f U = 0
  · simp [mass, hne]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hmax U (mem_filter.mpr ⟨mem_univ _, hne⟩))
    (mass_nonneg hw _ _)

end SantaClausGap2.Matching
