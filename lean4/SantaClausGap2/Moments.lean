module

public import SantaClausGap2.Harmonic

/-! Unnormalized moments of a cochain. In the quota identity we commute
one vertex indicator at a time through the full coboundary. -/

@[expose] public section

noncomputable section
open Finset
namespace SantaClausGap2.Simplicial

variable {V : Type*} [Fintype V] [DecidableEq V]
  {w : V → ℝ} {R : Finset V} {f : Chain V}

def moment (w : V → ℝ) (f H : Chain V) : ℝ := ∑ S, mass w f S * H S

omit [DecidableEq V] in
theorem moment_sum {I : Type*} (s : Finset I) (H : I → Chain V) :
    moment w f (fun S => ∑ i ∈ s, H i S) = ∑ i ∈ s, moment w f (H i) := by
  simp only [moment, mul_sum]
  rw [sum_comm]

omit [DecidableEq V] in
theorem moment_congr {H G : Chain V} (h : ∀ S, f S ≠ 0 → H S = G S) :
    moment w f H = moment w f G := by
  apply sum_congr rfl
  intro S _
  by_cases hs : f S = 0
  · simp [mass, hs]
  rw [h S hs]

theorem cycle_energy (hd : lower w R f = 0) :
    energy w (delta R f) = (∑ v ∈ R, w v) * energy w f := by
  simpa [hd, energy, mass] using delta_energy w R f

/-- A diagonal coordinate projection. -/
def keep (p : Finset V → Prop) [DecidablePred p] (f : Chain V) : Chain V :=
  fun S => if p S then f S else 0

omit [DecidableEq V] in
theorem keep_energy (p : Finset V → Prop) [DecidablePred p] (f : Chain V) :
    energy w (keep (fun S => ¬ p S) f) =
      energy w f - moment w f (fun S => if p S then 1 else 0) := by
  rw [energy, energy, moment, ← sum_sub_distrib]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : p S <;> simp [mass, keep, h]

private theorem commute {v : V} (hv : v ∈ R) (f : Chain V) :
    keep (fun S => v ∈ S) (delta R f) =
      delta R (keep (fun S => v ∈ S) f) + up v f := by
  ext S
  rw [delta_apply, delta_apply, Pi.add_apply, ← add_sum_erase _ _ hv,
    ← add_sum_erase R (fun u => up u (keep (fun T => v ∈ T) f)) hv]
  have hz : up v (keep (fun T => v ∈ T) f) S = 0 := by simp [up_apply, keep]
  simp only [keep, Chain, Pi.add_apply, Finset.sum_apply] at hz ⊢
  rw [hz, zero_add, add_comm _ (up v f S)]
  by_cases h : v ∈ S
  · rw [ite_eq_left h, add_right_inj]
    refine sum_congr rfl fun u hu => ?_
    simp [up_apply, keep, h, (mem_erase.mp hu).1.symm]
  · rw [ite_eq_right h, up_apply, ite_eq_right h, zero_add]
    symm
    exact sum_eq_zero fun u _ => by simp [up_apply, keep, h]

private theorem vertex_moment (hd : lower w R f = 0) {v : V} (hv : v ∈ R) :
    moment w (delta R f) (fun S => if v ∈ S then 1 else 0) =
      (∑ u ∈ R, w u) * moment w f (fun S => if v ∈ S then 1 else 0) +
      w v * energy w f := by
  have he (x : Chain V) :
      moment w x (fun S => if v ∈ S then 1 else 0) =
        pairing w x (keep (fun S => v ∈ S) x) := by
    refine sum_congr rfl fun S _ => ?_
    by_cases h : v ∈ S <;> simp [keep, mass, sq, h]
  have hl := laplacian w R f
  have hu := lower_up w hv f
  rw [hd, map_zero, add_zero] at hl hu
  rw [he, he, commute hv, map_add, ← lower_adjoint, hl, pairing_comm w (delta R f),
    ← lower_adjoint, hu, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    pairing_self, smul_eq_mul, smul_eq_mul]

/-- Equation (6), valid for arbitrary real vertex costs. -/
theorem quota_moment {K : Complex V} {k : ℕ} (hf : f ∈ chains K (↑R : Set V) k)
    (hd : lower w R f = 0) (b : V → ℝ) :
    moment w (delta R f) (fun S => ∑ v ∈ S, b v) =
      (∑ u ∈ R, w u) * moment w f (fun S => ∑ v ∈ S, b v) +
      (∑ v ∈ R, w v * b v) * energy w f := by
  have splitSum (x : Chain V) (hx : ∀ S, x S ≠ 0 → S ⊆ R) :
      moment w x (fun S => ∑ v ∈ S, b v) =
        ∑ v ∈ R, b v * moment w x (fun S => if v ∈ S then 1 else 0) := by
    let H (v : V) (S : Finset V) : ℝ := if v ∈ S then b v else 0
    calc
      _ = moment w x (fun S => ∑ v ∈ R, H v S) := by
        refine moment_congr fun S hs => ?_
        simp only [H, ← sum_filter]
        rw [show R.filter (· ∈ S) = S by
          ext v
          exact mem_filter.trans ⟨And.right, fun h => ⟨hx S hs h, h⟩⟩]
      _ = _ := by
        rw [moment_sum R H]
        refine sum_congr rfl fun v _ => ?_
        rw [moment, moment, mul_sum]
        refine sum_congr rfl fun S _ => ?_
        by_cases h : v ∈ S <;> simp [H, h, mul_comm]
  rw [splitSum _ (fun _ h => (delta_support hf h).2),
    splitSum _ (fun _ h => coe_subset.mp (supported hf h).2.2), mul_sum, sum_mul,
    ← sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  rw [vertex_moment hd hv]
  ring

/-- Estimate (4). On a nonface with the token absent, only rows in B
contribute and every contributing subface also has the token absent. -/
theorem projected_energy (hw : ∀ u, 0 < w u) (B : Finset V) (hB : B ⊆ R)
    (p : Finset V → Prop) [DecidablePred p]
    (h : ∀ S, delta R f S ≠ 0 → ¬ p S → ∀ v ∈ R, up v f S ≠ 0 →
      v ∈ B ∧ ¬ p (S.erase v)) :
    energy w (keep (fun S => ¬ p S) (delta R f)) ≤
      (∑ u ∈ B, w u) * energy w (keep (fun S => ¬ p S) f) := by
  let g := keep (fun S => ¬ p S) f
  refine le_trans (b := energy w (delta B g)) ?_ ?_
  · apply sum_le_sum
    intro S _
    by_cases hs : p S ∨ delta R f S = 0
    · have he : keep (fun T => ¬ p T) (delta R f) S = 0 := by
        rcases hs with h' | h' <;> simp [keep, h']
      simpa [mass, he] using mass_nonneg hw (delta B g) S
    obtain ⟨hp, hz⟩ := not_or.mp hs
    have he : delta R f S = delta B g S := by
      simp only [delta_apply, Chain, Finset.sum_apply]
      rw [← sum_subset hB (f := fun v => up v f S) (fun v hv hv' =>
        by_contra fun hne => hv' (h S hz hp v hv hne).1)]
      apply sum_congr rfl
      intro v hv
      by_cases hn : p (S.erase v)
      · have ht : up v f S = 0 := by
          by_contra hne
          exact (h S hz hp v (hB hv) hne).2 hn
        rw [ht]
        simp [g, keep, up_apply, hn]
      simp [g, keep, up_apply, hn]
    simp [mass, keep, hp, he]
  · exact (le_add_of_nonneg_right (energy_nonneg hw _)).trans_eq (delta_energy w B g)

end SantaClausGap2.Simplicial
