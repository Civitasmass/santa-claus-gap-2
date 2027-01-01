module

public import SantaClausGap2.Chains

/-! The homological colorful face lemma via two carried chain maps.
The return map is filled in the label simplex. Repeated labels are
automatically killed by the dimension of the carrier. -/

@[expose] public section

noncomputable section
open Finset
namespace SantaClausGap2.Simplicial

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {W : Type*} [Fintype W] [DecidableEq W]
  {G : Complex W} {A : Finset V → Set W}

private def extendFaces (f : Finset V → Chain W) : Chain V →ₗ[ℝ] Chain W where
  toFun c := ∑ S, c S • f S
  map_add' _ _ := by simp [add_smul, sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum, mul_smul]

omit [Fintype W] [DecidableEq W] in
private theorem extend_face (f : Finset V → Chain W) (S : Finset V) :
    extendFaces f (face S) = f S := by
  change ∑ T, face S T • f T = _
  simp [face, ite_smul]

theorem expand_chain (c : Chain V) : ∑ S, c S • face S = c := by
  ext T
  simp [face, mul_ite]

omit [Fintype W] [DecidableEq W] in
theorem map_on_faces (F : Chain V →ₗ[ℝ] Chain W) (c : Chain V) :
    F c = ∑ S, c S • F (face S) := by
  simpa only [map_sum, map_smul] using congrArg F (expand_chain c).symm

omit [Fintype W] [DecidableEq W] in
private theorem map_eq_on (F L : Chain V →ₗ[ℝ] Chain W) (c : Chain V)
    (h : ∀ S, c S ≠ 0 → F (face S) = L (face S)) : F c = L c := by
  rw [map_on_faces F, map_on_faces L]
  refine sum_congr rfl fun S _ => ?_
  by_cases hs : c S = 0
  · simp [hs]
  rw [h S hs]

omit [Fintype W] [DecidableEq W] in
private theorem map_mem_on (F : Chain V →ₗ[ℝ] Chain W) (c : Chain V)
    {B : Submodule ℝ (Chain W)} (h : ∀ S, c S ≠ 0 → F (face S) ∈ B) : F c ∈ B := by
  rw [map_on_faces]
  refine B.sum_mem fun S _ => ?_
  by_cases hs : c S = 0
  · simp [hs]
  exact B.smul_mem _ (h S hs)

private theorem commute_on (F : Chain V →ₗ[ℝ] Chain W) (c : Chain V)
    (h : ∀ S, c S ≠ 0 → boundary (F (face S)) = F (boundary (face S))) :
    boundary (F c) = F (boundary c) :=
  map_eq_on (boundary.comp F) (F.comp boundary) c h

omit [Fintype V] in
private theorem simplex_mem (S : Finset V) :
    face S ∈ chains (simplex V) (↑S : Set V) S.card :=
  face_mem trivial (Set.Subset.refl _)

private theorem subfaces {S T : Finset V} (h : boundary (face S) T ≠ 0) :
    T.card + 1 = S.card ∧ T ⊆ S := by
  simp only [boundary_apply, Chain, Finset.sum_apply] at h
  obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hm, hs⟩ := down_support hu
  have : S = insert u T := by simpa [face] using hs
  subst S
  exact ⟨(card_insert_of_notMem hm).symm, subset_insert _ _⟩

/-- A chain map carried by the sets A S. -/
private structure Carried (G : Complex W) (A : Finset V → Set W)
    (F : Chain V →ₗ[ℝ] Chain W) : Prop where
  empty : F (face ∅) = face ∅
  mem : ∀ S : Finset V, F (face S) ∈ chains G (A S) S.card
  comm : ∀ S : Finset V, boundary (F (face S)) = F (boundary (face S))

private theorem build_map (hmono : Monotone A)
    (fill : ∀ (S : Finset V), ∀ n, S.card = n+1 →
      ∀ z ∈ chains G (A S) n, boundary z = 0 →
        ∃ y ∈ chains G (A S) (n+1), boundary y = z) :
    ∃ F, Carried G A F := by
  classical
  suffices aux : ∀ n : ℕ, ∃ F : Chain V →ₗ[ℝ] Chain W, F (face ∅) = face ∅ ∧
      ∀ S : Finset V, S.card ≤ n →
        F (face S) ∈ chains G (A S) S.card ∧ boundary (F (face S)) = F (boundary (face S)) by
    obtain ⟨F, h0, hF⟩ := aux (Fintype.card V)
    exact ⟨F, h0, fun S => (hF S S.card_le_univ).1,
      fun S => (hF S S.card_le_univ).2⟩
  intro n
  induction n with
  | zero =>
    refine ⟨extendFaces (fun _ => face ∅), extend_face _ _, fun S h => ?_⟩
    have : S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    subst S
    rw [extend_face, boundary_empty, boundary_empty, map_zero]
    exact ⟨empty_mem, rfl⟩
  | succ n ih =>
    obtain ⟨F, h0, hF⟩ := ih
    have step : ∀ S : Finset V, ∃ y : Chain W, (S.card ≤ n → y = F (face S)) ∧
        (S.card ≤ n+1 →
          y ∈ chains G (A S) S.card ∧ boundary y = F (boundary (face S))) := by
      intro S
      by_cases hle : S.card ≤ n
      · exact ⟨F (face S), fun _ => rfl, fun _ => hF S hle⟩
      by_cases hg : S.card ≤ n+1
      · have hs : S.card = n+1 := Nat.le_antisymm hg (Nat.lt_of_not_ge hle)
        have hm : F (boundary (face S)) ∈ chains G (A S) n := by
          apply map_mem_on
          intro T ht
          obtain ⟨he, hsub⟩ := subfaces ht
          have he' := Nat.succ.inj (he.trans hs)
          have hT := (hF T he'.le).1
          rw [he'] at hT
          exact chains_mono (hmono hsub) hT
        have hd : boundary (F (boundary (face S))) = 0 := by
          rw [commute_on, boundary_boundary, map_zero]
          intro T ht
          obtain ⟨he, hsub⟩ := subfaces ht
          exact (hF T (Nat.succ.inj (he.trans hs)).le).2
        obtain ⟨y, hy, he⟩ := fill S n hs _ hm hd
        exact ⟨y, fun h => (hle h).elim, fun _ => ⟨hs.symm ▸ hy, he⟩⟩
      exact ⟨0, fun h => (hle h).elim, fun h => (hg h).elim⟩
    choose f hf hf' using step
    refine ⟨extendFaces f, ?_, fun S hle => ?_⟩
    · rw [extend_face, hf ∅ (by simp), h0]
    · obtain ⟨hm, hd⟩ := hf' S hle
      rw [extend_face, hd]
      refine ⟨hm, map_eq_on _ _ _ fun T ht => ?_⟩
      rw [extend_face, hf T (Nat.le_of_succ_le_succ ((subfaces ht).1.le.trans hle))]

private theorem simplex_map (hmono : Monotone A)
    (hne : ∀ S : Finset V, S.Nonempty → (A S).Nonempty) :
    ∃ F, Carried (simplex W) A F := by
  apply build_map hmono
  intro S n hn z hz hd
  obtain ⟨u, hu⟩ := hne S (card_pos.mp (by omega))
  exact cone_fill hu hz hd

/-- A top-dimensional cycle in a nonempty simplex vanishes. -/
private theorem top_cycle {S : Finset V} (hne : S.Nonempty) {z : Chain V}
    (hm : z ∈ chains (simplex V) (↑S : Set V) S.card) (hd : boundary z = 0) : z = 0 := by
  obtain ⟨u, hu⟩ := hne
  have h : up u z = 0 := by
    ext T
    by_contra ht
    obtain ⟨_, h'⟩ := up_support (show up u z T ≠ 0 from ht)
    obtain ⟨he, _, hs⟩ := supported hm h'
    have e := eq_of_subset_of_card_le (coe_subset.mp hs) he.ge
    exact notMem_erase u T (e.symm ▸ hu)
  simpa [hd, h] using (boundary_up u z).symm

/-- If the two carriers send each face back inside itself, the composite
    fixes that face, including its orientation. -/
private theorem comp_face {B : Finset W → Set V}
    {F : Chain V →ₗ[ℝ] Chain W} {L : Chain W →ₗ[ℝ] Chain V}
    (hf : Carried G A F) (hl : Carried (simplex V) B L)
    (h : ∀ S : Finset V, ∀ T : Finset W, (↑T : Set W) ⊆ A S →
      B T ⊆ (↑S : Set V))
    (S : Finset V) : L (F (face S)) = face S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · rw [hf.empty, hl.empty]
    have hm := hf.mem S
    have hm' : L (F (face S)) ∈ chains (simplex V) (↑S : Set V) S.card := by
      apply map_mem_on
      intro T ht
      obtain ⟨he, _, hT⟩ := supported hm ht
      have h2 := h S T hT
      rw [← he]
      exact chains_mono h2 (hl.mem T)
    apply sub_eq_zero.mp
    apply top_cycle hne ((chains _ _ _).sub_mem hm' (simplex_mem S))
    rw [map_sub, sub_eq_zero, commute_on L _ (fun T _ => hl.comm T), hf.comm S]
    refine map_eq_on (L.comp F) LinearMap.id _ fun T ht => ?_
    obtain ⟨he, hT⟩ := subfaces ht
    exact ih T ⟨hT, fun ht => by have := card_le_card ht; omega⟩

/-- If each nonempty label restriction fills cycles one size below its
cardinality, some face meets every label. -/
theorem colorful {P : Type*} [Fintype P] [DecidableEq P]
    (H : Complex V) (part : V → P)
    (h : ∀ (Q : Finset P) (n : ℕ), Q.card = n + 1 →
      ¬ Nonbounding H {v | part v ∈ Q} n) :
    ∃ S, H.mem S ∧ ∀ p, ∃ v ∈ S, part v = p := by
  let A : Finset P → Set V := fun Q => {v | part v ∈ Q}
  let B : Finset V → Set P := fun S => part '' (↑S : Set V)
  have hex : ∃ F, Carried H A F := by
    apply build_map (A := A) (fun _ _ h _ hv => h hv)
    intro Q n hn z hz hd
    by_contra hn'
    exact h Q n hn ⟨z, hz, hd, hn'⟩
  obtain ⟨F, hf⟩ := hex
  obtain ⟨L, hl⟩ := simplex_map (A := B)
    (fun _ _ ht => Set.image_mono (coe_subset.mpr ht))
    (fun _ ⟨v, hv⟩ => ⟨part v, v, hv, rfl⟩)
  have he : L (F (face univ)) = face univ := by
    refine comp_face hf hl ?_ _
    intro Q T ht
    rintro _ ⟨v, hv, rfl⟩
    exact ht hv
  have hne : L (F (face univ)) univ ≠ 0 := by rw [he, face_self]; exact one_ne_zero
  rw [map_on_faces L] at hne
  simp only [Chain, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hne
  obtain ⟨S, _, hs⟩ := exists_ne_zero_of_sum_ne_zero hne
  have hi := (supported (hf.mem univ) (left_ne_zero_of_mul hs)).2.1
  have hb := (supported (hl.mem S) (right_ne_zero_of_mul hs)).2.2
  have hall : ∀ p, ∃ v ∈ S, part v = p := fun p => hb (mem_univ p)
  exact ⟨S, hi, hall⟩

end SantaClausGap2.Simplicial
