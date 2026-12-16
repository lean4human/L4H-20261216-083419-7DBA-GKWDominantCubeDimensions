import Target

namespace CoordinateCube

open Set Finset
open scoped Classical BigOperators

abbrev Point := GKWPoint

def face {q d : ℕ} (I : Finset (Fin d)) (v : Point q d) : Set (Point q d) :=
  {x | ∀ i, i ∉ I → x i = v i}

theorem center_mem {q d : ℕ} (I : Finset (Fin d)) (v : Point q d) : v ∈ face I v :=
  fun _ _ => rfl

theorem face_card {q d : ℕ} (I : Finset (Fin d)) (v : Point q d) :
    (face I v).ncard = q^I.card := by
  let restriction : face I v ≃ (↥I → Fin q) :=
    { toFun := fun x i => x.1 i
      invFun := fun f => ⟨fun i => if h : i ∈ I then f ⟨i,h⟩ else v i,
        by intro i hi; simp [hi]⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext i
        by_cases h : i ∈ I
        · simp [h]
        · simpa only [dite_eq_right h] using (x.2 i h).symm
      right_inv := by intro f; funext i; simp [i.2] }
  rw [← Nat.card_coe_set_eq,Nat.card_congr restriction]
  simp [Nat.card_eq_fintype_card]

theorem cube_card {q d r : ℕ} {B : Set (Point q d)} (hB : gkwCube B r) :
    B.ncard = q^r := by
  obtain ⟨I,v,hI,rfl⟩ := hB
  exact (face_card I v).trans (congrArg (q^·) hI)

theorem cube_nonempty {q d r : ℕ} {B : Set (Point q d)} (hB : gkwCube B r) :
    B.Nonempty := by
  obtain ⟨I,v,_,rfl⟩ := hB
  exact ⟨v,center_mem I v⟩

theorem recenter {q d : ℕ} {I : Finset (Fin d)} {v w : Point q d} (hw : w ∈ face I v) :
    face I v = face I w := by
  ext x
  exact ⟨fun hx i hi => (hx i hi).trans (hw i hi).symm,
    fun hx i hi => (hx i hi).trans (hw i hi)⟩

theorem direction {q d : ℕ} (hq : 2 ≤ q) (I : Finset (Fin d)) (v : Point q d) (i : Fin d) :
    i ∈ I ↔ ∃ w ∈ face I v, w i ≠ v i := by
  constructor
  · intro h
    have other : ∃ t : Fin q, t ≠ v i := by
      let zero : Fin q := ⟨0,by omega⟩
      let one : Fin q := ⟨1,by omega⟩
      by_cases e : v i = zero
      · refine ⟨one,?_⟩
        rw [e]
        intro h
        have h' := congrArg Fin.val h
        change 1 = 0 at h'
        omega
      · exact ⟨zero,Ne.symm e⟩
    obtain ⟨t,ht⟩ := other
    refine ⟨Function.update v i t,?_,by simpa using ht⟩
    intro j hj
    have ne : j ≠ i := fun e => hj (e.symm ▸ h)
    exact Function.update_of_ne ne t v
  · rintro ⟨w,hw,ne⟩
    by_contra absent
    exact ne (hw i absent)

theorem directions_unique {q d : ℕ} (hq : 2 ≤ q) (v : Point q d)
    {I J : Finset (Fin d)} (h : face I v = face J v) : I = J := by
  ext i
  rw [direction hq, direction hq, h]

theorem directions_at_vertex {q d r : ℕ} (hq : 2 ≤ q) (v : Point q d) :
    {B : Set (Point q d) | v ∈ B ∧ gkwCube B r}.ncard = d.choose r := by
  let choices : Finset (Finset (Fin d)) := (Finset.univ : Finset (Fin d)).powersetCard r
  have eq : {B : Set (Point q d) | v ∈ B ∧ gkwCube B r} =
      (fun I => face I v) '' (↑choices : Set (Finset (Fin d))) := by
    ext B
    constructor
    · rintro ⟨hv,I,w,sz,rfl⟩
      exact ⟨I,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,sz⟩, (recenter hv).symm⟩
    · rintro ⟨I,hI,rfl⟩
      exact ⟨center_mem I v,I,v,(Finset.mem_powersetCard.mp hI).2,rfl⟩
  rw [eq,Set.ncard_image_of_injective _ (fun _ _ h => directions_unique hq v h),
    Set.ncard_coe_finset,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

end CoordinateCube
