import CubeGeometry

namespace CoordinateCube

open Set Finset
open scoped Classical

def differences {q d : ℕ} (v w : Point q d) : Finset (Fin d) :=
  Finset.univ.filter (fun i => v i ≠ w i)

theorem pair_degree_le {q d r : ℕ} (hq : 2 ≤ q) {v w : Point q d} (ne : v ≠ w) :
    {B : Set (Point q d) | v ∈ B ∧ w ∈ B ∧ gkwCube B r}.ncard ≤
      (d-1).choose (r-1) := by
  have ne' : ∃ i, v i ≠ w i := by
    by_contra h
    push_neg at h
    exact ne (funext h)
  obtain ⟨i,hi⟩ := ne'
  let U := (Finset.univ : Finset (Fin d)).erase i
  let choices := (U.powersetCard (r-1))
  let f (J : Finset (Fin d)) := face (insert i J) v
  have sub : {B : Set (Point q d) | v ∈ B ∧ w ∈ B ∧ gkwCube B r} ⊆
      f '' (↑choices : Set (Finset (Fin d))) := by
    rintro B ⟨hv,hw,I,u,card,rfl⟩
    have heq : face I u = face I v := recenter hv
    have hm : w ∈ face I v := heq ▸ hw
    have mem : i ∈ I := (direction hq I v i).mpr ⟨w,hm,Ne.symm hi⟩
    refine ⟨I.erase i,?_,?_⟩
    · apply Finset.mem_powersetCard.mpr
      refine ⟨?_,by rw [Finset.card_erase_of_mem mem,card]⟩
      intro j hj
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1,Finset.mem_univ _⟩
    · unfold f
      rw [Finset.insert_erase mem]
      exact heq.symm
  have b := (Set.ncard_le_ncard sub).trans (Set.ncard_image_le (s := (↑choices : Set _)) (f := f))
  have size : choices.card = (d-1).choose (r-1) := by
    unfold choices U
    rw [Finset.card_powersetCard,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
  exact b.trans_eq ((Set.ncard_coe_finset choices).trans size)

end CoordinateCube
