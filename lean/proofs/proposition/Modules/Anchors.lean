import CubeGeometry

namespace CoordinateCube

open Set Finset
open scoped Classical BigOperators

abbrev Parts (q d : ℕ) := Set (Set (Point q d))

variable {q d : ℕ}

noncomputable def anchor (B : Set (Point q d)) (hB : B.Nonempty) : Point q d :=
  Classical.choose hB

theorem anchor_mem (B : Set (Point q d)) (hB : B.Nonempty) : anchor B hB ∈ B :=
  Classical.choose_spec hB

noncomputable def freeCoordinates (B : Set (Point q d)) (v : Point q d) : Finset (Fin d) :=
  Finset.univ.filter (fun i => ∃ w ∈ B, w i ≠ v i)

theorem recover_face (hq : 2 ≤ q) {B : Set (Point q d)} {r : ℕ} (cube : gkwCube B r)
    {v : Point q d} (hv : v ∈ B) :
    face (freeCoordinates B v) v = B ∧ (freeCoordinates B v).card = r := by
  obtain ⟨I,w,hI,rfl⟩ := cube
  have recenter_eq : face I w = face I v := recenter hv
  have hf : freeCoordinates (face I w) v = I := by
    ext i
    rw [freeCoordinates,Finset.mem_filter_univ,recenter_eq]
    exact (direction hq I v i).symm
  change face (freeCoordinates (face I w) v) v = face I w ∧ (freeCoordinates (face I w) v).card = r
  rw [hf]
  exact ⟨recenter_eq.symm,hI⟩

abbrev NonemptyParts (P : Parts q d) := ↥{B ∈ P | B.Nonempty}

noncomputable def anchors (P : Parts q d) : Finset (Point q d) :=
  (Finset.univ : Finset (NonemptyParts P)).image (fun B => anchor B.1 B.2.2)

noncomputable def records (P : Parts q d) : Finset (Point q d × Fin d) :=
  (Finset.univ : Finset (NonemptyParts P)).biUnion fun B =>
    (freeCoordinates B.1 (anchor B.1 B.2.2)).map
      ⟨fun i => (anchor B.1 B.2.2,i),fun _ _ h => congrArg Prod.snd h⟩

theorem anchor_injective {P : Parts q d} (dis : P.Pairwise Disjoint)
    {B C : Set (Point q d)} (hb : B ∈ P) (hc : C ∈ P) {hB : B.Nonempty} {hC : C.Nonempty}
    (eq : anchor B hB = anchor C hC) : B = C := by
  by_contra ne
  have t := anchor_mem C hC
  rw [← eq] at t
  exact Set.disjoint_left.mp (dis hb hc ne) (anchor_mem B hB) t

theorem from_record {P : Parts q d} (dis : P.Pairwise Disjoint)
    {B : Set (Point q d)} (hB : B.Nonempty) (hb : B ∈ P) (i : Fin d) :
    (anchor B hB,i) ∈ records P ↔ i ∈ freeCoordinates B (anchor B hB) := by
  unfold records
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨C,_,hc⟩
    obtain ⟨j,hj,eq⟩ := Finset.mem_map.mp hc
    change (anchor C.1 C.2.2,j) = (anchor B hB,i) at eq
    have CB := anchor_injective dis C.2.1 hb (congrArg Prod.fst eq)
    have ji := congrArg Prod.snd eq
    change j = i at ji
    have eqv : anchor C.1 C.2.2 = anchor B hB := congrArg Prod.fst eq
    rw [eqv,CB,ji] at hj
    exact hj
  · intro hi
    exact ⟨⟨B,hb,hB⟩,Finset.mem_univ _,
      Finset.mem_map.mpr ⟨i,hi,rfl⟩⟩

theorem recover {P : Parts q d} (hq : 2 ≤ q) {D : Set ℕ} {A : Set (Point q d)}
    (valid : P ∈ gkwPartitions q d D A) :
    P = (fun v : Point q d => face (Finset.univ.filter (fun i => (v,i) ∈ records P)) v)
      '' (↑(anchors P) : Set (Point q d)) := by
  ext B
  constructor
  · intro hb
    obtain ⟨r,_,cube⟩ := valid.1 B hb
    have hn := cube_nonempty cube
    have ha := anchor_mem B hn
    refine ⟨anchor B hn,?_,?_⟩
    · exact Finset.mem_image.mpr ⟨⟨B,hb,hn⟩,Finset.mem_univ _,rfl⟩
    · have eq : Finset.univ.filter (fun i => (anchor B hn,i) ∈ records P) =
          freeCoordinates B (anchor B hn) := by
        ext i
        rw [Finset.mem_filter_univ,from_record valid.2.1 hn hb]
      dsimp
      rw [eq,(recover_face hq cube ha).1]
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨⟨C,hC⟩,_,rfl⟩ := Finset.mem_image.mp (show v ∈ anchors P from hv)
    obtain ⟨r,_,cube⟩ := valid.1 C hC.1
    have eq : Finset.univ.filter (fun i => (anchor C hC.2,i) ∈ records P) =
        freeCoordinates C (anchor C hC.2) := by
      ext i
      exact (Finset.mem_filter_univ _).trans (from_record valid.2.1 hC.2 hC.1 i)
    dsimp
    rw [eq,(recover_face hq cube (anchor_mem C hC.2)).1]
    exact hC.1

end CoordinateCube
