import PackingFiber

namespace CoordinatePacking

open Set Finset CubeLayers
open scoped Classical BigOperators

variable {q k l r m n : ℕ} {S : Set (Point q k)} {T : Set (Point q l)}

abbrev LayerChoices (q k l r m : ℕ) (S : Set (Point q k)) :=
  Point q l → ↥(packFiber (r := r) (m := m) S)

abbrev RowChoices (q k l r n : ℕ) (S : Set (Point q k)) (T : Set (Point q l)) :=
  S → ↥(packFiber (r := r) (m := n) T)

def firstParts (A : LayerChoices q k l r m S) : Parts q (k+l) :=
  {C | ∃ y, ∃ B ∈ (A y).1, C = layer B y}

def nextParts (B : RowChoices q k l r n S T) : Parts q (k+l) :=
  {C | ∃ x, ∃ D ∈ (B x).1, C = row x.1 D}

theorem in_first {A : LayerChoices q k l r m S} (x : Point q k) (y : Point q l) :
    Fin.append x y ∈ ⋃₀ firstParts A ↔ x ∉ S := by
  have hs : x ∉ S ↔ x ∈ ⋃₀ (A y).1 := by
    have h := congrArg (fun U : Set (Point q k) => x ∉ U) (A y).2.2
    simpa [uncovered] using h.symm
  rw [hs]
  constructor
  · rintro ⟨C,⟨v,D,hD,rfl⟩,hz⟩
    obtain ⟨hx,rfl⟩ := (append_layer _ _ _ _).mp hz
    exact Set.mem_sUnion_of_mem hx hD
  · rintro ⟨D,hD,hx⟩
    exact Set.mem_sUnion_of_mem ((append_layer _ _ _ _).mpr ⟨hx,rfl⟩) ⟨y,D,hD,rfl⟩

theorem in_next {B : RowChoices q k l r n S T} (x : Point q k) (y : Point q l) :
    Fin.append x y ∈ ⋃₀ nextParts B ↔ x ∈ S ∧ y ∉ T := by
  constructor
  · rintro ⟨C,⟨u,D,hD,rfl⟩,hz⟩
    obtain ⟨hx,hy⟩ := (append_row _ _ _ _).mp hz
    refine ⟨hx ▸ u.2,?_⟩
    rw [← (B u).2.2]
    exact fun h => h (Set.mem_sUnion_of_mem hy hD)
  · rintro ⟨hs,ht⟩
    let u : S := ⟨x,hs⟩
    rw [← (B u).2.2] at ht
    have h : y ∈ ⋃₀ (B u).1 := by simpa [uncovered] using ht
    obtain ⟨D,hD,hy⟩ := Set.mem_sUnion.mp h
    exact Set.mem_sUnion_of_mem ((append_row _ _ _ _).mpr ⟨rfl,hy⟩) ⟨u,D,hD,rfl⟩

theorem first_disjoint (A : LayerChoices q k l r m S) : (firstParts A).Pairwise Disjoint := by
  intro C hc D hd ne
  apply Set.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.appendEquiv k l).surjective z
  obtain ⟨v,E,hE,rfl⟩ := hc
  obtain ⟨w,F,hF,rfl⟩ := hd
  obtain ⟨he,rfl⟩ := (append_layer _ _ _ _).mp hz
  obtain ⟨hf,rfl⟩ := (append_layer _ _ _ _).mp hz'
  exact Set.disjoint_left.mp ((A y).2.1.2.1 hE hF (fun h => ne (congrArg (fun C => layer C y) h))) he hf

theorem next_disjoint (B : RowChoices q k l r n S T) : (nextParts B).Pairwise Disjoint := by
  intro C hc D hd ne
  apply Set.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.appendEquiv k l).surjective z
  obtain ⟨u,E,hE,rfl⟩ := hc
  obtain ⟨v,F,hF,rfl⟩ := hd
  obtain ⟨eq,he⟩ := (append_row _ _ _ _).mp hz
  obtain ⟨eq',hf⟩ := (append_row _ _ _ _).mp hz'
  have same : u = v := Subtype.ext (eq.symm.trans eq')
  subst v
  exact Set.disjoint_left.mp ((B u).2.1.2.1 hE hF (fun h => ne (congrArg (row u.1) h))) he hf

theorem stages_disjoint (A : LayerChoices q k l r m S) (B : RowChoices q k l r n S T)
    {C D : Set (Point q (k+l))} (hc : C ∈ firstParts A) (hd : D ∈ nextParts B) :
    Disjoint C D := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.appendEquiv k l).surjective z
  exact (in_first x y).mp (Set.mem_sUnion_of_mem hz hc)
    ((in_next x y).mp (Set.mem_sUnion_of_mem hz' hd)).1

theorem glue_uncovered (A : LayerChoices q k l r m S) (B : RowChoices q k l r n S T) :
    uncovered (firstParts A ∪ nextParts B) = appendSet S T := by
  ext z
  obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.appendEquiv k l).surjective z
  have h1 := in_first (A := A) x y
  have h2 := in_next (B := B) x y
  change Fin.append x y ∈ uncovered _ ↔ Fin.append x y ∈ appendSet S T
  rw [uncovered,Set.sUnion_union,Set.mem_compl_iff,Set.mem_union,h1,h2,append_mem_set]
  tauto

theorem first_cube {A : LayerChoices q k l r m S} {C : Set (Point q (k+l))}
    (hc : C ∈ firstParts A) : gkwCube C r := by
  obtain ⟨y,B,hB,rfl⟩ := hc
  exact layer_cube ((A y).2.1.1 B hB) y

theorem next_cube {B : RowChoices q k l r n S T} {C : Set (Point q (k+l))}
    (hc : C ∈ nextParts B) : gkwCube C r := by
  obtain ⟨x,D,hD,rfl⟩ := hc
  exact row_cube ((B x).2.1.1 D hD) x.1

theorem cross_directions (hq : 2 ≤ q) (hr : 0 < r)
    {A : LayerChoices q k l r m S} {B : RowChoices q k l r n S T}
    {C : Set (Point q (k+l))} (hc : C ∈ firstParts A) (hd : C ∈ nextParts B) : False := by
  obtain ⟨y,U,hU,eqU⟩ := hc
  obtain ⟨x,V,_,eqV⟩ := hd
  have sub : U ⊆ ({x.1} : Set (Point q k)) := by
    intro w hw
    have wm : Fin.append w y ∈ C := eqU ▸ (append_layer _ _ _ _).mpr ⟨hw,rfl⟩
    have wr : Fin.append w y ∈ row x.1 V := eqV ▸ wm
    exact Set.mem_singleton_iff.mpr ((append_row _ _ _ _).mp wr).1
  have c := Set.ncard_le_ncard sub
  rw [CoordinateCube.cube_card ((A y).2.1.1 U hU),Set.ncard_singleton] at c
  have h : q^1 ≤ q^r := Nat.pow_le_pow_right (by omega) (by omega)
  simp only [pow_one] at h
  omega

end CoordinatePacking
