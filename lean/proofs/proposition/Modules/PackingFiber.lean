import FacePacking
import Layers

namespace CoordinatePacking

open Set Finset
open scoped Classical BigOperators

def uncovered {q d : ℕ} (P : Parts q d) : Set (Point q d) := (⋃₀ P)ᶜ

def packFiber {q d r m : ℕ} (S : Set (Point q d)) : Set (Parts q d) :=
  {P ∈ exactMatch q d r m | uncovered P = S}

theorem uncovered_size {q d r m : ℕ} {P : Parts q d} (hp : P ∈ exactMatch q d r m) :
    (uncovered P).ncard + m*q^r = q^d := by
  rw [← packing_size hp]
  exact (Set.ncard_compl_add_ncard (⋃₀ P)).trans (by simp [Nat.card_eq_fintype_card, Point, GKWPoint])

theorem large_pack_fiber (q d r m : ℕ) :
    ∃ S : Set (Point q d), (exactMatch q d r m).ncard ≤
      2^(q^d)*(packFiber (r := r) (m := m) S).ncard := by
  obtain ⟨S,_,hS⟩ := Finset.exists_max_image (Finset.univ : Finset (Set (Point q d)))
    (fun S => (packFiber (r := r) (m := m) S).ncard) Finset.univ_nonempty
  refine ⟨S,?_⟩
  let X := ↥(exactMatch q d r m)
  let Y := Σ T : Set (Point q d), ↥(packFiber (r := r) (m := m) T)
  let f (x : X) : Y := ⟨uncovered x.1,⟨x.1,x.2,rfl⟩⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun a : Y => a.2.1) h)
  have le := Fintype.card_le_of_injective f inj
  rw [Set.fintypeCard_eq_ncard,Fintype.card_sigma] at le
  refine le.trans ?_
  have b : Fintype.card (Set (Point q d)) = 2^(q^d) := by
    simp [Fintype.card_set, Point,GKWPoint]
  rw [← b, ← Finset.card_univ]
  calc
    _ ≤ ∑ _ : Set (Point q d), (packFiber (r := r) (m := m) S).ncard :=
      Finset.sum_le_sum fun T ht => (Set.fintypeCard_eq_ncard _).trans_le (hS T ht)
    _ = _ := by simp

def row {q k l : ℕ} (x : Point q k) (C : Set (Point q l)) : Set (Point q (k+l)) :=
  {z | ((Fin.appendEquiv k l).symm z).1 = x ∧ ((Fin.appendEquiv k l).symm z).2 ∈ C}

theorem append_row {q k l : ℕ} (x u : Point q k) (y : Point q l) (C : Set (Point q l)) :
    Fin.append x y ∈ row u C ↔ x = u ∧ y ∈ C := by
  change ((Fin.appendEquiv k l).symm ((Fin.appendEquiv k l) (x,y))).1 = u ∧
    ((Fin.appendEquiv k l).symm ((Fin.appendEquiv k l) (x,y))).2 ∈ C ↔ _
  rw [Equiv.symm_apply_apply]

theorem row_cube {q k l r : ℕ} {C : Set (Point q l)} (hC : gkwCube C r) (x : Point q k) :
    gkwCube (row x C) r := by
  obtain ⟨S,a,sz,rfl⟩ := hC
  refine ⟨S.map (Fin.natAddEmb k),Fin.append x a,by simp [sz],?_⟩
  ext z
  obtain ⟨⟨u,v⟩,rfl⟩ := (Fin.appendEquiv k l).surjective z
  change Fin.append u v ∈ row x _ ↔
    ∀ i, i ∉ S.map (Fin.natAddEmb k) → Fin.append u v i = Fin.append x a i
  rw [append_row]
  constructor
  · rintro ⟨rfl,hv⟩ j hj
    induction j using Fin.addCases with
    | left j => simp
    | right j =>
      rw [Fin.append_right,Fin.append_right]
      exact hv j (fun h => hj (Finset.mem_map.mpr ⟨j,h,rfl⟩))
  · intro h
    refine ⟨funext (fun i => ?_),fun i hi => ?_⟩
    · have notFree : Fin.castAdd l i ∉ S.map (Fin.natAddEmb k) := by
        intro f
        obtain ⟨j,_,eq⟩ := Finset.mem_map.mp f
        have vals := congrArg Fin.val eq
        change k + j.val = i.val at vals
        omega
      simpa using h (Fin.castAdd l i) notFree
    · have notFree : Fin.natAdd k i ∉ S.map (Fin.natAddEmb k) := by
        intro f
        obtain ⟨j,hj,eq⟩ := Finset.mem_map.mp f
        exact hi (((Fin.natAddEmb k).injective eq) ▸ hj)
      simpa using h (Fin.natAdd k i) notFree

def appendSet {q k l : ℕ} (S : Set (Point q k)) (T : Set (Point q l)) : Set (Point q (k+l)) :=
  {z | ((Fin.appendEquiv k l).symm z).1 ∈ S ∧ ((Fin.appendEquiv k l).symm z).2 ∈ T}

theorem append_mem_set {q k l : ℕ} (S : Set (Point q k)) (T : Set (Point q l))
    (x : Point q k) (y : Point q l) :
    Fin.append x y ∈ appendSet S T ↔ x ∈ S ∧ y ∈ T := by
  change ((Fin.appendEquiv k l).symm ((Fin.appendEquiv k l) (x,y))).1 ∈ S ∧
    ((Fin.appendEquiv k l).symm ((Fin.appendEquiv k l) (x,y))).2 ∈ T ↔ _
  rw [Equiv.symm_apply_apply]

theorem append_set_size {q k l : ℕ} (S : Set (Point q k)) (T : Set (Point q l)) :
    (appendSet S T).ncard = S.ncard*T.ncard := by
  have e : appendSet S T ≃ S × T :=
    { toFun := fun z => (⟨_,z.2.1⟩,⟨_,z.2.2⟩)
      invFun := fun a => ⟨Fin.append a.1.1 a.2.1,(append_mem_set S T _ _).mpr ⟨a.1.2,a.2.2⟩⟩
      left_inv := fun z => Subtype.ext (CubeLayers.append_eq z.1)
      right_inv := by
        intro ⟨x,y⟩
        apply Prod.ext
        · apply Subtype.ext
          exact congrArg Prod.fst ((Fin.appendEquiv k l).symm_apply_apply (x.1,y.1))
        · apply Subtype.ext
          exact congrArg Prod.snd ((Fin.appendEquiv k l).symm_apply_apply (x.1,y.1)) }
  rw [← Nat.card_coe_set_eq,Nat.card_congr e,Nat.card_prod,Nat.card_coe_set_eq,Nat.card_coe_set_eq]

end CoordinatePacking
