import CubeGeometry
import FiniteMatching

namespace CoordinatePacking

open Set Finset CoordinateCube
open scoped Classical BigOperators

abbrev Point := GKWPoint
abbrev Parts (q d : ℕ) := Set (Set (Point q d))

theorem number_of_faces {q d r : ℕ} (hq : 2 ≤ q) :
    {B : Set (Point q d) | gkwCube B r}.ncard * q^r = q^d*d.choose r := by
  let S := (Set.toFinite {B : Set (Point q d) | gkwCube B r}).toFinset
  let pairs := S.sigma (fun B => (Set.toFinite B).toFinset)
  have a : pairs.card = S.card*q^r := by
    rw [Finset.card_sigma]
    apply Finset.sum_const_nat
    intro B h
    have cube : gkwCube B r := by simpa [S] using h
    rw [← Set.ncard_eq_toFinset_card,cube_card cube]
  let P : Finset (Point q d) := Finset.univ
  let l (v : Point q d) := (Set.toFinite {B : Set (Point q d) | v ∈ B ∧ gkwCube B r}).toFinset
  let dual := P.sigma l
  have b : dual.card = q^d*d.choose r := by
    rw [Finset.card_sigma,show q^d = P.card by simp [P,Point,GKWPoint]]
    apply Finset.sum_const_nat
    intro v _
    rw [← Set.ncard_eq_toFinset_card,directions_at_vertex hq]
  have e : pairs.card ≤ dual.card := by
    apply Finset.card_le_card_of_injOn
      (fun (x : Sigma (fun _ : Set (Point q d) => Point q d)) =>
        (⟨x.2,x.1⟩ : Sigma (fun _ : Point q d => Set (Point q d))))
    · rintro ⟨B,v⟩ hx
      have p := Finset.mem_sigma.mp hx
      have hv : v ∈ B := by simpa using p.2
      have hb : gkwCube B r := by simpa [S] using p.1
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,by simp [l,hv,hb]⟩
    · rintro ⟨B,v⟩ _ ⟨C,w⟩ _ eq
      cases eq
      rfl
  have f : dual.card ≤ pairs.card := by
    apply Finset.card_le_card_of_injOn
      (fun (x : Sigma (fun _ : Point q d => Set (Point q d))) =>
        (⟨x.2,x.1⟩ : Sigma (fun _ : Set (Point q d) => Point q d)))
    · rintro ⟨v,B⟩ hy
      have h : v ∈ B ∧ gkwCube B r := by simpa [l] using (Finset.mem_sigma.mp hy).2
      exact Finset.mem_sigma.mpr ⟨by simp [S,h.2],by simp [h.1]⟩
    · rintro ⟨v,B⟩ _ ⟨w,C⟩ _ eq
      cases eq
      rfl
  change _ * q^r = _
  rw [Set.ncard_eq_toFinset_card (_ : Set (Set (Point q d)))]
  exact a.symm.trans ((Nat.le_antisymm e f).trans b)

def exactMatch (q d r m : ℕ) : Set (Parts q d) :=
  {P | (∀ B ∈ P, gkwCube B r) ∧ P.Pairwise Disjoint ∧ P.ncard = m}

theorem packing_size {q d r m : ℕ} {P : Parts q d} (hp : P ∈ exactMatch q d r m) :
    (⋃₀ P).ncard = m*q^r := by
  let T := (Set.toFinite P).toFinset
  have u : ⋃₀ P = ⋃ B ∈ P, B := sUnion_eq_biUnion
  rw [u,(Set.toFinite P).ncard_biUnion (fun B _ => Set.toFinite B) hp.2.1,
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite P)]
  change (∑ B ∈ T, B.ncard) = _
  calc
    _ = ∑ _ ∈ T, q^r := Finset.sum_congr rfl (fun B hb => cube_card (hp.1 B (by simpa [T] using hb)))
    _ = _ := by
      have tc : T.card = m := (Set.ncard_eq_toFinset_card P).symm.trans hp.2.2
      simp [tc]

noncomputable def allFaces (q d r : ℕ) : Finset (Set (Point q d)) :=
  (Set.toFinite {B : Set (Point q d) | gkwCube B r}).toFinset

noncomputable def faceConflicts (q d r : ℕ) (B : Set (Point q d)) : Finset (Set (Point q d)) :=
  (allFaces q d r).filter (fun C => ¬ Disjoint B C)

theorem faces_mem {q d r : ℕ} {B : Set (Point q d)} :
    B ∈ allFaces q d r ↔ gkwCube B r := by simp [allFaces]

theorem conflict_bound {q d r : ℕ} (hq : 2 ≤ q) {B : Set (Point q d)}
    (hb : B ∈ allFaces q d r) : (faceConflicts q d r B).card ≤ q^r*d.choose r := by
  let S := (Set.toFinite B).toFinset
  let star (v : Point q d) := (Set.toFinite {C : Set (Point q d) | v ∈ C ∧ gkwCube C r}).toFinset
  have sub : faceConflicts q d r B ⊆ S.biUnion star := by
    intro C hc
    obtain ⟨cube,overlap⟩ := Finset.mem_filter.mp hc
    obtain ⟨x,hx,hy⟩ := Set.not_disjoint_iff.mp overlap
    exact Finset.mem_biUnion.mpr ⟨x,by simpa [S] using hx,by simp [star,hy,faces_mem.mp cube]⟩
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  have sc : S.card = q^r := (Set.ncard_eq_toFinset_card B).symm.trans (cube_card (faces_mem.mp hb))
  rw [← sc]
  refine le_of_eq (Finset.sum_const_nat (fun v _ => ?_))
  rw [← Set.ncard_eq_toFinset_card,directions_at_vertex hq]

theorem packing_greedy {q d r m : ℕ} (hq : 2 ≤ q) :
    ((allFaces q d r).card - m*(q^r*d.choose r))^m ≤ (exactMatch q d r m).ncard*m.factorial := by
  let U := allFaces q d r
  let c := faceConflicts q d r
  have h := FiniteMatching.matching_greedy U c
    (fun B hb => Finset.mem_filter.mpr ⟨hb,fun dis => (cube_nonempty (faces_mem.mp hb)).ne_empty
      (disjoint_self.mp dis)⟩)
    (fun A _ B hb hab =>
      Finset.mem_filter.mpr ⟨hb, fun d => (Finset.mem_filter.mp hab).2 d.symm⟩)
    (q^r*d.choose r) m (fun _ hb => conflict_bound hq hb)
  have sz : (FiniteMatching.matchings U c m).card ≤ (exactMatch q d r m).ncard := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn (fun S : Finset (Set (Point q d)) => (↑S : Parts q d))
    · intro S hS
      have hS' : S ∈ FiniteMatching.matchings U c m := hS
      obtain ⟨sub,sc,pair⟩ := FiniteMatching.mem_matchings.mp hS'
      refine ⟨fun B hb => faces_mem.mp (sub hb),?_,by simpa using sc⟩
      intro A ha B hb ne
      by_contra bad
      exact pair ha hb ne (Finset.mem_filter.mpr ⟨sub hb,bad⟩)
    · exact fun _ _ _ _ eq => Finset.coe_injective eq
  exact h.trans (Nat.mul_le_mul_right _ sz)

end CoordinatePacking
