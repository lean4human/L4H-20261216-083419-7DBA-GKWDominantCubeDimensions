import PackingGlue

namespace CoordinatePacking

open Set Finset CubeLayers
open scoped Classical BigOperators

variable {q k l r m n : ℕ} {S : Set (Point q k)} {T : Set (Point q l)}

def construct (A : LayerChoices q k l r m S) (B : RowChoices q k l r n S T) : Parts q (k+l) :=
  firstParts A ∪ nextParts B

theorem construct_cube {A : LayerChoices q k l r m S} {B : RowChoices q k l r n S T}
    {C : Set (Point q (k+l))} (hc : C ∈ construct A B) : gkwCube C r :=
  hc.elim first_cube next_cube

theorem construct_disjoint (A : LayerChoices q k l r m S) (B : RowChoices q k l r n S T) :
    (construct A B).Pairwise Disjoint := by
  intro C hc D hd ne
  rcases hc with hc | hc <;> rcases hd with hd | hd
  · exact first_disjoint A hc hd ne
  · exact stages_disjoint A B hc hd
  · exact (stages_disjoint A B hd hc).symm
  · exact next_disjoint B hc hd ne

theorem construct_valid (hq : 2 ≤ q)
    (A : LayerChoices q k l r m S) (B : RowChoices q k l r n S T)
    (hS : S.ncard + m*q^r = q^k) (hT : T.ncard + n*q^r = q^l) :
    construct A B ∈ packFiber (r := r) (m := m*q^l+n*S.ncard) (appendSet S T) := by
  have hu : uncovered (construct A B) = appendSet S T := glue_uncovered A B
  have hM : construct A B ∈ exactMatch q (k+l) r (construct A B).ncard :=
    ⟨fun _ h => construct_cube h,construct_disjoint A B,rfl⟩
  have eq := uncovered_size hM
  rw [hu,append_set_size,pow_add] at eq
  have sums : (S.ncard*T.ncard)+(m*q^l+n*S.ncard)*q^r = q^k*q^l := by
    calc
      _ = (S.ncard*(T.ncard+n*q^r))+(m*q^r)*q^l := by ring
      _ = q^k*q^l := by rw [hT,← add_mul,hS]
  have mul := Nat.add_left_cancel (eq.trans sums.symm)
  exact ⟨⟨hM.1,hM.2.1,Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) mul⟩,hu⟩

theorem layer_eq {U V : Set (Point q k)} {y z : Point q l} (p : U.Nonempty)
    (h : layer U y = layer V z) : y = z ∧ U = V := by
  obtain ⟨x,hx⟩ := p
  have m : Fin.append x y ∈ layer V z := h ▸ (append_layer _ _ _ _).mpr ⟨hx,rfl⟩
  have e := ((append_layer _ _ _ _).mp m).2
  subst z
  refine ⟨rfl,?_⟩
  ext u
  have q := congrArg (fun C : Set (Point q (k+l)) => Fin.append u y ∈ C) h
  simpa only [append_layer, and_true] using q.to_iff

theorem row_eq {U V : Set (Point q l)} {x z : Point q k} (p : U.Nonempty)
    (h : row x U = row z V) : x = z ∧ U = V := by
  obtain ⟨y,hy⟩ := p
  have m : Fin.append x y ∈ row z V := h ▸ (append_row _ _ _ _).mpr ⟨rfl,hy⟩
  have e := ((append_row _ _ _ _).mp m).1
  subst z
  refine ⟨rfl,?_⟩
  ext v
  have q := congrArg (fun C : Set (Point q (k+l)) => Fin.append x v ∈ C) h
  simpa only [append_row, true_and] using q.to_iff

theorem first_recover (hq : 2 ≤ q) (hr : 0 < r)
    {A A' : LayerChoices q k l r m S} {B B' : RowChoices q k l r n S T}
    (h : construct A B = construct A' B') : A = A' := by
  have sub {A A' : LayerChoices q k l r m S} {B B' : RowChoices q k l r n S T}
      (h : construct A B = construct A' B') (y : Point q l) : (A y).1 ⊆ (A' y).1 := by
    intro C hc
    have left : layer C y ∈ firstParts A := ⟨y,C,hc,rfl⟩
    have right : layer C y ∈ construct A' B' := h ▸ (Or.inl left : layer C y ∈ construct A B)
    rcases right with ⟨z,D,hD,he⟩ | right
    · obtain ⟨rfl,rfl⟩ := layer_eq (CoordinateCube.cube_nonempty ((A y).2.1.1 C hc)) he
      exact hD
    · exact (cross_directions hq hr left right).elim
  funext y
  exact Subtype.ext (Set.Subset.antisymm (sub h y) (sub h.symm y))

theorem next_recover (hq : 2 ≤ q) (hr : 0 < r)
    {A A' : LayerChoices q k l r m S} {B B' : RowChoices q k l r n S T}
    (h : construct A B = construct A' B') : B = B' := by
  have sub {A A' : LayerChoices q k l r m S} {B B' : RowChoices q k l r n S T}
      (h : construct A B = construct A' B') (x : S) : (B x).1 ⊆ (B' x).1 := by
    intro C hc
    have left : row x.1 C ∈ nextParts B := ⟨x,C,hc,rfl⟩
    have right : row x.1 C ∈ construct A' B' := h ▸ (Or.inr left : row x.1 C ∈ construct A B)
    rcases right with right | ⟨z,D,hD,he⟩
    · exact (cross_directions hq hr right left).elim
    · obtain ⟨ez,rfl⟩ := row_eq (CoordinateCube.cube_nonempty ((B x).2.1.1 C hc)) he
      have eq : x = z := Subtype.ext ez
      subst z
      exact hD
  funext x
  exact Subtype.ext (Set.Subset.antisymm (sub h x) (sub h.symm x))

theorem construct_count (hq : 2 ≤ q) (hr : 0 < r)
    (hS : S.ncard + m*q^r = q^k) (hT : T.ncard + n*q^r = q^l) :
    (packFiber (r := r) (m := m) S).ncard^(q^l) *
      (packFiber (r := r) (m := n) T).ncard^S.ncard ≤
      (packFiber (r := r) (m := m*q^l+n*S.ncard) (appendSet S T)).ncard := by
  let X := LayerChoices q k l r m S × RowChoices q k l r n S T
  let Y := ↥(packFiber (r := r) (m := m*q^l+n*S.ncard) (appendSet S T))
  let f (a : X) : Y := ⟨construct a.1 a.2,construct_valid hq a.1 a.2 hS hT⟩
  have inj : Function.Injective f := by
    intro a b h
    have eq : construct a.1 a.2 = construct b.1 b.2 := congrArg Subtype.val h
    exact Prod.ext (first_recover hq hr eq) (next_recover hq hr eq)
  have card := Fintype.card_le_of_injective f inj
  have P : Fintype.card (Point q l) = q^l := by simp [Point,GKWPoint]
  unfold X LayerChoices RowChoices Y at card
  rw [Fintype.card_prod] at card
  have left : Fintype.card (Point q l → ↥(packFiber (r := r) (m := m) S)) =
      (packFiber (r := r) (m := m) S).ncard^(q^l) := by
    rw [Fintype.card_fun,P,Set.fintypeCard_eq_ncard]
  have right : Fintype.card (S → ↥(packFiber (r := r) (m := n) T)) =
      (packFiber (r := r) (m := n) T).ncard^S.ncard := by
    rw [Fintype.card_fun,Set.fintypeCard_eq_ncard,Set.fintypeCard_eq_ncard]
  rw [left,right,Set.fintypeCard_eq_ncard] at card
  exact card

end CoordinatePacking
