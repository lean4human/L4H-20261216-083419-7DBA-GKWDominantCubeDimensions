import Recover

namespace CubeLayers

open Set Finset
open scoped Classical

variable {q : ℕ}

abbrev Family (q k : ℕ) := Set (Set (Set (V q k)))

def fiber {k : ℕ} (A : Family q k) (S : Set (V q k)) : Family q k :=
  {P ∈ A | singletonVerts P = S}

noncomputable def a {k : ℕ} (A : Family q k) (S : Set (V q k)) : ℝ :=
  (fiber A S).ncard

theorem glue_count (hq : 0 < q) {k r : ℕ} {D : Set ℕ} (A : Family q k)
    (valid : A ⊆ gkwPartitions q k (insert 0 D) univ) :
    ∑ S : Set (V q k), a A S ^ (q^r : ℕ) ≤ gkwF q (k+r) (insert r D) := by
  let X := Σ S : Set (V q k), V q r → ↥(fiber A S)
  let Y := ↥(gkwPartitions q (k+r) (insert r D) (univ : Set (V q (k+r))))
  let image (p : X) : Y :=
    ⟨glue p.1 (fun y => (p.2 y).1), glue_valid hq (fun y => valid (p.2 y).2.1)
      (fun y => (p.2 y).2.2)⟩
  have injective : Function.Injective image := by
    intro p other eq
    have glued : glue p.1 (fun y => (p.2 y).1) = glue other.1 (fun y => (other.2 y).1) :=
      congrArg Subtype.val eq
    have each (y : V q r) : (p.2 y).1 = (other.2 y).1 := by
      rw [← slice_glue (fun v => valid (p.2 v).2.1) (fun v => (p.2 v).2.2) y,
          ← slice_glue (fun v => valid (other.2 v).2.1) (fun v => (other.2 v).2.2) y, glued]
    have same : p.1 = other.1 := by
      let y : V q r := fun _ => ⟨0,hq⟩
      calc
        p.1 = singletonVerts (p.2 y).1 := (p.2 y).2.2.symm
        _ = singletonVerts (other.2 y).1 := congrArg singletonVerts (each y)
        _ = other.1 := (other.2 y).2.2
    cases p with
    | mk s p =>
      cases other with
      | mk t other =>
        change s = t at same
        subst t
        congr 1
        funext y
        exact Subtype.ext (each y)
  have bound := Nat.card_le_card_of_injective image injective
  have layers : Fintype.card (V q r) = q^r := by simp [V, GKWPoint]
  have cardX : Nat.card X = ∑ S : Set (V q k), (fiber A S).ncard ^ (q^r : ℕ) := by
    unfold X
    rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro S _
    rw [Fintype.card_fun,layers, Set.fintypeCard_eq_ncard]
  rw [cardX,Nat.card_coe_set_eq] at bound
  unfold a gkwF
  exact_mod_cast bound

end CubeLayers
