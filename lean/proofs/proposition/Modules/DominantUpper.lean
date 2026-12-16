import DimensionScores

namespace CoordinateCube

open Set Finset Filter Topology
open scoped Classical BigOperators

theorem upper_of_scores {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) {D : Set ℕ}
    {β : ℝ} (hi : ∀ r ∈ D, score q r ≤ β) :
    gkwF q d D ≤ Real.exp (β*(q:ℝ)^d*Real.log d+(1+Real.log 2)*(q:ℝ)^d) := by
  let S := gkwPartitions q d D (Set.univ : Set (Point q d))
  let N := (q:ℝ)^d
  apply count_of_code hq hd S (β*N) (Set.Subset.rfl)
  intro P hp
  let dim (B : NonemptyParts P) : ℕ := Classical.choose (hp.1 B.1 B.2.1)
  have hd (B : NonemptyParts P) : dim B ∈ D ∧ gkwCube B.1 (dim B) :=
    Classical.choose_spec (hp.1 B.1 B.2.1)
  rw [records_card hq hp dim (fun B => (hd B).2),Nat.cast_sum]
  have n : ∑ B : NonemptyParts P, (B.1.ncard:ℝ) = N := by
    have e := sum_of_parts hp
    change (Set.univ : Set (Point q d)).ncard = _ at e
    rw [Set.ncard_univ,Nat.card_fun,Nat.card_fin,Nat.card_fin] at e
    unfold N
    exact_mod_cast e.symm
  rw [← n,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro B _
  rw [cube_card (hd B).2,Nat.cast_pow]
  apply (div_le_iff₀ (by positivity : 0 < (q:ℝ)^dim B)).mp
  exact hi _ (hd B).1

theorem gap_upper {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) {D : Set ℕ}
    {β κ ε : ℝ} (κ0 : 0 ≤ κ) (hi : ∀ r ∈ D, score q r ≤ β)
    (gap : ∀ r ∈ D, score q r ≠ β → score q r ≤ β-κ) :
    let I := {r ∈ D | score q r = β}
    ({P ∈ gkwPartitions q d D Set.univ | (gkwCovered P I:ℝ) ≤ (1-ε)*(q:ℝ)^d}.ncard:ℝ) ≤
      Real.exp ((β-κ*ε)*(q:ℝ)^d*Real.log d+(1+Real.log 2)*(q:ℝ)^d) := by
  let I := {r ∈ D | score q r = β}
  let S := {P ∈ gkwPartitions q d D Set.univ | (gkwCovered P I:ℝ) ≤ (1-ε)*(q:ℝ)^d}
  let N := (q:ℝ)^d
  apply count_of_code hq hd S ((β-κ*ε)*N) (fun _ h => h.1)
  intro P hp
  let dim (B : NonemptyParts P) : ℕ := Classical.choose (hp.1.1 B.1 B.2.1)
  have hd (B : NonemptyParts P) : dim B ∈ D ∧ gkwCube B.1 (dim B) :=
    Classical.choose_spec (hp.1.1 B.1 B.2.1)
  let z (B : NonemptyParts P) : ℝ := B.1.ncard
  let good (B : NonemptyParts P) : Prop := ∃ r ∈ I, gkwCube B.1 r
  have unique (B : NonemptyParts P) (r : ℕ) (c : gkwCube B.1 r) : r = dim B :=
    Nat.pow_right_injective hq ((cube_card c).symm.trans (cube_card (hd B).2))
  have eq (B : NonemptyParts P) : good B ↔ score q (dim B) = β := by
    constructor
    · rintro ⟨r,hr,c⟩
      have e := unique B r c
      exact e ▸ hr.2
    · intro h
      exact ⟨dim B,⟨(hd B).1,h⟩,(hd B).2⟩
  have total : (∑ B, z B) = N := by
    have e := sum_of_parts hp.1
    change (Set.univ : Set (Point q d)).ncard = _ at e
    rw [Set.ncard_univ,Nat.card_fun,Nat.card_fin,Nat.card_fin] at e
    unfold z N
    exact_mod_cast e.symm
  have covered : (∑ B, if good B then z B else 0) = (gkwCovered P I:ℝ) := by
    have e := congrArg (fun x : ℕ => (x:ℝ)) (sum_of_covered (I := I) hp.1).symm
    push_cast at e
    simpa only [Nat.cast_ite,Nat.cast_zero] using e
  rw [records_card hq hp.1 dim (fun B => (hd B).2),Nat.cast_sum]
  have each (B : NonemptyParts P) :
      (dim B:ℝ) ≤ (β-κ)*z B+κ*(if good B then z B else 0) := by
    have dpos : 0 < (q:ℝ)^dim B := by positivity
    have z_eq : z B = (q:ℝ)^dim B := by unfold z; rw [cube_card (hd B).2,Nat.cast_pow]
    by_cases g : good B
    · rw [if_pos g]
      have h := (div_le_iff₀ dpos).mp (hi (dim B) (hd B).1)
      change (dim B:ℝ) ≤ β*(q:ℝ)^dim B at h
      rw [z_eq]
      linarith only [h]
    · rw [if_neg g,mul_zero,add_zero,z_eq]
      exact (div_le_iff₀ dpos).mp (gap (dim B) (hd B).1 (fun e => g ((eq B).mpr e)))
  refine (Finset.sum_le_sum (fun B _ => each B)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,total,covered]
  have h := mul_le_mul_of_nonneg_left hp.2 κ0
  change _ ≤ (β-κ*ε)*N
  change κ*(gkwCovered P I:ℝ) ≤ κ*((1-ε)*N) at h
  linarith only [h]

end CoordinateCube
