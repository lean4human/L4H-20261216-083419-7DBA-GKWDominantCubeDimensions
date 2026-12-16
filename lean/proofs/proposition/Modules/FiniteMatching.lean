import Mathlib

namespace FiniteMatching

open Finset
open scoped Classical BigOperators

variable {α : Type*} [DecidableEq α]

def matchings (U : Finset α) (conflicts : α → Finset α) (k : ℕ) : Finset (Finset α) :=
  (U.powersetCard k).filter fun S => (S : Set α).Pairwise fun a b => b ∉ conflicts a

theorem mem_matchings {U : Finset α} {conflicts : α → Finset α} {k : ℕ} {S : Finset α} :
    S ∈ matchings U conflicts k ↔
      S ⊆ U ∧ S.card = k ∧ (S : Set α).Pairwise fun a b => b ∉ conflicts a := by
  simp [matchings, and_assoc]

def available (U : Finset α) (conflicts : α → Finset α) (S : Finset α) : Finset α :=
  U \ S.biUnion conflicts

theorem available_lower (U : Finset α) (conflicts : α → Finset α)
    (c : ℕ) (bound : ∀ a ∈ U, (conflicts a).card ≤ c)
    {S : Finset α} (sub : S ⊆ U) :
    U.card - S.card*c ≤ (available U conflicts S).card := by
  have h : (S.biUnion conflicts).card ≤ S.card*c := calc
    _ ≤ ∑ a ∈ S, (conflicts a).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ S, c := Finset.sum_le_sum fun a ha => bound a (sub ha)
    _ = _ := by simp
  exact (Nat.sub_le_sub_left h U.card).trans (Finset.le_card_sdiff _ _)

theorem matching_step (U : Finset α) (conflicts : α → Finset α)
    (self : ∀ a ∈ U, a ∈ conflicts a)
    (symm : ∀ a ∈ U, ∀ b ∈ U, a ∈ conflicts b → b ∈ conflicts a)
    (c k : ℕ) (bound : ∀ a ∈ U, (conflicts a).card ≤ c) :
    (matchings U conflicts k).card*(U.card-k*c) ≤ (matchings U conflicts (k+1)).card*(k+1) := by
  let old := matchings U conflicts k
  let new := matchings U conflicts (k+1)
  let A := old.sigma (available U conflicts)
  let B := new.sigma id
  have l : old.card*(U.card-k*c) ≤ A.card := by
    calc
      _ = ∑ _ ∈ old, (U.card-k*c) := by simp
      _ ≤ ∑ S ∈ old, (available U conflicts S).card := by
        apply Finset.sum_le_sum
        intro S hS
        have hS' : S ∈ matchings U conflicts k := hS
        obtain ⟨sub,sz,_⟩ := mem_matchings.mp hS'
        rw [← sz]
        exact available_lower U conflicts c bound sub
      _ = A.card := (Finset.card_sigma _ _).symm
  have r : B.card = new.card*(k+1) := by
    calc
      B.card = ∑ S ∈ new, S.card := Finset.card_sigma _ _
      _ = ∑ _ ∈ new, (k+1) := by
        apply Finset.sum_congr rfl
        intro S hS
        have hS' : S ∈ matchings U conflicts (k+1) := hS
        exact (mem_matchings.mp hS').2.1
      _ = _ := by simp
  have i : A.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn (fun x : Sigma (fun _ : Finset α => α) => ⟨insert x.2 x.1,x.2⟩)
    · rintro ⟨S,a⟩ h
      obtain ⟨hS,ha⟩ := Finset.mem_sigma.mp h
      obtain ⟨sub,sz,pair⟩ := mem_matchings.mp hS
      have aU := (Finset.mem_sdiff.mp ha).1
      have avoid (b : α) (hb : b ∈ S) : a ∉ conflicts b :=
        fun he => (Finset.mem_sdiff.mp ha).2 (Finset.mem_biUnion.mpr ⟨b,hb,he⟩)
      have fresh : a ∉ S := fun h => avoid a h (self a aU)
      apply Finset.mem_sigma.mpr
      refine ⟨mem_matchings.mpr ⟨Finset.insert_subset aU sub,by rw [Finset.card_insert_of_notMem fresh,sz],?_⟩,
        Finset.mem_insert_self a S⟩
      intro x hx y hy ne
      change x ∈ insert a S at hx
      change y ∈ insert a S at hy
      rcases Finset.mem_insert.mp hx with xeq | hx <;> rcases Finset.mem_insert.mp hy with yeq | hy
      · exact (ne (xeq.trans yeq.symm)).elim
      · subst x
        exact fun hyc => avoid y hy (symm y (sub hy) a aU hyc)
      · subst y
        exact avoid x hx
      · exact pair hx hy ne
    · rintro ⟨S,a⟩ hS ⟨T,b⟩ hT eq
      have ab : a = b := congrArg (fun x : Sigma (fun _ : Finset α => α) => x.2) eq
      subst b
      have fresh (P : Finset α) (hP : (⟨P,a⟩ : Sigma (fun _ : Finset α => α)) ∈ A) : a ∉ P := by
        have ha := Finset.mem_sdiff.mp (Finset.mem_sigma.mp hP).2
        exact fun h => ha.2 (Finset.mem_biUnion.mpr ⟨a,h,self a ha.1⟩)
      have same := congrArg (fun x : Sigma (fun _ : Finset α => α) => x.1.erase a) eq
      have same' : (insert a S).erase a = (insert a T).erase a := same
      rw [Finset.erase_insert (fresh S hS),Finset.erase_insert (fresh T hT)] at same'
      cases same'
      rfl
  exact l.trans (i.trans_eq r)

theorem matching_greedy (U : Finset α) (conflicts : α → Finset α)
    (self : ∀ a ∈ U, a ∈ conflicts a)
    (symm : ∀ a ∈ U, ∀ b ∈ U, a ∈ conflicts b → b ∈ conflicts a)
    (c m : ℕ) (bound : ∀ a ∈ U, (conflicts a).card ≤ c) :
    (U.card - m*c)^m ≤ (matchings U conflicts m).card*m.factorial := by
  have aux (k : ℕ) (hk : k ≤ m) :
      (U.card-m*c)^k ≤ (matchings U conflicts k).card*k.factorial := by
    induction k with
    | zero => simp [matchings, Finset.powersetCard_zero, Finset.filter_singleton, Set.Pairwise]
    | succ k ih =>
      have room := Nat.sub_le_sub_left (Nat.mul_le_mul_right c (show k ≤ m by omega)) U.card
      have h := matching_step U conflicts self symm c k bound
      have h' := Nat.mul_le_mul_left (matchings U conflicts k).card room
      have prev := Nat.mul_le_mul_right (U.card-m*c) (ih (by omega))
      rw [pow_succ,Nat.factorial_succ]
      calc
        _ ≤ _ := prev
        _ = ((matchings U conflicts k).card*(U.card-m*c))*k.factorial := by ac_rfl
        _ ≤ ((matchings U conflicts (k+1)).card*(k+1))*k.factorial :=
          Nat.mul_le_mul_right _ (h'.trans h)
        _ = _ := by ac_rfl
  exact aux m le_rfl

end FiniteMatching
