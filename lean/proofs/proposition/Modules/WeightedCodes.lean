import AnchorCounts
import SingletonSupport

namespace CoordinateCube

open Set Finset
open scoped Classical BigOperators

variable {q d : ℕ}

theorem code_injective {D : Set ℕ} {A : Set (Point q d)} (hq : 2 ≤ q)
    (S : Set (Parts q d)) (sub : S ⊆ gkwPartitions q d D A) :
    Set.InjOn (fun P => (anchors P,records P)) S := by
  intro P hp Q hqP eq
  have a := congrArg Prod.fst eq
  have t := congrArg Prod.snd eq
  have p := recover hq (sub hp)
  have r := recover hq (sub hqP)
  rw [show anchors P = anchors Q from a,show records P = records Q from t] at p
  exact p.trans r.symm

theorem count_of_code {D : Set ℕ} {A : Set (Point q d)}
    (hq : 2 ≤ q) (hd : 1 ≤ d) (S : Set (Parts q d)) (M : ℝ)
    (sub : S ⊆ gkwPartitions q d D A)
    (few : ∀ P ∈ S, ((records P).card:ℝ) ≤ M) :
    (S.ncard:ℝ) ≤ Real.exp (M*Real.log d+(1+Real.log 2)*(q:ℝ)^d) := by
  let R := {R : Finset (Point q d × Fin d) | (R.card:ℝ) ≤ M}
  let F := (Set.toFinite R).toFinset
  let N : ℝ := (q:ℝ)^d
  let x : ℝ := (d:ℝ)⁻¹
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have xp : 0 < x := inv_pos.mpr dp
  have x1 : x ≤ 1 := inv_le_one_of_one_le₀ d1
  by_cases nonempty : S.Nonempty
  · obtain ⟨P,hP⟩ := nonempty
    have fne : F.Nonempty := ⟨records P,by simpa [F,R] using few P hP⟩
    have fcount := CubeLower.log_of_small_sets F fne x M xp x1
      (by intro T ht; simpa [F,R] using ht)
    have cube_card : Fintype.card (Point q d) = q^d := by simp [Point,GKWPoint]
    have code_card : (Fintype.card (Point q d × Fin d):ℝ) = N*(d:ℝ) := by
      rw [Fintype.card_prod,cube_card,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
    rw [code_card] at fcount
    unfold x at fcount
    rw [inv_inv,mul_assoc,mul_inv_cancel₀ dp.ne',mul_one] at fcount
    have FR : (F.card:ℝ) ≤ Real.exp (N+M*Real.log d) :=
      (Real.log_le_iff_le_exp (by exact_mod_cast Finset.card_pos.mpr fne)).mp fcount
    let U : Set (Finset (Point q d) × Finset (Point q d × Fin d)) := (Set.univ : Set _) ×ˢ R
    have count : S.ncard ≤ U.ncard :=
      Set.ncard_le_ncard_of_injOn (fun P => (anchors P,records P))
        (fun P hP => ⟨Set.mem_univ _,few P hP⟩) (code_injective hq S sub)
    have Ru : R.ncard = F.card := Set.ncard_eq_toFinset_card R
    have up : ((U.ncard:ℝ)) = (2:ℝ)^(q^d:ℕ)*F.card := by
      change (((Set.univ : Set (Finset (Point q d))) ×ˢ R).ncard:ℝ) = _
      rw [Set.ncard_prod,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_finset,cube_card,Ru]
      push_cast
      rfl
    have cast : (S.ncard:ℝ) ≤ (U.ncard:ℝ) := by exact_mod_cast count
    rw [up] at cast
    refine cast.trans ((mul_le_mul_of_nonneg_left FR (by positivity)).trans_eq ?_)
    rw [← Real.exp_log (show (0:ℝ)<(2:ℝ)^(q^d:ℕ) by positivity),Real.log_pow,← Real.exp_add]
    push_cast
    unfold N
    congr 1
    ring
  · rw [Set.not_nonempty_iff_eq_empty.mp nonempty,Set.ncard_empty,Nat.cast_zero]
    positivity

end CoordinateCube
