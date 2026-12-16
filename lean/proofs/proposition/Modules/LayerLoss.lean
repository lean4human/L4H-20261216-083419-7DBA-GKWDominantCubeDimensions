import Mean
import DominantUpper

namespace CoordinateCube

open Set Finset CubeLayers
open scoped Classical BigOperators

theorem layer_loss {q k r : ℕ} (hq : 2 ≤ q) (D : Set ℕ)
    (A : CubeLayers.Family q k) (nonempty : A.Nonempty)
    (valid : A ⊆ gkwPartitions q k (insert 0 D) univ) (extra : r ∈ D) :
    0 < gkwF q (k+r) D ∧
      (q:ℝ)^r*Real.log (A.ncard:ℝ)-Real.log 2*(q:ℝ)^(k+r) ≤
        Real.log (gkwF q (k+r) D) := by
  let power : ℕ := q^r
  let base : ℝ := (2:ℝ)^(q^k:ℕ)
  have pp : 0 < power := Nat.pow_pos (by omega)
  have bpos : 0 < base := by unfold base; positivity
  have Apos : 0 < (A.ncard:ℝ) :=
    by exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr nonempty
  let K : ℝ := ({S : Set (Point q k) | 0 < a A S}.ncard:ℝ)
  have Kpos : 0 < K := by
    have h := exists_positive_fiber nonempty
    obtain ⟨S,hS⟩ := h
    unfold K
    exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr
      (show ({S : Set (Point q k) | 0 < a A S}).Nonempty from ⟨S,(Finset.mem_filter.mp hS).2⟩)
  have Kmax : K ≤ base := by
    have le := Set.ncard_le_ncard
      (Set.subset_univ {S : Set (Point q k) | 0 < a A S})
    rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_set] at le
    have eq : Fintype.card (Point q k) = q^k := by simp [Point,GKWPoint]
    rw [eq] at le
    unfold base K
    exact_mod_cast le
  have l := weight_bound A nonempty power pp
  have g := glue_count (q := q) (r := r) (by omega : 0 < q) A valid
  rw [Set.insert_eq_of_mem extra] at g
  have lower : (A.ncard:ℝ)^power/base^power ≤ gkwF q (k+r) D := by
    have hden : K^(power-1) ≤ base^power := by
      have h := pow_le_pow_left₀ Kpos.le Kmax (power-1)
      refine h.trans (pow_le_pow_right₀ ?_ (Nat.sub_le _ _))
      unfold base
      exact one_le_pow₀ (by norm_num)
    refine (div_le_div_of_nonneg_left (by positivity) (pow_pos Kpos _) hden).trans ?_
    exact l.trans g
  have p : 0 < (A.ncard:ℝ)^power/base^power := by positivity
  refine ⟨p.trans_le lower,?_⟩
  have lg := Real.log_le_log p lower
  rw [Real.log_div (pow_pos Apos _).ne' (pow_pos bpos _).ne',Real.log_pow,Real.log_pow] at lg
  have id : (power:ℝ)*Real.log base = Real.log 2*(q:ℝ)^(k+r) := by
    unfold power base
    rw [Real.log_pow,Nat.cast_pow,Nat.cast_pow,pow_add]
    ring
  rw [id] at lg
  simpa only [power,Nat.cast_pow] using lg

end CoordinateCube
