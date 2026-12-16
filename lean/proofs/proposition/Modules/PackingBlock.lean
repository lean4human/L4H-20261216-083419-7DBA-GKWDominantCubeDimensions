import PackingCompose

namespace CoordinatePacking

open Set Finset
open scoped Classical BigOperators

theorem greedy_count_pow {q k r m f : ℕ} (hq : 2 ≤ q)
    (hcount : (allFaces q k r).card = f*k.choose r)
    (hm : m*q^r+m ≤ f) :
    (k.choose r)^m ≤ (exactMatch q k r m).ncard := by
  by_cases mz : m = 0
  · subst m
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨∅,by simp [exactMatch]⟩
  have h := packing_greedy (q := q) (d := k) (r := r) (m := m) hq
  have room : m*k.choose r ≤ (allFaces q k r).card - m*(q^r*k.choose r) := by
    apply Nat.le_sub_of_add_le
    rw [hcount,← mul_assoc,← add_mul,add_comm m]
    exact Nat.mul_le_mul_right _ hm
  have lower := (Nat.pow_le_pow_left room m).trans h
  rw [mul_pow] at lower
  have fat := Nat.factorial_le_pow m
  have big := lower.trans (Nat.mul_le_mul_left _ fat)
  rw [mul_comm (m^m)] at big
  exact Nat.le_of_mul_le_mul_right big (by positivity)

theorem block_fiber {q k r : ℕ} (hq : 2 ≤ q) (hr : 0 < r) (hk : 3*r ≤ k) :
    let m := q^(k-3*r)
    ∃ S : Set (Point q k),
      S.ncard + m*q^r = q^k ∧
      0 < (packFiber (r := r) (m := m) S).ncard ∧
      ((k.choose r : ℝ)/(2:ℝ)^(q^(3*r):ℕ))^m ≤ (packFiber (r := r) (m := m) S).ncard := by
  let m := q^(k-3*r)
  let b := q^(k-r)
  have qr : 2 ≤ q^r := by
    have le := Nat.pow_le_pow_right (show 0 < q by omega) (show 1 ≤ r by omega)
    exact hq.trans (by simpa using le)
  have bm : b = m*(q^r*q^r) := by
    rw [← pow_add,← pow_add]
    change q^(k-r) = q^(k-3*r+(r+r))
    congr 1
    omega
  have mm : m*q^r+m ≤ b := by
    rw [bm,show m*q^r+m = m*(q^r+1) by ring]
    apply Nat.mul_le_mul_left
    have b := Nat.mul_le_mul_right (q^r) qr
    omega
  have idb : b*q^r = q^k := by
    rw [← pow_add]
    congr 1
    omega
  have fc := number_of_faces (d := k) (r := r) hq
  rw [Set.ncard_eq_toFinset_card] at fc
  change (allFaces q k r).card*q^r = _ at fc
  rw [← idb,mul_right_comm] at fc
  have ct := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q^r) fc
  have h := greedy_count_pow hq ct mm
  obtain ⟨S,large⟩ := large_pack_fiber q k r m
  have pos : 0 < (packFiber (r := r) (m := m) S).ncard := by
    have p : 0 < (k.choose r)^m := pow_pos (Nat.choose_pos (by omega)) _
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,mul_zero] at large
    exact (not_lt_of_ge (h.trans large)) p
  obtain ⟨P,hP⟩ := (Set.ncard_pos (Set.toFinite _)).mp pos
  refine ⟨S,?_,pos,?_⟩
  · have size := uncovered_size hP.1
    rwa [hP.2] at size
  · change ((k.choose r : ℝ)/(2:ℝ)^(q^(3*r):ℕ))^m ≤ _
    have pow : m*q^(3*r) = q^k := by
      rw [← pow_add]
      congr 1
      omega
    rw [div_pow]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [← pow_mul,mul_comm (q^(3*r)),pow]
    exact_mod_cast (h.trans (large.trans_eq (mul_comm _ _)))

end CoordinatePacking
