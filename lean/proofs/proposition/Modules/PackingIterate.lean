import PackingBlock

namespace CoordinatePacking

open Set Finset
open scoped Classical BigOperators

theorem power_fiber {q k r a : ℕ} {V : Set (Point q k)} {L : ℝ}
    (hq : 2 ≤ q) (hr : 0 < r) (L0 : 0 ≤ L)
    (ha : V.ncard + a*q^r = q^k)
    (hp : 0 < (packFiber (r := r) (m := a) V).ncard)
    (hb : L^a ≤ (packFiber (r := r) (m := a) V).ncard) :
    ∀ t : ℕ, ∃ m : ℕ, ∃ U : Set (Point q (t*k)),
      U.ncard = V.ncard^t ∧ U.ncard+m*q^r = q^(t*k) ∧
      0 < (packFiber (r := r) (m := m) U).ncard ∧
      L^m ≤ (packFiber (r := r) (m := m) U).ncard := by
  intro t
  induction t with
  | zero =>
    rw [zero_mul]
    refine ⟨0,univ,by simp [Point,GKWPoint],by simp [Point,GKWPoint],?_,?_⟩
    · exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨∅,by simp [packFiber,exactMatch,uncovered]⟩
    · rw [pow_zero]
      exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr
        (show (packFiber (q := q) (d := 0) (r := r) (m := 0) univ).Nonempty from
          ⟨∅,by simp [packFiber,exactMatch,uncovered]⟩)
  | succ t ih =>
    obtain ⟨m,U,sz,eq,up,ub⟩ := ih
    rw [Nat.succ_mul]
    let n := m*q^k+a*U.ncard
    have c := construct_count hq hr eq ha
    refine ⟨n,appendSet U V,?_,?_,?_,?_⟩
    · rw [append_set_size,sz,pow_succ]
    · rw [append_set_size,pow_add]
      calc
        _ = U.ncard*(V.ncard+a*q^r)+(m*q^r)*q^k := by dsimp [n]; ring
        _ = _ := by rw [ha,← add_mul,eq]
    · exact (Nat.mul_pos (pow_pos up _) (pow_pos hp _)).trans_le c
    · have cast :
          ((packFiber (r := r) (m := m) U).ncard:ℝ)^(q^k) *
          ((packFiber (r := r) (m := a) V).ncard:ℝ)^U.ncard ≤
          ((packFiber (r := r) (m := n) (appendSet U V)).ncard:ℝ) := by exact_mod_cast c
      unfold n
      rw [pow_add,pow_mul,pow_mul]
      exact (mul_le_mul (pow_le_pow_left₀ (pow_nonneg L0 _) ub _) (pow_le_pow_left₀
        (pow_nonneg L0 _) hb _) (pow_nonneg (pow_nonneg L0 _) _) (by positivity)).trans cast

theorem extend_fiber {q k r m l : ℕ} {U : Set (Point q k)} {L : ℝ}
    (hq : 2 ≤ q) (hr : 0 < r) (L0 : 0 ≤ L)
    (eq : U.ncard+m*q^r = q^k)
    (up : 0 < (packFiber (r := r) (m := m) U).ncard)
    (ub : L^m ≤ (packFiber (r := r) (m := m) U).ncard) :
    ∃ S : Set (Point q (k+l)),
      S.ncard = U.ncard*q^l ∧
      0 < (packFiber (r := r) (m := m*q^l) S).ncard ∧
      L^(m*q^l) ≤ (packFiber (r := r) (m := m*q^l) S).ncard := by
  let V : Set (Point q l) := univ
  have vp : 0 < (packFiber (r := r) (m := 0) V).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨∅,by simp [V,packFiber,exactMatch,uncovered]⟩
  have hv : V.ncard = q^l := by simp [V,Point,GKWPoint,Nat.card_eq_fintype_card]
  have c := construct_count (T := V) hq hr eq
    (show V.ncard+0*q^r=q^l by simpa using hv)
  rw [zero_mul,add_zero] at c
  have c' : (packFiber (r := r) (m := m) U).ncard^(q^l) ≤
      (packFiber (r := r) (m := m*q^l) (appendSet U V)).ncard := by
    exact (le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ vp)).trans c
  refine ⟨appendSet U V,by rw [append_set_size,hv],(pow_pos up _).trans_le c',?_⟩
  rw [pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg L0 _) ub _).trans (by exact_mod_cast c')

end CoordinatePacking
