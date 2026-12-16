import PackingIterate

namespace CoordinatePacking

open Set Finset Filter Topology
open scoped Classical BigOperators

theorem uniform_pack_fiber {q r t d : ℕ} (hq : 2 ≤ q) (hr : 0 < r) (ht : 0 < t)
    (hk : 3*r ≤ d/t) :
    let k := d/t
    let L := (k.choose r:ℝ)/(2:ℝ)^(q^(3*r):ℕ)
    let ρ : ℝ := 1-((q:ℝ)^(2*r))⁻¹
    ∃ m : ℕ, ∃ U : Set (Point q d),
      (m:ℝ)*(q:ℝ)^r = (1-ρ^t)*(q:ℝ)^d ∧
      0 < (packFiber (r := r) (m := m) U).ncard ∧
      L^m ≤ (packFiber (r := r) (m := m) U).ncard := by
  let k := d/t
  let a := q^(k-3*r)
  let L := (k.choose r:ℝ)/(2:ℝ)^(q^(3*r):ℕ)
  let ρ : ℝ := 1-((q:ℝ)^(2*r))⁻¹
  have L0 : 0 ≤ L := by positivity
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨V,va,vp,vb⟩ := block_fiber (k := k) hq hr hk
  have size : (V.ncard:ℝ) = ρ*(q:ℝ)^k := by
    have aux : a*q^r*q^(2*r) = q^k := by
      unfold a
      rw [← pow_add,← pow_add]
      congr 1
      change d/t-3*r+r+2*r = d/t
      omega
    have auxr : (a:ℝ)*(q:ℝ)^r*(q:ℝ)^(2*r) = (q:ℝ)^k := by exact_mod_cast aux
    have vr : (V.ncard:ℝ)+(a:ℝ)*(q:ℝ)^r = (q:ℝ)^k := by exact_mod_cast va
    have pos : 0 < (q:ℝ)^(2*r) := pow_pos qp _
    have e := (eq_div_iff pos.ne').mpr auxr
    unfold ρ
    rw [sub_mul,one_mul,inv_mul_eq_div,← e]
    linarith only [vr]
  obtain ⟨m,U,sz,eq,up,ub⟩ := power_fiber hq hr L0 va vp vb t
  let l := d-t*k
  have td : t*k+l = d := by
    unfold l k
    have le : t*(d/t) ≤ d := Nat.mul_div_le _ _
    omega
  obtain ⟨S,_,sp,sb⟩ := extend_fiber (l := l) hq hr L0 eq up ub
  have eqr : (U.ncard:ℝ)+(m:ℝ)*(q:ℝ)^r = (q:ℝ)^(t*k) := by exact_mod_cast eq
  have szr : (U.ncard:ℝ) = (V.ncard:ℝ)^t := by exact_mod_cast sz
  rw [size,mul_pow,← pow_mul,mul_comm k t] at szr
  have e : (m:ℝ)*(q:ℝ)^r = (1-ρ^t)*(q:ℝ)^(t*k) := by
    rw [sub_mul,one_mul,← szr]
    linarith only [eqr]
  have cover : ((m*q^l:ℕ):ℝ)*(q:ℝ)^r = (1-ρ^t)*(q:ℝ)^(t*k+l) := by
    push_cast
    rw [mul_right_comm,e,pow_add,mul_assoc]
  let m' := m*q^l
  let S' : Set (Point q d) := td ▸ S
  have count_eq : (packFiber (r := r) (m := m') S').ncard =
      (packFiber (r := r) (m := m') S).ncard := by
    unfold S'
    generalize t*k+l = dim at S td ⊢
    subst dim
    rfl
  refine ⟨m',S',?_,?_,?_⟩
  · simpa only [m',td] using cover
  · rwa [count_eq]
  · change L^m' ≤ _
    rwa [count_eq]

theorem coverage_fraction {q r : ℕ} (hq : 2 ≤ q) {η : ℝ} (hη : η < 1) :
    ∃ t : ℕ, 0 < t ∧ η < 1-(1-((q:ℝ)^(2*r))⁻¹)^t := by
  let ρ : ℝ := 1-((q:ℝ)^(2*r))⁻¹
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have bound : 0 < ((q:ℝ)^(2*r))⁻¹ ∧ ((q:ℝ)^(2*r))⁻¹ ≤ 1 :=
    ⟨inv_pos.mpr (pow_pos (zero_lt_one.trans_le q1) _),inv_le_one_of_one_le₀ (one_le_pow₀ q1)⟩
  have ρ0 : 0 ≤ ρ := sub_nonneg.mpr bound.2
  have ρ1 : ρ < 1 := sub_lt_self _ bound.1
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one ρ0 ρ1).eventually_lt_const (show 0 < 1-η by linarith)
  obtain ⟨t,tpos,ht⟩ := (Filter.eventually_ge_atTop (1:ℕ)).and h |>.exists
  exact ⟨t,by omega, by change ρ^t < 1-η at ht; linarith⟩

end CoordinatePacking
