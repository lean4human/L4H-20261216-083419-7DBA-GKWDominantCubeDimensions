import WeightedCodes

namespace CoordinateCube

open Set Finset Filter Topology
open scoped Classical BigOperators

noncomputable def score (q r : ℕ) : ℝ := (r:ℝ)/(q:ℝ)^r

theorem score_zero {q : ℕ} (hq : 2 ≤ q) : Tendsto (score q) atTop (𝓝 0) := by
  have hq' : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hp := Real.log_pos hq'
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (Real.log (q:ℝ)) hp).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ht.congr' (Eventually.of_forall fun r => ?_)
  change (r:ℝ)^(1:ℝ)*Real.exp (-Real.log (q:ℝ)*(r:ℝ)) = score q r
  rw [Real.rpow_one,show -Real.log (q:ℝ)*(r:ℝ) = -((r:ℝ)*Real.log (q:ℝ)) by ring,
    Real.exp_neg,Real.exp_nat_mul,Real.exp_log (lt_trans zero_lt_one hq')]
  rfl

theorem score_gap {q : ℕ} (hq : 2 ≤ q) {D : Set ℕ} (nonzero : ∃ r ∈ D, 0 < r) :
    ∃ β κ : ℝ, 0 < β ∧ 0 < κ ∧
      (∃ r ∈ D, score q r = β) ∧
      (∀ r ∈ D, score q r ≤ β) ∧
      (∀ r ∈ D, score q r ≠ β → score q r ≤ β-κ) := by
  obtain ⟨r₀,hr₀,pos⟩ := nonzero
  let b := score q r₀
  have bp : 0 < b := by unfold b score; positivity
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((score_zero hq).eventually_lt_const (show 0 < b/2 by positivity))
  have r_mem : r₀ < m := by
    by_contra hn
    have h := hm r₀ (by omega)
    change b < b/2 at h
    linarith
  let U := (Finset.range m).filter (· ∈ D)
  have hrU : r₀ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r_mem,hr₀⟩
  obtain ⟨s,hs,top⟩ := Finset.exists_max_image U (score q) ⟨r₀,hrU⟩
  let β := score q s
  have bβ : b ≤ β := top _ hrU
  have βp := bp.trans_le bβ
  let V := U.filter (fun r => score q r ≠ β)
  have gap : ∃ k : ℝ, 0 < k ∧ ∀ r ∈ U, score q r ≠ β → score q r ≤ β-k := by
    by_cases e : V.Nonempty
    · obtain ⟨j,hj,jtop⟩ := Finset.exists_max_image V (score q) e
      obtain ⟨ju,jne⟩ := Finset.mem_filter.mp hj
      have lt : score q j < β := (top _ ju).lt_of_ne jne
      refine ⟨β-score q j,sub_pos.mpr lt,fun r hr hn => ?_⟩
      have le := jtop r (Finset.mem_filter.mpr ⟨hr,hn⟩)
      linarith
    · exact ⟨β,βp,fun r hr hn => (e ⟨r,Finset.mem_filter.mpr ⟨hr,hn⟩⟩).elim⟩
  obtain ⟨k,kp,hk⟩ := gap
  let κ := min k (b/2)
  refine ⟨β,κ,βp,by unfold κ; positivity,⟨s,(Finset.mem_filter.mp hs).2,rfl⟩,?_,?_⟩
  · intro r hr
    by_cases hrm : r < m
    · exact top _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrm,hr⟩)
    · exact (hm _ (by omega)).le.trans (by linarith)
  · intro r hr hn
    by_cases hrm : r < m
    · exact (hk _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrm,hr⟩) hn).trans
        (sub_le_sub_left (min_le_left _ _) _)
    · have h := hm r (by omega)
      have hκ : κ ≤ b/2 := min_le_right _ _
      linarith

end CoordinateCube
