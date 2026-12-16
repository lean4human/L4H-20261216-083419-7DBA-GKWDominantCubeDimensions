import DominantLimits

namespace CoordinateCube

open Set Filter Topology
open scoped Classical

theorem concentration_of_lower {q : ℕ} (hq : 2 ≤ q) (D : Set ℕ) {β κ : ℝ} (κp : 0 < κ)
    (maxScore : ∀ r ∈ D, score q r ≤ β)
    (gap : ∀ r ∈ D, score q r ≠ β → score q r ≤ β-κ)
    (lower : ∀ t < β, ∀ᶠ d : ℕ in atTop, 0 < gkwF q d D ∧
      t*((q:ℝ)^d*Real.log d) ≤ Real.log (gkwF q d D))
    (ε : ℝ) (εp : 0 < ε) :
    Tendsto (fun d : ℕ => gkwProb (d := d) (q := q) D
      (fun P => (1-ε)*(q:ℝ)^d < (gkwCovered P {r ∈ D | score q r = β}:ℝ)))
      atTop (𝓝 1) := by
  let I := {r ∈ D | score q r = β}
  let c := κ*ε/3
  have cp : 0 < c := by unfold c; positivity
  let t := β-c
  have tb : t < β := by dsimp [t]; linarith
  have lim : Tendsto (fun d : ℕ => Real.exp (-c*((q:ℝ)^d*Real.log d))) atTop (𝓝 0) := by
    have h := Tendsto.const_mul_atTop cp (scale_diverges hq)
    have H := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)
    refine H.congr' (Eventually.of_forall fun d => ?_)
    change Real.exp (-(c*((q:ℝ)^d*Real.log d))) = _
    simp only [Function.comp_apply, neg_mul]
  let proposition (d : ℕ) (P : Parts q d) := (1-ε)*(q:ℝ)^d < (gkwCovered P I:ℝ)
  have exceptional : Tendsto (fun d : ℕ => 1-gkwProb (d := d) (q := q) D (proposition d))
      atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ lim
    · filter_upwards [lower t tb] with d lo
      let P := gkwPartitions q d D (univ : Set (Point q d))
      let S := {Q ∈ P | proposition d Q}
      have sub : S ⊆ P := fun _ h => h.1
      have b : (S.ncard:ℝ) ≤ (P.ncard:ℝ) := by exact_mod_cast Set.ncard_le_ncard sub
      change 0 ≤ 1-(S.ncard:ℝ)/gkwF q d D
      refine sub_nonneg.mpr ((div_le_iff₀ lo.1).mpr ?_)
      rw [one_mul]
      exact b
    · have small := inv_log_zero.const_mul (1+Real.log 2)
      rw [mul_zero] at small
      filter_upwards [lower t tb,small.eventually_lt_const cp,Filter.eventually_ge_atTop (2:ℕ)] with d lo err hd
      let P := gkwPartitions q d D (univ : Set (Point q d))
      let S := {R ∈ P | proposition d R}
      let f := gkwF q d D
      let N := (q:ℝ)^d
      let ℓ := Real.log (d:ℝ)
      have N0 : 0 ≤ N := by unfold N; positivity
      have ℓp : 0 < ℓ := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
      have e : (P \ S) = {R ∈ P | (gkwCovered R I:ℝ) ≤ (1-ε)*N} := by
        ext R
        change (R ∈ P ∧ ¬ (R ∈ P ∧ proposition d R)) ↔ _
        by_cases h : R ∈ P <;> simp [h,proposition,N,not_lt]
      have partitionCount : (P.ncard:ℝ)-(S.ncard:ℝ) = ((P \ S).ncard:ℝ) := by
        rw [Set.ncard_sdiff (show S ⊆ P from fun _ h => h.1),Nat.cast_sub (Set.ncard_le_ncard fun _ (h : _ ∈ S) => h.1)]
      change 1-(S.ncard:ℝ)/f ≤ Real.exp (-c*(N*ℓ))
      rw [← div_self (show f ≠ 0 from lo.1.ne'),← sub_div]
      change ((P.ncard:ℝ)-(S.ncard:ℝ))/f ≤ _
      rw [partitionCount,e]
      apply (div_le_iff₀ lo.1).mpr
      have upper := gap_upper hq (show 1 ≤ d by omega) κp.le maxScore gap (ε := ε)
      have denom := (Real.le_log_iff_exp_le lo.1).mp lo.2
      have e1 : (1+Real.log 2) ≤ c*ℓ := by
        apply (div_le_iff₀ ℓp).mp
        simpa only [div_eq_mul_inv] using err.le
      calc
        _ ≤ Real.exp ((β-κ*ε)*N*ℓ+(1+Real.log 2)*N) := upper
        _ ≤ Real.exp (-c*(N*ℓ)+t*(N*ℓ)) := by
          apply Real.exp_le_exp.mpr
          have h := mul_le_mul_of_nonneg_right e1 N0
          have eq : κ*ε = 3*c := by unfold c; ring
          rw [eq]
          dsimp [t]
          have p := mul_nonneg cp.le (mul_nonneg N0 ℓp.le)
          linarith only [h,p]
        _ = Real.exp (-c*(N*ℓ))*Real.exp (t*(N*ℓ)) := Real.exp_add _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left denom (Real.exp_nonneg _)
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub exceptional
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun d => ?_)
  dsimp [proposition,I]
  ring

end CoordinateCube
