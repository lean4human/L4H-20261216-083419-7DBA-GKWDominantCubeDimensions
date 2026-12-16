import PairDegree
import LayerAsymptotic

namespace CoordinateCube

open Filter Topology
open scoped Classical

theorem choose_log {r : ℕ} :
    Tendsto (fun d : ℕ => Real.log (d.choose r) / Real.log (d:ℝ)) atTop (𝓝 (r:ℝ)) := by
  have shift := shifted_log_ratio r
  apply (tendsto_add_atTop_iff_nat r).mp
  have gs : Tendsto (fun k : ℕ => Real.log ((k+r:ℕ):ℝ)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [tendsto_atTop.mp growing_log b,Filter.eventually_ge_atTop (1:ℕ)] with k h hk
    exact h.trans (Real.log_le_log (show (0:ℝ) < k by exact_mod_cast (show 0 < k by omega))
      (by exact_mod_cast Nat.le_add_right k r))
  have inv : Tendsto (fun k : ℕ => (Real.log ((k+r:ℕ):ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp gs
  have h := ((shift.const_mul (r:ℝ)).sub (inv.const_mul (Real.log (r.factorial:ℝ))))
  simp only [mul_one,mul_zero,sub_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · filter_upwards [Filter.eventually_ge_atTop (2:ℕ)] with k hk
    have k1 : (1:ℝ) < ((k+r:ℕ):ℝ) := by exact_mod_cast (show 1<k+r by omega)
    have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
    have lp := Real.log_pos k1
    have ep : (0:ℝ) < (k+r).choose r := by exact_mod_cast Nat.choose_pos (Nat.le_add_left r k)
    have fp : (0:ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
    have n := Nat.pow_sub_le_descFactorial (k+r) r
    rw [Nat.descFactorial_eq_factorial_mul_choose,show k+r+1-r = k+1 by omega] at n
    have a : (k:ℝ)^r ≤ r.factorial*((k+r).choose r:ℝ) := by
      have cast : ((k:ℝ)+1)^r ≤ r.factorial*((k+r).choose r:ℝ) := by exact_mod_cast n
      exact (pow_le_pow_left₀ kp.le (by linarith : (k:ℝ) ≤ k+1) r).trans cast
    have bd := Real.log_le_log (pow_pos kp r) a
    rw [Real.log_pow,Real.log_mul fp.ne' ep.ne'] at bd
    apply (le_div_iff₀ lp).mpr
    calc
      ((r:ℝ)*(Real.log (k:ℝ)/Real.log ((k+r:ℕ):ℝ))-
        Real.log (r.factorial:ℝ)*(Real.log ((k+r:ℕ):ℝ))⁻¹)*Real.log ((k+r:ℕ):ℝ) =
          (r:ℝ)*Real.log (k:ℝ)-Real.log (r.factorial:ℝ) := by field_simp
      _ ≤ _ := by linarith
  · filter_upwards [Filter.eventually_ge_atTop (2:ℕ)] with k hk
    have lp : 0 < Real.log ((k+r:ℕ):ℝ) := Real.log_pos (by exact_mod_cast (show 1<k+r by omega))
    have ep : (0:ℝ) < (k+r).choose r := by exact_mod_cast Nat.choose_pos (Nat.le_add_left r k)
    have le : ((k+r).choose r:ℝ) ≤ (((k+r:ℕ):ℝ))^r := by exact_mod_cast Nat.choose_le_pow (k+r) r
    have ll := Real.log_le_log ep le
    rw [Real.log_pow] at ll
    exact (div_le_iff₀ lp).mpr ll

end CoordinateCube
