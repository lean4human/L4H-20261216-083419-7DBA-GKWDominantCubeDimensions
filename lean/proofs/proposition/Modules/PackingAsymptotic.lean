import PackingCoverage
import ChooseScales

namespace CoordinatePacking

open Set Filter Topology
open scoped Classical

theorem log_divisor_scale {t : ℕ} (ht : 0 < t) :
    Tendsto (fun d : ℕ => Real.log ((d/t:ℕ):ℝ)/Real.log (d:ℝ)) atTop (𝓝 1) := by
  let K := Real.log (2*(t:ℝ))
  have top := Nat.tendsto_div_const_atTop (Nat.ne_of_gt ht)
  have zero := CoordinateCube.growing_log.const_div_atTop K
  have low : Tendsto (fun d : ℕ => 1-K/Real.log (d:ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [tendsto_atTop.mp top 1, eventually_ge_atTop (2:ℕ)] with d hk hd
    let k := d/t
    have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have lc := Real.log_pos (by exact_mod_cast (show 1 < d by omega) : (1:ℝ) < d)
    have t0 : (0:ℝ) < t := by exact_mod_cast ht
    have dmax : (d:ℝ) ≤ (k:ℝ)*(2*(t:ℝ)) := by
      have hmod := Nat.mod_lt d ht
      have hm : d%t+t*k = d := Nat.mod_add_div d t
      have cast : (d:ℝ) ≤ (k:ℝ)*(t:ℝ)+(t:ℝ) := by exact_mod_cast (show d ≤ k*t+t by rw [mul_comm k t]; omega)
      have ineq := mul_le_mul_of_nonneg_right k1 t0.le
      linarith only [cast,ineq]
    have l := Real.log_le_log (by positivity : (0:ℝ) < d) dmax
    rw [Real.log_mul (by positivity : (k:ℝ) ≠ 0) (by positivity),show Real.log (2*(t:ℝ)) = K by rfl] at l
    apply (le_div_iff₀ lc).mpr
    calc
      (1-K/Real.log (d:ℝ))*Real.log (d:ℝ) = Real.log (d:ℝ)-K := by field_simp
      _ ≤ _ := by linarith only [l]
  · filter_upwards [tendsto_atTop.mp top 1, eventually_ge_atTop (2:ℕ)] with d hk hd
    apply (div_le_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < d by omega) : (1:ℝ) < d))).mpr
    rw [one_mul]
    exact Real.log_le_log (by exact_mod_cast (show 0<d/t by omega)) (by exact_mod_cast Nat.div_le_self d t)

theorem block_log_scale {q r t : ℕ} (ht : 0 < t) :
    Tendsto (fun d : ℕ => Real.log ((((d/t).choose r):ℝ)/(2:ℝ)^(q^(3*r):ℕ)) /
      Real.log (d:ℝ)) atTop (𝓝 (r:ℝ)) := by
  let K := Real.log ((2:ℝ)^(q^(3*r):ℕ))
  have top := Nat.tendsto_div_const_atTop (Nat.ne_of_gt ht)
  have a := (CoordinateCube.choose_log (r := r)).comp top
  have b := log_divisor_scale ht
  have c := CoordinateCube.growing_log.const_div_atTop K
  have lim := (a.mul b).sub c
  simp only [mul_one,sub_zero,Function.comp_apply] at lim
  apply lim.congr'
  filter_upwards [tendsto_atTop.mp top (max 2 r)] with d hd
  have kp := Real.log_pos (by exact_mod_cast (show 1 < d/t by omega) : (1:ℝ) < (d/t:ℕ))
  have cp : (0:ℝ) < (d/t).choose r := by exact_mod_cast (Nat.choose_pos (show r ≤ d/t by omega))
  rw [Real.log_div cp.ne' (by positivity),sub_div]
  change Real.log ((d/t).choose r:ℝ)/Real.log ((d/t:ℕ):ℝ) *
    (Real.log ((d/t:ℕ):ℝ)/Real.log (d:ℝ)) - K/Real.log (d:ℝ) = _
  rw [div_mul_div_cancel₀ kp.ne']

end CoordinatePacking
