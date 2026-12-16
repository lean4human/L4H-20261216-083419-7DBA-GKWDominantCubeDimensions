import LayerAsymptotic

namespace CoordinateCube

open Set Filter Topology
open scoped Classical

theorem f_mono {q d : ℕ} {E D : Set ℕ} (h : E ⊆ D) :
    gkwF q d E ≤ gkwF q d D := by
  unfold gkwF
  exact_mod_cast Set.ncard_le_ncard (show gkwPartitions q d E univ ⊆ gkwPartitions q d D univ from by
    intro P hp
    refine ⟨?_,hp.2⟩
    intro B hb
    obtain ⟨r,hr,bc⟩ := hp.1 B hb
    exact ⟨r,h hr,bc⟩)

theorem inv_log_zero : Tendsto (fun d : ℕ => (Real.log (d:ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp growing_log

theorem scale_diverges {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (fun d : ℕ => (q:ℝ)^d*Real.log d) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ growing_log
  filter_upwards [Filter.eventually_ge_atTop (1:ℕ)] with d hd
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  exact (le_mul_of_one_le_left (Real.log_nonneg d1) (one_le_pow₀ q1))

theorem leading_of_lower {q : ℕ} (hq : 2 ≤ q) (D : Set ℕ) {β : ℝ}
    (maxScore : ∀ r ∈ D, score q r ≤ β)
    (lower : ∀ t < β, ∀ᶠ d : ℕ in atTop, 0 < gkwF q d D ∧
      t*((q:ℝ)^d*Real.log d) ≤ Real.log (gkwF q d D)) :
    Tendsto (fun d : ℕ => Real.log (gkwF q d D) / ((q:ℝ)^d*Real.log d)) atTop (𝓝 β) := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    let s := (t+β)/2
    have ts : t < s := by dsimp [s]; linarith
    have sβ : s < β := by dsimp [s]; linarith
    filter_upwards [lower s sβ,tendsto_atTop.mp (scale_diverges hq) 1] with d ld dp
    have dp' : 0 < (q:ℝ)^d*Real.log d := zero_lt_one.trans_le dp
    exact ts.trans_le ((le_div_iff₀ dp').mpr ld.2)
  · intro t ht
    have lim := inv_log_zero.const_mul (1+Real.log 2)
    rw [mul_zero] at lim
    filter_upwards [lower (β-1) (by linarith),Filter.eventually_ge_atTop (2:ℕ),
      lim.eventually_lt_const (show 0 < t-β by linarith)] with d ld hd lt
    let N := (q:ℝ)^d
    let ℓ := Real.log (d:ℝ)
    have Np : 0 < N := by unfold N; positivity
    have ℓp : 0 < ℓ := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
    have u := (Real.log_le_iff_le_exp ld.1).mpr (upper_of_scores hq (by omega : 1 ≤ d) maxScore)
    have rat : Real.log (gkwF q d D)/(N*ℓ) ≤ β+(1+Real.log 2)*ℓ⁻¹ := by
      apply (div_le_iff₀ (mul_pos Np ℓp)).mpr
      refine u.trans_eq ?_
      change β*N*ℓ+(1+Real.log 2)*N = _
      field_simp
    exact rat.trans_lt (by change β+(1+Real.log 2)*(Real.log (d:ℝ))⁻¹ < t; linarith)

theorem pure_limit_of_mixed {q r : ℕ} (hq : 2 ≤ q) (hr : 0 < r)
    (mixed : ∀ t < score q r, ∀ᶠ k : ℕ in atTop, 0 < gkwF q k {0,r} ∧
      t*((q:ℝ)^k*Real.log k) ≤ Real.log (gkwF q k {0,r})) :
    Tendsto (fun d : ℕ => Real.log (gkwF q d {r}) / ((q:ℝ)^d*Real.log d))
      atTop (𝓝 (score q r)) := by
  apply leading_of_lower hq {r} ?_ (pure_lower_of_mixed hq hr mixed)
  intro j hj
  have h : j = r := hj
  rw [h]

end CoordinateCube
