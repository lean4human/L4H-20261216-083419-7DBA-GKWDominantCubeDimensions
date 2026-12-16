import LayerLoss

namespace CoordinateCube

open Set Finset Filter Topology
open scoped Classical BigOperators

theorem growing_log : Tendsto (fun d : ℕ => Real.log (d:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem shifted_log_ratio (r : ℕ) :
    Tendsto (fun k : ℕ => Real.log (k:ℝ) / Real.log ((k+r:ℕ):ℝ)) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    let K : ℝ := Real.log ((r:ℝ)+1)
    have g := (tendsto_atTop.mp growing_log) ((|t| * K+1)/(1-t))
    filter_upwards [g,Filter.eventually_ge_atTop (2:ℕ)] with k hlarge hk
    have k1 : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    have lp : 0 < Real.log (k:ℝ) := Real.log_pos k1
    have k1' : (1:ℝ) < ((k+r:ℕ):ℝ) := by exact_mod_cast (show 1<k+r by omega)
    have lp' := Real.log_pos k1'
    have le₁ : Real.log (k:ℝ) ≤ Real.log ((k+r:ℕ):ℝ) :=
      Real.log_le_log (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) r])
    have le₂ : Real.log ((k+r:ℕ):ℝ) ≤ Real.log (k:ℝ)+K := by
      have h := Real.log_le_log (x := ((k+r:ℕ):ℝ)) (y := (k:ℝ)*((r:ℝ)+1))
        (by positivity) (by
          push_cast
          have nn := mul_nonneg (show 0 ≤ (k:ℝ)-1 by linarith) (Nat.cast_nonneg (α := ℝ) r)
          linarith only [nn])
      rwa [Real.log_mul (by positivity) (by positivity)] at h
    have hl := (div_le_iff₀ (sub_pos.mpr ht)).mp hlarge
    apply (lt_div_iff₀ lp').mpr
    by_cases ht0 : 0 ≤ t
    · have h := mul_le_mul_of_nonneg_left le₂ ht0
      rw [abs_of_nonneg ht0] at hl
      linarith only [h,hl]
    · exact (mul_neg_of_neg_of_pos (lt_of_not_ge ht0) lp').trans lp
  · intro t ht
    filter_upwards [Filter.eventually_ge_atTop (2:ℕ)] with k hk
    have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have logp : 0 < Real.log ((k+r:ℕ):ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < k+r by omega))
    have mono := Real.log_le_log kp (show (k:ℝ) ≤ ((k+r:ℕ):ℝ) by exact_mod_cast Nat.le_add_right k r)
    exact ((div_le_iff₀ logp).mpr (by simpa only [one_mul] using mono)).trans_lt ht

theorem pure_lower_of_mixed {q r : ℕ} (hq : 2 ≤ q) (hr : 0 < r)
    (mixed : ∀ t < score q r, ∀ᶠ k : ℕ in atTop, 0 < gkwF q k {0,r} ∧
      t*((q:ℝ)^k*Real.log k) ≤ Real.log (gkwF q k {0,r})) :
    ∀ t < score q r, ∀ᶠ d : ℕ in atTop, 0 < gkwF q d {r} ∧
      t*((q:ℝ)^d*Real.log d) ≤ Real.log (gkwF q d {r}) := by
  intro t ht
  let s := (t+score q r)/2
  have ts : t < s := by dsimp [s]; linarith
  have st : s < score q r := by dsimp [s]; linarith
  have shiftLog : Tendsto (fun k : ℕ => Real.log ((k+r:ℕ):ℝ)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [tendsto_atTop.mp growing_log b,Filter.eventually_ge_atTop (1:ℕ)] with k hb hk
    have kp : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
    exact hb.trans (Real.log_le_log kp (by exact_mod_cast Nat.le_add_right k r))
  have lim : Tendsto (fun k : ℕ => s*(Real.log (k:ℝ)/Real.log ((k+r:ℕ):ℝ)) -
      Real.log 2*(Real.log ((k+r:ℕ):ℝ))⁻¹) atTop (𝓝 s) := by
    have inv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa only [mul_one,mul_zero,sub_zero,Function.comp_apply] using
      (((shifted_log_ratio r).const_mul s).sub ((inv.comp shiftLog).const_mul (Real.log 2)))
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    ((mixed s st).and ((lim.eventually_const_lt ts).and (eventually_ge_atTop (2:ℕ))))
  apply eventually_atTop.mpr
  refine ⟨m+r,fun d hd => ?_⟩
  let k := d-r
  have kd : k+r = d := Nat.sub_add_cancel (by omega)
  have mk : m ≤ k := by dsimp [k]; omega
  obtain ⟨⟨pos,bound⟩,strict,hk⟩ := hm k mk
  let A := gkwPartitions q k {0,r} (Set.univ : Set (Point q k))
  have Ane : A.Nonempty := by
    have h : (0:ℝ) < (A.ncard:ℝ) := pos
    have nat : 0 < A.ncard := by exact_mod_cast h
    exact (Set.ncard_pos (Set.toFinite A)).mp nat
  have L := layer_loss (r := r) hq ({r}:Set ℕ) A Ane Set.Subset.rfl (by simp)
  rw [← kd]
  refine ⟨L.1,?_⟩
  have lp : 0 < Real.log ((k+r:ℕ):ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k+r by omega))
  have q0 : (0:ℝ) < q := by exact_mod_cast (show 0<q by omega)
  have qk : 0 < (q:ℝ)^(k+r) := pow_pos q0 _
  have rearrange : t*Real.log ((k+r:ℕ):ℝ) ≤ s*Real.log (k:ℝ)-Real.log 2 := by
    have e : t < (s*Real.log (k:ℝ)-Real.log 2)/Real.log ((k+r:ℕ):ℝ) := by
      refine strict.trans_le (le_of_eq ?_)
      rw [sub_div,div_eq_mul_inv (Real.log 2)]
      ring
    exact ((lt_div_iff₀ lp).mp e).le
  have b := mul_le_mul_of_nonneg_left bound (pow_nonneg q0.le r)
  change _ ≤ (q:ℝ)^r*Real.log (A.ncard:ℝ) at b
  have t' := mul_le_mul_of_nonneg_right rearrange qk.le
  have pw : (q:ℝ)^(k+r) = (q:ℝ)^k*(q:ℝ)^r := pow_add _ _ _
  rw [pw] at L t' ⊢
  linarith only [L.2,b,t']

end CoordinateCube
