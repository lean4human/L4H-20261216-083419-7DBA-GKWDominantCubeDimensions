import PackingAsymptotic
import MatchingsToPartitions

namespace CoordinatePacking

open Set Filter Topology
open scoped Classical

theorem near_perfect_count {q r : ℕ} (hq : 2 ≤ q) (hr : 0 < r) (δ : ℝ)
    (δ0 : 0 < δ) (δ1 : δ < 1) :
    ∀ᶠ d : ℕ in atTop,
      Real.exp ((1-δ)*(q:ℝ)^d/(q:ℝ)^r*Real.log (d.choose r)) ≤
        ((CoordinateCube.disjointFaces q d r).ncard:ℝ) := by
  obtain ⟨t,ht,hη⟩ := coverage_fraction (q := q) (r := r) hq (η := 1-δ/2) (by linarith)
  let c : ℝ := 1-(1-((q:ℝ)^(2*r))⁻¹)^t
  let L (d : ℕ) : ℝ := ((d/t).choose r : ℝ)/(2:ℝ)^(q^(3*r):ℕ)
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  have ct : (1-δ)*(r:ℝ) < c*(r:ℝ) :=
    mul_lt_mul_of_pos_right ((show 1-δ < 1-δ/2 by linarith).trans hη) rp
  have hlim : Tendsto (fun d : ℕ => c*(Real.log (L d)/Real.log d) -
        (1-δ)*(Real.log (d.choose r)/Real.log d)) atTop (𝓝 (c*(r:ℝ)-(1-δ)*(r:ℝ))) :=
    ((block_log_scale (q := q) (r := r) ht).const_mul c).sub
      ((CoordinateCube.choose_log (r := r)).const_mul (1-δ))
  have top := Nat.tendsto_div_const_atTop (Nat.ne_of_gt ht)
  filter_upwards [tendsto_atTop.mp top (3*r),eventually_ge_atTop (2:ℕ),
    hlim.eventually_const_lt (sub_pos.mpr ct)] with d hk hd hpos
  obtain ⟨m,S,hm,hp,hb⟩ := uniform_pack_fiber hq hr ht hk
  have pos : 0 < (L d) := by
    have h : (0:ℝ) < (d/t).choose r := by exact_mod_cast (Nat.choose_pos (show r ≤ d/t by omega))
    unfold L
    positivity
  have logp : 0 < Real.log (d:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have hlog : (1-δ)*Real.log (d.choose r) ≤ c*Real.log (L d) := by
    have eq : c*(Real.log (L d)/Real.log d) - (1-δ)*(Real.log (d.choose r)/Real.log d) =
        (c*Real.log (L d)-(1-δ)*Real.log (d.choose r))/Real.log d := by ring
    rw [eq] at hpos
    have h := (lt_div_iff₀ logp).mp hpos
    linarith only [h]
  have hcount : ((packFiber (r := r) (m := m) S).ncard:ℝ) ≤
        (CoordinateCube.disjointFaces q d r).ncard := by
    exact_mod_cast Set.ncard_le_ncard (show packFiber (r := r) (m := m) S ⊆
      CoordinateCube.disjointFaces q d r from fun _ h => ⟨h.1.2.1,h.1.1⟩)
  have mval : (m:ℝ) = c*(q:ℝ)^d/(q:ℝ)^r := (eq_div_iff (pow_pos qp r).ne').mpr hm
  refine (Real.exp_le_exp.mpr ?_).trans ((Real.exp_log (pow_pos pos m)).le.trans (hb.trans hcount))
  rw [Real.log_pow,mval]
  calc
    _ = ((q:ℝ)^d/(q:ℝ)^r)*((1-δ)*Real.log (d.choose r)) := by ring
    _ ≤ ((q:ℝ)^d/(q:ℝ)^r)*(c*Real.log (L d)) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by ring

theorem mixed_lower {q r : ℕ} (hq : 2 ≤ q) (hr : 0 < r) :
    CoordinateCube.MixedLower q r :=
  CoordinateCube.mixed_of_near_perfect_count hq hr (fun δ hδ hδ' => near_perfect_count hq hr δ hδ hδ')

end CoordinatePacking
