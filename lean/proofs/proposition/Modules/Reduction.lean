import DominantConcentration

namespace CoordinateCube

open Filter Topology Set
open scoped Classical

def MixedLower (q r : ℕ) : Prop :=
  ∀ t < score q r, ∀ᶠ d : ℕ in atTop, 0 < gkwF q d {0,r} ∧
    t*((q:ℝ)^d*Real.log d) ≤ Real.log (gkwF q d {0,r})

theorem dominant_of_matching_count
    (mixed : ∀ q : ℕ, 2 ≤ q → ∀ r : ℕ, 0 < r → MixedLower q r)
    (q : ℕ) (hq : 2 ≤ q) (D : Set ℕ) (nonzero : ∃ r ∈ D, 0 < r) :
    ∃ β : ℝ, (∃ r ∈ D, score q r = β) ∧ (∀ r ∈ D, score q r ≤ β) ∧
      Tendsto (fun d : ℕ => Real.log (gkwF q d D) / ((q:ℝ)^d*Real.log d)) atTop (𝓝 β) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun d : ℕ => gkwProb (d := d) (q := q) D
        (fun P => (1-ε)*(q:ℝ)^d < (gkwCovered P {r ∈ D | score q r = β}:ℝ))) atTop (𝓝 1) := by
  obtain ⟨β,κ,βp,κp,⟨r,hr,rβ⟩,maxScore,gap⟩ := score_gap hq nonzero
  have rp : 0 < r := by
    by_contra h
    have rz : r = 0 := by omega
    rw [rz,score,Nat.cast_zero,zero_div] at rβ
    linarith
  have le : ({r}:Set ℕ) ⊆ D := Set.singleton_subset_iff.mpr hr
  have lower : ∀ t < β, ∀ᶠ d : ℕ in atTop, 0 < gkwF q d D ∧
      t*((q:ℝ)^d*Real.log d) ≤ Real.log (gkwF q d D) := by
    intro t h
    have s : t < score q r := rβ ▸ h
    filter_upwards [pure_lower_of_mixed hq rp (mixed q hq r rp) t s] with d b
    have m := f_mono (d := d) (q := q) le
    exact ⟨b.1.trans_le m,b.2.trans (Real.log_le_log b.1 m)⟩
  exact ⟨β,⟨r,hr,rβ⟩,maxScore,leading_of_lower hq D maxScore lower,
    concentration_of_lower hq D κp maxScore gap lower⟩

end CoordinateCube
