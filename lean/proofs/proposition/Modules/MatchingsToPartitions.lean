import ChooseScales
import Reduction

namespace CoordinateCube

open Set Filter Topology
open scoped Classical

def disjointFaces (q d r : ℕ) : Set (Parts q d) :=
  {M | M.Pairwise Disjoint ∧ ∀ B ∈ M, gkwCube B r}

theorem face_zero {q d : ℕ} (v : Point q d) : gkwCube ({v} : Set (Point q d)) 0 := by
  refine ⟨∅,v,rfl,?_⟩
  ext w
  simp [funext_iff]

def completeFaces {q d : ℕ} (M : Parts q d) : Parts q d :=
  M ∪ (fun v : Point q d => ({v} : Set (Point q d))) '' (⋃₀ M)ᶜ

theorem complete_faces_valid {q d r : ℕ} {M : Parts q d} (h : M ∈ disjointFaces q d r) :
    completeFaces M ∈ gkwPartitions q d {0,r} (univ : Set (Point q d)) := by
  refine ⟨?_,?_,?_⟩
  · rintro B (hB | ⟨v,_,rfl⟩)
    · exact ⟨r,by simp,h.2 B hB⟩
    · exact ⟨0,by simp,face_zero v⟩
  · intro B hb C hc ne
    rcases hb with hb | ⟨v,hv,rfl⟩ <;> rcases hc with hc | ⟨w,hw,rfl⟩
    · exact h.1 hb hc ne
    · apply Set.disjoint_left.mpr
      intro z hz hz'
      cases Set.mem_singleton_iff.mp hz'
      exact hw (Set.mem_sUnion_of_mem hz hb)
    · apply Set.disjoint_left.mpr
      intro z hz hz'
      cases Set.mem_singleton_iff.mp hz
      exact hv (Set.mem_sUnion_of_mem hz' hc)
    · exact Set.disjoint_singleton.mpr (fun h => ne (congrArg (fun v : Point q d => ({v} : Set _)) h))
  · apply Set.eq_univ_of_forall
    intro v
    by_cases e : v ∈ ⋃₀ M
    · obtain ⟨B,hB,hv⟩ := Set.mem_sUnion.mp e
      exact Set.mem_sUnion_of_mem hv (Or.inl hB)
    · exact Set.mem_sUnion_of_mem (Set.mem_singleton v) (Or.inr ⟨v,e,rfl⟩)

theorem complete_faces_recover {q d r : ℕ} {M : Parts q d} (hq : 2 ≤ q) (hr : 0 < r)
    (h : M ∈ disjointFaces q d r) :
    {B ∈ completeFaces M | gkwCube B r} = M := by
  ext B
  constructor
  · rintro ⟨hb,cube⟩
    rcases hb with hb | ⟨v,_,rfl⟩
    · exact hb
    · have h1 := cube_card cube
      rw [Set.ncard_singleton,← pow_zero q] at h1
      have e := Nat.pow_right_injective hq h1
      omega
  · intro hb
    exact ⟨Or.inl hb,h.2 B hb⟩

theorem matchings_count_le {q d r : ℕ} (hq : 2 ≤ q) (hr : 0 < r) :
    ((disjointFaces q d r).ncard:ℝ) ≤ gkwF q d {0,r} := by
  unfold gkwF
  exact_mod_cast Set.ncard_le_ncard_of_injOn completeFaces
    (fun _ h => complete_faces_valid h) (by
      intro P hp Q hqP eq
      have a := complete_faces_recover hq hr hp
      rw [eq,complete_faces_recover hq hr hqP] at a
      exact a.symm)

theorem mixed_of_near_perfect_count {q r : ℕ} (hq : 2 ≤ q) (hr : 0 < r)
    (matching_count : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ᶠ d : ℕ in atTop,
        Real.exp ((1-δ)*(q:ℝ)^d/(q:ℝ)^r*Real.log (d.choose r)) ≤
          ((disjointFaces q d r).ncard:ℝ)) :
    MixedLower q r := by
  intro t ht
  let β := score q r
  have βp : 0 < β := by unfold β score; positivity
  let δ := min (1/2:ℝ) ((β-t)/(2*β))
  have δp : 0 < δ := by unfold δ; positivity
  have δ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have sep : t < (1-δ)*β := by
    have le := (le_div_iff₀ (show 0 < 2*β by positivity)).mp (min_le_right (1/2:ℝ) ((β-t)/(2*β)))
    linarith only [ht,le]
  let c := (1-δ)/(q:ℝ)^r
  have hlim : Tendsto (fun d : ℕ => c*(Real.log (d.choose r)/Real.log (d:ℝ))) atTop
      (𝓝 ((1-δ)*β)) := by
    have eq : c*(r:ℝ) = (1-δ)*β := by
      dsimp [β,c,score]
      ring
    rw [← eq]
    exact (choose_log (r := r)).const_mul c
  filter_upwards [matching_count δ δp δ1,hlim.eventually_const_lt sep,
    Filter.eventually_ge_atTop (2:ℕ)] with d lower lim hd
  have count := lower.trans (matchings_count_le (d := d) hq hr)
  have fp : 0 < gkwF q d {0,r} := (Real.exp_pos _).trans_le count
  refine ⟨fp,?_⟩
  have l := (Real.le_log_iff_exp_le fp).mpr count
  have lp : 0 < Real.log (d:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have q0 : 0 ≤ (q:ℝ)^d := by positivity
  rw [← mul_div_assoc] at lim
  have b := (lt_div_iff₀ lp).mp lim
  calc
    t*((q:ℝ)^d*Real.log d) = (q:ℝ)^d*(t*Real.log d) := by ring
    _ ≤ (q:ℝ)^d*(c*Real.log (d.choose r)) := mul_le_mul_of_nonneg_left b.le q0
    _ = (1-δ)*(q:ℝ)^d/(q:ℝ)^r*Real.log (d.choose r) := by dsimp [c]; ring
    _ ≤ _ := l

end CoordinateCube
