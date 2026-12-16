import Target
import PackingLower

theorem wishpool_solution : wishpool_target_prop := by
  intro q hq D hD
  exact CoordinateCube.dominant_of_matching_count
    (fun _ hq _ hr => CoordinatePacking.mixed_lower hq hr) q hq D hD
