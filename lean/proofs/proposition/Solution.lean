import Target



noncomputable def giniLowerFunction (d : ℕ) (x : ℝ) : ℝ :=
  1 - Real.sqrt (1 - ((x - 1) / ((d : ℝ) - 1))^2)

noncomputable def unitLower (x : ℝ) : ℝ := 1 - Real.sqrt (1 - x^2)

theorem unitLower_monotone : MonotoneOn unitLower (Set.Icc 0 1) := by
  intro x hx y hy hxy
  unfold unitLower
  apply sub_le_sub_left
  apply Real.sqrt_le_sqrt
  have hxy2 : x^2 ≤ y^2 := by
    nlinarith [hx.1, hy.1, mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx.1 hy.1)]
  linarith

theorem unitLower_convex : ConvexOn ℝ (Set.Icc (0:ℝ) 1) unitLower := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul, unitLower]
  have hx0 : 0 ≤ 1 - x^2 := by nlinarith [hx.1, hx.2, mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  have hy0 : 0 ≤ 1 - y^2 := by nlinarith [hy.1, hy.2, mul_nonneg hy.1 (sub_nonneg.mpr hy.2)]
  have hconc := Real.strictConcaveOn_sqrt.concaveOn.2
    (show 1-x^2 ∈ Set.Ici (0:ℝ) from hx0) (show 1-y^2 ∈ Set.Ici (0:ℝ) from hy0)
    ha hb hab
  simp only [smul_eq_mul] at hconc
  have hdiff : a*(1-x^2) + b*(1-y^2) ≤ 1-(a*x+b*y)^2 := by
    calc
      a*(1-x^2)+b*(1-y^2) ≤ a*(1-x^2)+b*(1-y^2)+a*b*(x-y)^2 := by
        exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
      _ = 1-(a*x+b*y)^2 := by
        have hb' : b = 1-a := by linarith
        rw [hb']
        ring
  have hroot := Real.sqrt_le_sqrt hdiff
  have h := hconc.trans hroot
  linarith

/-- Rescaling the interval to the trace-norm range gives the lower-function
monotonicity claimed in equation (30). -/
theorem lower_monotone (d : ℕ) (hd : 2 ≤ d) :
    MonotoneOn (giniLowerFunction d) (Set.Icc (1:ℝ) (d:ℝ)) := by
  have hd' : 0 < (d : ℝ) - 1 := by exact sub_pos.mpr (by exact_mod_cast (show 1 < d by omega))
  intro x hx y hy hxy
  have mem (z : ℝ) (hz : z ∈ Set.Icc (1:ℝ) (d:ℝ)) :
      (z-1)/((d:ℝ)-1) ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hz.1) hd'.le
    · apply (div_le_iff₀ hd').mpr
      linarith [hz.2]
  exact unitLower_monotone (mem x hx) (mem y hy) (div_le_div_of_nonneg_right (sub_le_sub_right hxy 1) hd'.le)

theorem lower_convex (d : ℕ) (hd : 2 ≤ d) :
    ConvexOn ℝ (Set.Icc (1:ℝ) (d:ℝ)) (giniLowerFunction d) := by
  have hd' : 0 < (d : ℝ) - 1 := by exact sub_pos.mpr (by exact_mod_cast (show 1 < d by omega))
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have mem (z : ℝ) (hz : z ∈ Set.Icc (1:ℝ) (d:ℝ)) :
      (z-1)/((d:ℝ)-1) ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hz.1) hd'.le
    · apply (div_le_iff₀ hd').mpr
      linarith [hz.2]
  have h := unitLower_convex.2 (mem x hx) (mem y hy) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  change unitLower ((a*x+b*y-1)/((d:ℝ)-1)) ≤
    a*unitLower ((x-1)/((d:ℝ)-1)) + b*unitLower ((y-1)/((d:ℝ)-1))
  have heq : (a*x+b*y-1)/((d:ℝ)-1) =
      a*((x-1)/((d:ℝ)-1)) + b*((y-1)/((d:ℝ)-1)) := by
    have hb' : b=1-a := by linarith
    rw [hb']
    ring
  simpa only [heq] using h



theorem wishpool_solution : wishpool_target_prop := by
  intro d hd
  exact ⟨lower_monotone d hd, lower_convex d hd⟩
