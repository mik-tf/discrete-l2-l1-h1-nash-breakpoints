import DiscreteNash.Defs

namespace DiscreteNash

theorem s3_exclusion {x₁ x₂ x₃ μ h : ℝ}
    (hh : 0 < h) (hx3_pos : 0 < x₃)
    (hx2_gt : x₂ > x₃) (hx1_gt : x₁ > x₂)
    (heq1 : (1 - μ) * x₁ - x₂ = -h)
    (heq2 : (2 - μ) * x₂ - x₁ - x₃ = -h)
    (heq3 : (2 - μ) * x₃ - x₂ = -h)
    (hnorm : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 1) :
    5 * h ^ 2 < 1 ∧ 2 * h < 2 / Real.sqrt 5 := by
  have hd1 : 0 < x₁ - x₂ := sub_pos.mpr hx1_gt
  have hd2 : 0 < x₂ - x₃ := sub_pos.mpr hx2_gt
  have hd3 : 0 < x₃ := hx3_pos
  have hdiff1 : (2 - μ) * (x₁ - x₂) = (x₂ - x₃) := by linarith
  have hdiff2 : (2 - μ) * (x₂ - x₃) = (x₁ - x₂) + x₃ := by linarith
  have h2m_pos : 0 < 2 - μ := by nlinarith
  have h2m_sq : 1 < (2 - μ) ^ 2 := by
    have hmul : (2 - μ) ^ 2 * (x₁ - x₂) = (x₁ - x₂) + x₃ := by
      calc (2 - μ) ^ 2 * (x₁ - x₂) = (2 - μ) * ((2 - μ) * (x₁ - x₂)) := by ring
        _ = (2 - μ) * (x₂ - x₃) := by rw [hdiff1]
        _ = (x₁ - x₂) + x₃ := hdiff2
    nlinarith
  have hmu_lt1 : μ < 1 := by nlinarith
  have hx2_eq : x₂ = h + (2 - μ) * x₃ := by linarith
  have hx2_gt_h : h < x₂ := by nlinarith
  have hx1_eq : x₁ = h + (2 - μ) * x₂ - x₃ := by linarith
  have hx1_gt_2h : 2 * h < x₁ := by
    have : x₁ = (3 - μ) * h + ((2 - μ) ^ 2 - 1) * x₃ := by
      calc x₁ = h + (2 - μ) * (h + (2 - μ) * x₃) - x₃ := by rw [hx1_eq, hx2_eq]
        _ = (3 - μ) * h + ((2 - μ) ^ 2 - 1) * x₃ := by ring
    nlinarith
  have h5h2 : 5 * h ^ 2 < 1 := by
    have hx1sq : 4 * h ^ 2 < x₁ ^ 2 := by nlinarith
    have hx2sq : h ^ 2 < x₂ ^ 2 := by nlinarith
    have hx3sq : 0 < x₃ ^ 2 := sq_pos_of_pos hx3_pos
    linarith
  refine ⟨h5h2, ?_⟩
  have hsq5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rw [lt_div_iff₀ hsq5]
  have hmul_sq : (2 * h * Real.sqrt 5) ^ 2 < 2 ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  nlinarith [mul_pos hh hsq5]

theorem s4_ge_exclusion {x₁ x₂ μ h : ℝ}
    (hh : 0 < h) (hmu_pos : 0 < μ) (hmu_lt2 : μ < 2)
    (h2m_sq : 2 < (2 - μ) ^ 2)
    (hx1 : h / μ ≤ x₁) (hx2 : h / μ ≤ x₂)
    (hnorm : x₁ ^ 2 + x₂ ^ 2 ≤ 1) :
    5 * h ^ 2 < 1 ∧ 2 * h < 2 / Real.sqrt 5 := by
  have h2m_gt : 7 / 5 < 2 - μ := by
    by_contra hle
    have h1 : 2 - μ ≤ 7 / 5 := not_lt.mp hle
    have h2 : 0 < 2 - μ := sub_pos.mpr hmu_lt2
    nlinarith
  have hmu_lt : μ < 3 / 5 := by linarith
  have h5mu2 : 5 * μ ^ 2 < 2 := by nlinarith
  have hx1sq : (h / μ) ^ 2 ≤ x₁ ^ 2 := by
    have : 0 ≤ h / μ := div_nonneg (le_of_lt hh) (le_of_lt hmu_pos)
    nlinarith
  have hx2sq : (h / μ) ^ 2 ≤ x₂ ^ 2 := by
    have : 0 ≤ h / μ := div_nonneg (le_of_lt hh) (le_of_lt hmu_pos)
    nlinarith
  have h2h2_le : 2 * (h / μ) ^ 2 ≤ 1 := by linarith
  have h5h2 : 5 * h ^ 2 < 1 := by
    have hmu2_pos : 0 < μ ^ 2 := sq_pos_of_pos hmu_pos
    have h2h2 : 2 * h ^ 2 ≤ μ ^ 2 := by
      have : 2 * (h / μ) ^ 2 = 2 * h ^ 2 / μ ^ 2 := by ring
      rw [this, div_le_one hmu2_pos] at h2h2_le
      exact h2h2_le
    linarith
  refine ⟨h5h2, ?_⟩
  have hsq5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rw [lt_div_iff₀ hsq5]
  have hmul_sq : (2 * h * Real.sqrt 5) ^ 2 < 2 ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  nlinarith [mul_pos hh hsq5]

theorem psd_obstruction_trace :
    (1 + 8 * (11 / 51 : ℝ) - 140 / 51) * 4 + (-1 + 5 * (11 / 51 : ℝ)) * 1 = 0 ∧
      (-1 + 5 * (11 / 51 : ℝ)) * 4 + (2 + 2 * (11 / 51 : ℝ) - 140 / 51) * 1 = 0 ∧
      (1 + 8 * (11 / 51 : ℝ) - 140 / 51) + (2 + 2 * (11 / 51 : ℝ) - 140 / 51) = -1 / 3 ∧
      (-1 : ℝ) * ((1 + 8 * (11 / 51 : ℝ) - 140 / 51) * (-1) + (-1 + 5 * (11 / 51 : ℝ)) * 4) +
        4 * ((-1 + 5 * (11 / 51 : ℝ)) * (-1) + (2 + 2 * (11 / 51 : ℝ) - 140 / 51) * 4) =
          (-1 / 3 : ℝ) * ((-1) ^ 2 + 4 ^ 2) := by
  norm_num

end DiscreteNash
