import Mathlib

namespace DiscreteNash

noncomputable def energy (N : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, (u k - u (k - 1)) ^ 2

noncomputable def l1Norm (N : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, |u k|

noncomputable def l2Sq (N : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, u k ^ 2

noncomputable def twoSiteVec (N : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  if k = N then 1 else if k + 1 = N then t else 0

noncomputable def lambdaOfT (t : ℝ) : ℝ :=
  2 * (1 - t - t ^ 2) / ((1 - t) * Real.sqrt (1 + t ^ 2))

noncomputable def invCTwoSite (t : ℝ) : ℝ :=
  (3 - 3 * t - 4 * t ^ 3) / ((1 - t) * (1 + t ^ 2))

theorem abs_energy_le (N : ℕ) (u : ℕ → ℝ) :
    energy N (fun k => |u k|) ≤ energy N u := by
  sorry

theorem abs_energy_lt_of_sign_change (N : ℕ) (u : ℕ → ℝ)
    {k0 : ℕ} (hk0 : k0 ∈ Finset.Icc 1 N) (hsign : u (k0 - 1) * u k0 < 0) :
    energy N (fun k => |u k|) < energy N u := by
  sorry

theorem monotone_rearrangement_energy_le (N : ℕ) (y x : ℕ → ℝ)
    (hy0 : y 0 = 0) (hx0 : x 0 = 0)
    (hx_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N → x i ≤ x j)
    (hbij : ∃ σ : ℕ → ℕ, Set.BijOn σ (Finset.Icc 1 N) (Finset.Icc 1 N) ∧
      ∀ k ∈ Finset.Icc 1 N, x k = y (σ k)) :
    energy N x ≤ energy N y := by
  sorry

theorem twoSite_lambda_strictAnti {t₁ t₂ : ℝ}
    (ht1_nonneg : 0 ≤ t₁) (hlt : t₁ < t₂) (ht2_le : t₂ ≤ 1 / 2) :
    lambdaOfT t₂ < lambdaOfT t₁ := by
  sorry

theorem twoSite_breakpoints :
    lambdaOfT 0 = 2 ∧ invCTwoSite 0 = 3 ∧
      lambdaOfT (1 / 4) = 22 / (3 * Real.sqrt 17) ∧ invCTwoSite (1 / 4) = 140 / 51 ∧
      lambdaOfT (1 / 2) = 2 / Real.sqrt 5 ∧ invCTwoSite (1 / 2) = 8 / 5 := by
  sorry

theorem twoSite_attains (N : ℕ) (hN : 2 ≤ N) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    twoSiteVec N t 0 = 0 ∧
      l2Sq N (twoSiteVec N t) = 1 + t ^ 2 ∧
      energy N (twoSiteVec N t) +
        lambdaOfT t * Real.sqrt (l2Sq N (twoSiteVec N t)) * l1Norm N (twoSiteVec N t) =
          invCTwoSite t * l2Sq N (twoSiteVec N t) := by
  sorry

theorem n1_sharp_eq (lam : ℝ) (u : ℕ → ℝ) (hu0 : u 0 = 0) (hlam : 0 ≤ lam) :
    l2Sq 1 u * (1 + lam) = energy 1 u + lam * Real.sqrt (l2Sq 1 u) * l1Norm 1 u := by
  sorry

theorem n2_branch_ineq (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (u : ℕ → ℝ) (hu0 : u 0 = 0) :
    invCTwoSite t * l2Sq 2 u ≤
      energy 2 u + lambdaOfT t * Real.sqrt (l2Sq 2 u) * l1Norm 2 u := by
  sorry

theorem n2_breakpoint_ineq (u : ℕ → ℝ) (hu0 : u 0 = 0) :
    (8 / 5 : ℝ) * l2Sq 2 u ≤
      energy 2 u + (2 / Real.sqrt 5) * Real.sqrt (l2Sq 2 u) * l1Norm 2 u := by
  sorry

theorem s3_exclusion {x₁ x₂ x₃ μ h : ℝ}
    (hh : 0 < h) (hx3_pos : 0 < x₃)
    (hx2_gt : x₂ > x₃) (hx1_gt : x₁ > x₂)
    (heq1 : (1 - μ) * x₁ - x₂ = -h)
    (heq2 : (2 - μ) * x₂ - x₁ - x₃ = -h)
    (heq3 : (2 - μ) * x₃ - x₂ = -h)
    (hnorm : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 1) :
    5 * h ^ 2 < 1 ∧ 2 * h < 2 / Real.sqrt 5 := by
  sorry

theorem s4_ge_exclusion {x₁ x₂ μ h : ℝ}
    (hh : 0 < h) (hmu_pos : 0 < μ) (hmu_lt2 : μ < 2)
    (h2m_sq : 2 < (2 - μ) ^ 2)
    (hx1 : h / μ ≤ x₁) (hx2 : h / μ ≤ x₂)
    (hnorm : x₁ ^ 2 + x₂ ^ 2 ≤ 1) :
    5 * h ^ 2 < 1 ∧ 2 * h < 2 / Real.sqrt 5 := by
  sorry

theorem psd_obstruction_trace :
    (1 + 8 * (11 / 51 : ℝ) - 140 / 51) * 4 + (-1 + 5 * (11 / 51 : ℝ)) * 1 = 0 ∧
      (-1 + 5 * (11 / 51 : ℝ)) * 4 + (2 + 2 * (11 / 51 : ℝ) - 140 / 51) * 1 = 0 ∧
      (1 + 8 * (11 / 51 : ℝ) - 140 / 51) + (2 + 2 * (11 / 51 : ℝ) - 140 / 51) = -1 / 3 ∧
      (-1 : ℝ) * ((1 + 8 * (11 / 51 : ℝ) - 140 / 51) * (-1) + (-1 + 5 * (11 / 51 : ℝ)) * 4) +
        4 * ((-1 + 5 * (11 / 51 : ℝ)) * (-1) + (2 + 2 * (11 / 51 : ℝ) - 140 / 51) * 4) =
          (-1 / 3 : ℝ) * ((-1) ^ 2 + 4 ^ 2) := by
  sorry

end DiscreteNash
