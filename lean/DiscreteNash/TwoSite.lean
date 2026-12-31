import DiscreteNash.Defs
import DiscreteNash.Rearrangement

namespace DiscreteNash

private lemma poly_pos_s2_t_coeff {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    0 ≤ 3 - 6 * t + 3 * t ^ 2 - 8 * t ^ 4 := by
  have h1 : 1 / 2 ≤ 1 - t := by linarith
  have h2 : (1 - t) ^ 2 ≥ 1 / 4 := by nlinarith
  have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
  have ht4 : t ^ 4 ≤ 1 / 16 := by nlinarith
  linarith

private lemma poly_pos_s1_t_coeff {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    0 ≤ 4 - 2 * t - 12 * t ^ 2 + 14 * t ^ 3 - 4 * t ^ 4 := by
  have hfact :
      4 - 2 * t - 12 * t ^ 2 + 14 * t ^ 3 - 4 * t ^ 4 =
        2 * (1 - 2 * t) * (2 + 3 * t) + 2 * t ^ 3 * (7 - 2 * t) := by ring
  rw [hfact]
  have ha : 0 ≤ 1 - 2 * t := by linarith
  have hb : 0 ≤ 2 + 3 * t := by linarith
  have hc : 0 ≤ t ^ 3 := pow_nonneg ht0 3
  have hd : 0 ≤ 7 - 2 * t := by linarith
  nlinarith

private lemma poly_pos_s0_t_coeff {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    0 ≤ 8 - 13 * t + 2 * t ^ 2 - 5 * t ^ 3 := by
  have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
  have ht3 : t ^ 3 ≤ 1 / 8 := by nlinarith
  nlinarith [sq_nonneg t]

theorem twoSite_lambda_strictAnti {t₁ t₂ : ℝ}
    (ht1_nonneg : 0 ≤ t₁) (hlt : t₁ < t₂) (ht2_le : t₂ ≤ 1 / 2) :
    lambdaOfT t₂ < lambdaOfT t₁ := by
  unfold lambdaOfT
  have h1m1 : 0 < 1 - t₁ := by linarith
  have h1m2 : 0 < 1 - t₂ := by linarith
  have hp2 : 0 < 1 - t₂ - t₂ ^ 2 := by nlinarith
  have hp1 : 0 < 1 - t₁ - t₁ ^ 2 := by nlinarith
  have hfrac : (1 - t₂ - t₂ ^ 2) / (1 - t₂) < (1 - t₁ - t₁ ^ 2) / (1 - t₁) := by
    rw [div_lt_div_iff₀ h1m2 h1m1]
    have hdiff :
        (1 - t₁ - t₁ ^ 2) * (1 - t₂) - (1 - t₂ - t₂ ^ 2) * (1 - t₁) =
          (t₂ - t₁) * (t₁ + t₂ - t₁ * t₂) := by ring
    have hpos : 0 < (t₂ - t₁) * (t₁ + t₂ - t₁ * t₂) := by
      have h1 : 0 < t₂ - t₁ := sub_pos.mpr hlt
      have h2 : 0 < t₁ + t₂ - t₁ * t₂ := by nlinarith
      exact mul_pos h1 h2
    linarith
  have hsq1 : 0 < Real.sqrt (1 + t₁ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq2 : 0 < Real.sqrt (1 + t₂ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq_lt : Real.sqrt (1 + t₁ ^ 2) < Real.sqrt (1 + t₂ ^ 2) := by
    apply Real.sqrt_lt_sqrt (by positivity)
    nlinarith
  have hinv : 1 / Real.sqrt (1 + t₂ ^ 2) < 1 / Real.sqrt (1 + t₁ ^ 2) :=
    one_div_lt_one_div_of_lt hsq1 hsq_lt
  have hfrac_pos : 0 < (1 - t₂ - t₂ ^ 2) / (1 - t₂) := div_pos hp2 h1m2
  have hprod :
      ((1 - t₂ - t₂ ^ 2) / (1 - t₂)) * (1 / Real.sqrt (1 + t₂ ^ 2)) <
        ((1 - t₁ - t₁ ^ 2) / (1 - t₁)) * (1 / Real.sqrt (1 + t₁ ^ 2)) :=
    mul_lt_mul hfrac (le_of_lt hinv) (by positivity) (by positivity)
  have heq1 :
      2 * (1 - t₁ - t₁ ^ 2) / ((1 - t₁) * Real.sqrt (1 + t₁ ^ 2)) =
        2 * (((1 - t₁ - t₁ ^ 2) / (1 - t₁)) * (1 / Real.sqrt (1 + t₁ ^ 2))) := by
    field_simp [ne_of_gt h1m1, ne_of_gt hsq1]
  have heq2 :
      2 * (1 - t₂ - t₂ ^ 2) / ((1 - t₂) * Real.sqrt (1 + t₂ ^ 2)) =
        2 * (((1 - t₂ - t₂ ^ 2) / (1 - t₂)) * (1 / Real.sqrt (1 + t₂ ^ 2))) := by
    field_simp [ne_of_gt h1m2, ne_of_gt hsq2]
  rw [heq1, heq2]
  linarith

theorem twoSite_breakpoints :
    lambdaOfT 0 = 2 ∧ invCTwoSite 0 = 3 ∧
      lambdaOfT (1 / 4) = 22 / (3 * Real.sqrt 17) ∧ invCTwoSite (1 / 4) = 140 / 51 ∧
      lambdaOfT (1 / 2) = 2 / Real.sqrt 5 ∧ invCTwoSite (1 / 2) = 8 / 5 := by
  unfold lambdaOfT invCTwoSite
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · have h17 : (1 : ℝ) + (1 / 4 : ℝ) ^ 2 = 17 / 16 := by norm_num
    rw [h17, Real.sqrt_div (by norm_num), show Real.sqrt 16 = 4 from by norm_num]
    ring
  · norm_num
  · have h5 : (1 : ℝ) + (1 / 2 : ℝ) ^ 2 = 5 / 4 := by norm_num
    rw [h5, Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 from by norm_num]
    ring
  · norm_num

private lemma twoSiteVec_eq_zero {N k : ℕ} (hk : k + 2 ≤ N) (t : ℝ) :
    twoSiteVec N t k = 0 := by
  unfold twoSiteVec
  have h1 : k ≠ N := by omega
  have h2 : k + 1 ≠ N := by omega
  simp [h1, h2]

theorem twoSite_attains (N : ℕ) (hN : 2 ≤ N) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    twoSiteVec N t 0 = 0 ∧
      l2Sq N (twoSiteVec N t) = 1 + t ^ 2 ∧
      energy N (twoSiteVec N t) +
        lambdaOfT t * Real.sqrt (l2Sq N (twoSiteVec N t)) * l1Norm N (twoSiteVec N t) =
          invCTwoSite t * l2Sq N (twoSiteVec N t) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  have h0 : twoSiteVec (m + 2) t 0 = 0 := twoSiteVec_eq_zero (by omega) t
  have hsplit : ∀ f : ℕ → ℝ,
      ∑ k ∈ Finset.Icc 1 (m + 2), f k = f (m + 2) + f (m + 1) + ∑ k ∈ Finset.Icc 1 m, f k := by
    intro f
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    ring
  have hv2 : twoSiteVec (m + 2) t (m + 2) = 1 := by unfold twoSiteVec; simp
  have hv1 : twoSiteVec (m + 2) t (m + 1) = t := by
    unfold twoSiteVec
    have h1 : m + 1 ≠ m + 2 := by omega
    rw [if_neg h1, if_pos rfl]
  have hv0 : twoSiteVec (m + 2) t m = 0 := twoSiteVec_eq_zero (by omega) t
  have hl2 : l2Sq (m + 2) (twoSiteVec (m + 2) t) = 1 + t ^ 2 := by
    unfold l2Sq
    rw [hsplit]
    have hrest : ∑ k ∈ Finset.Icc 1 m, twoSiteVec (m + 2) t k ^ 2 = 0 := by
      refine Finset.sum_eq_zero (fun k hk => ?_)
      have hk_le : k ≤ m := (Finset.mem_Icc.mp hk).2
      rw [twoSiteVec_eq_zero (by omega) t]
      ring
    rw [hv2, hv1, hrest]
    ring
  have hl1 : l1Norm (m + 2) (twoSiteVec (m + 2) t) = 1 + t := by
    unfold l1Norm
    rw [hsplit]
    have hrest : ∑ k ∈ Finset.Icc 1 m, |twoSiteVec (m + 2) t k| = 0 := by
      refine Finset.sum_eq_zero (fun k hk => ?_)
      have hk_le : k ≤ m := (Finset.mem_Icc.mp hk).2
      rw [twoSiteVec_eq_zero (by omega) t, abs_zero]
    rw [hv2, hv1, abs_one, abs_of_nonneg ht0, hrest]
    ring
  have hene : energy (m + 2) (twoSiteVec (m + 2) t) = (1 - t) ^ 2 + t ^ 2 := by
    unfold energy
    rw [hsplit]
    have hrest : ∑ k ∈ Finset.Icc 1 m,
        (twoSiteVec (m + 2) t k - twoSiteVec (m + 2) t (k - 1)) ^ 2 = 0 := by
      refine Finset.sum_eq_zero (fun k hk => ?_)
      have hk_le : k ≤ m := (Finset.mem_Icc.mp hk).2
      rw [twoSiteVec_eq_zero (by omega) t, twoSiteVec_eq_zero (by omega) t]
      ring
    have hm21 : m + 2 - 1 = m + 1 := by omega
    have hm11 : m + 1 - 1 = m := by omega
    rw [hm21, hm11, hv2, hv1, hv0, hrest]
    ring
  refine ⟨h0, hl2, ?_⟩
  rw [hl2, hl1, hene]
  unfold lambdaOfT invCTwoSite
  have h1mt : 1 - t ≠ 0 := by linarith
  have hsq : Real.sqrt (1 + t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have h1pt2 : 1 + t ^ 2 ≠ 0 := by positivity
  field_simp [h1mt, hsq, h1pt2]
  ring

theorem n1_sharp_eq (lam : ℝ) (u : ℕ → ℝ) (hu0 : u 0 = 0) (_hlam : 0 ≤ lam) :
    l2Sq 1 u * (1 + lam) = energy 1 u + lam * Real.sqrt (l2Sq 1 u) * l1Norm 1 u := by
  unfold l2Sq energy l1Norm
  simp [hu0, Real.sqrt_sq_eq_abs]
  rw [mul_assoc, ← abs_mul, ← sq, abs_sq]
  ring

theorem n2_branch_ineq (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (u : ℕ → ℝ) (hu0 : u 0 = 0) :
    invCTwoSite t * l2Sq 2 u ≤
      energy 2 u + lambdaOfT t * Real.sqrt (l2Sq 2 u) * l1Norm 2 u := by
  have h_abs :
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        invCTwoSite t * (a ^ 2 + b ^ 2) ≤
          (a - b) ^ 2 + b ^ 2 + lambdaOfT t * Real.sqrt (a ^ 2 + b ^ 2) * (a + b) := by
    intro a b ha hb
    by_cases ha0 : a = 0
    · subst ha0
      by_cases hb0 : b = 0
      · subst hb0; simp
      · simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add, zero_sub, neg_sq,
          Real.sqrt_sq hb]
        have h1mt : 0 < 1 - t := by linarith
        have h1pt2 : 0 < 1 + t ^ 2 := by positivity
        have hsq_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr h1pt2
        have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (1 + t ^ 2) := by
          have hle : (1 : ℝ) ≤ 1 + t ^ 2 := by linarith [sq_nonneg t]
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_le_sqrt hle
        have hnum : invCTwoSite t ≤ 2 + lambdaOfT t := by
          unfold invCTwoSite lambdaOfT
          rw [div_le_iff₀ (mul_pos h1mt h1pt2)]
          have hdiv : (1 + t ^ 2) / Real.sqrt (1 + t ^ 2) = Real.sqrt (1 + t ^ 2) := by
            rw [div_eq_iff (ne_of_gt hsq_pos), Real.mul_self_sqrt (le_of_lt h1pt2)]
          have h_rhs :
              (2 + 2 * (1 - t - t ^ 2) / ((1 - t) * Real.sqrt (1 + t ^ 2))) * ((1 - t) * (1 + t ^ 2)) =
                2 * (1 - t) * (1 + t ^ 2) + 2 * (1 - t - t ^ 2) * ((1 + t ^ 2) / Real.sqrt (1 + t ^ 2)) := by
            field_simp [ne_of_gt h1mt, ne_of_gt hsq_pos]
          rw [h_rhs, hdiv]
          have hp : 0 ≤ 1 - t - t ^ 2 := by nlinarith
          have h1 : 2 * (1 - t - t ^ 2) * 1 ≤ 2 * (1 - t - t ^ 2) * Real.sqrt (1 + t ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_ge1 (by linarith)
          have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
          linarith
        nlinarith [sq_nonneg b]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      set s := b / a
      have hs0 : 0 ≤ s := div_nonneg hb ha
      have hb_eq : b = s * a := (div_mul_cancel₀ b ha0).symm
      rw [hb_eq]
      have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha_pos
      have hsq_factor : Real.sqrt (a ^ 2 + (s * a) ^ 2) = a * Real.sqrt (1 + s ^ 2) := by
        rw [show a ^ 2 + (s * a) ^ 2 = a ^ 2 * (1 + s ^ 2) by ring, Real.sqrt_mul (le_of_lt ha2),
          Real.sqrt_sq ha]
      rw [hsq_factor]
      have h_scale :
          invCTwoSite t * (1 + s ^ 2) ≤
            (1 - s) ^ 2 + s ^ 2 + lambdaOfT t * Real.sqrt (1 + s ^ 2) * (1 + s) := by
        have hdiff_nonneg :
            0 ≤ lambdaOfT t ^ 2 * (1 + s) ^ 2 * (1 + s ^ 2) -
              (invCTwoSite t * (1 + s ^ 2) - ((1 - s) ^ 2 + s ^ 2)) ^ 2 := by
          unfold lambdaOfT invCTwoSite
          have h1mt : 0 < 1 - t := by linarith
          have h1pt2 : 0 < 1 + t ^ 2 := by positivity
          have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (le_of_lt h1pt2)
          have h_id :
              (2 * (1 - t - t ^ 2) / ((1 - t) * Real.sqrt (1 + t ^ 2))) ^ 2 * (1 + s) ^ 2 * (1 + s ^ 2) -
                ((3 - 3 * t - 4 * t ^ 3) / ((1 - t) * (1 + t ^ 2)) * (1 + s ^ 2) - ((1 - s) ^ 2 + s ^ 2)) ^ 2 =
                (s - t) ^ 2 *
                  (s ^ 2 * (3 - 6 * t + 3 * t ^ 2 - 8 * t ^ 4) +
                    s * (4 - 2 * t - 12 * t ^ 2 + 14 * t ^ 3 - 4 * t ^ 4) +
                    t * (8 - 13 * t + 2 * t ^ 2 - 5 * t ^ 3)) /
                  ((1 - t) ^ 2 * (1 + t ^ 2) ^ 2) := by
            field_simp [ne_of_gt h1mt, ne_of_gt h1pt2, ne_of_gt (Real.sqrt_pos.mpr h1pt2)]
            rw [hsq]
            ring
          rw [h_id]
          refine div_nonneg (mul_nonneg (sq_nonneg (s - t)) ?_) (by positivity)
          have c2 := poly_pos_s2_t_coeff ht0 ht1
          have c1 := poly_pos_s1_t_coeff ht0 ht1
          have c0 := poly_pos_s0_t_coeff ht0 ht1
          nlinarith [sq_nonneg s]
        have hlam0 : 0 ≤ lambdaOfT t := by
          unfold lambdaOfT
          have : 0 ≤ 1 - t - t ^ 2 := by nlinarith
          have : 0 < 1 - t := by linarith
          positivity
        have hprod_nonneg : 0 ≤ lambdaOfT t * Real.sqrt (1 + s ^ 2) * (1 + s) := by positivity
        have hsq_rhs :
            (invCTwoSite t * (1 + s ^ 2) - ((1 - s) ^ 2 + s ^ 2)) ^ 2 ≤
              (lambdaOfT t * Real.sqrt (1 + s ^ 2) * (1 + s)) ^ 2 := by
          have : (lambdaOfT t * Real.sqrt (1 + s ^ 2) * (1 + s)) ^ 2 =
              lambdaOfT t ^ 2 * (1 + s) ^ 2 * (1 + s ^ 2) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
            ring
          linarith
        have hle := abs_le_of_sq_le_sq' hsq_rhs hprod_nonneg
        linarith [hle.2]
      nlinarith
  have hl2 : l2Sq 2 u = u 1 ^ 2 + u 2 ^ 2 := by
    unfold l2Sq; simp [Finset.sum_Icc_succ_top]
  have hl1 : l1Norm 2 u = |u 1| + |u 2| := by
    unfold l1Norm; simp [Finset.sum_Icc_succ_top]
  have hene : energy 2 u = u 1 ^ 2 + (u 2 - u 1) ^ 2 := by
    unfold energy; simp [Finset.sum_Icc_succ_top, hu0]
  rw [hl2, hl1, hene]
  have h12 : |u 1| ^ 2 + |u 2| ^ 2 = u 1 ^ 2 + u 2 ^ 2 := by simp [sq_abs]
  have h_e_le : (|u 2| - |u 1|) ^ 2 + |u 1| ^ 2 ≤ u 1 ^ 2 + (u 2 - u 1) ^ 2 := by
    rw [sub_sq, sub_sq, sq_abs, sq_abs, mul_assoc, ← abs_mul]
    linarith [le_abs_self (u 2 * u 1)]
  rcases le_total (|u 1|) (|u 2|) with hle | hge
  · have hgoal := h_abs (|u 2|) (|u 1|) (abs_nonneg _) (abs_nonneg _)
    rw [show |u 2| ^ 2 + |u 1| ^ 2 = u 1 ^ 2 + u 2 ^ 2 by rw [add_comm, h12]] at hgoal
    linarith [h_e_le, show |u 2| + |u 1| = |u 1| + |u 2| by ring]
  · have hgoal := h_abs (|u 1|) (|u 2|) (abs_nonneg _) (abs_nonneg _)
    rw [h12] at hgoal
    have hsq_le : |u 2| ^ 2 ≤ |u 1| ^ 2 := by nlinarith [abs_nonneg (u 1), abs_nonneg (u 2)]
    have h_e_le' : (|u 1| - |u 2|) ^ 2 + |u 2| ^ 2 ≤ u 1 ^ 2 + (u 2 - u 1) ^ 2 := by
      have : (|u 1| - |u 2|) ^ 2 + |u 2| ^ 2 ≤ (|u 2| - |u 1|) ^ 2 + |u 1| ^ 2 := by linarith [hsq_le, show (|u 1| - |u 2|) ^ 2 = (|u 2| - |u 1|) ^ 2 by ring]
      exact le_trans this h_e_le
    linarith [h_e_le']

theorem n2_breakpoint_ineq (u : ℕ → ℝ) (hu0 : u 0 = 0) :
    (8 / 5 : ℝ) * l2Sq 2 u ≤
      energy 2 u + (2 / Real.sqrt 5) * Real.sqrt (l2Sq 2 u) * l1Norm 2 u := by
  have h := n2_branch_ineq (1 / 2) (by norm_num) (le_refl _) u hu0
  have hb := twoSite_breakpoints.2.2.2.2
  rw [hb.1, hb.2] at h
  exact h

end DiscreteNash
