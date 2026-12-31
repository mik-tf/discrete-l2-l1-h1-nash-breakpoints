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

lemma energy_nonneg (N : ℕ) (u : ℕ → ℝ) : 0 ≤ energy N u := by
  unfold energy
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma l1Norm_nonneg (N : ℕ) (u : ℕ → ℝ) : 0 ≤ l1Norm N u := by
  unfold l1Norm
  exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma l2Sq_nonneg (N : ℕ) (u : ℕ → ℝ) : 0 ≤ l2Sq N u := by
  unfold l2Sq
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

end DiscreteNash
