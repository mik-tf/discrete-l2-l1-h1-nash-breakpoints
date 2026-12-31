import DiscreteNash.Defs

namespace DiscreteNash

theorem abs_energy_le (N : ℕ) (u : ℕ → ℝ) :
    energy N (fun k => |u k|) ≤ energy N u := by
  unfold energy
  refine Finset.sum_le_sum (fun k _ => ?_)
  dsimp only
  rw [sub_sq, sub_sq, sq_abs, sq_abs, mul_assoc, ← abs_mul]
  linarith [le_abs_self (u k * u (k - 1))]

theorem abs_energy_lt_of_sign_change (N : ℕ) (u : ℕ → ℝ)
    {k0 : ℕ} (hk0 : k0 ∈ Finset.Icc 1 N) (hsign : u (k0 - 1) * u k0 < 0) :
    energy N (fun k => |u k|) < energy N u := by
  unfold energy
  refine Finset.sum_lt_sum (fun k _ => ?_) ⟨k0, hk0, ?_⟩
  · dsimp only
    rw [sub_sq, sub_sq, sq_abs, sq_abs, mul_assoc, ← abs_mul]
    linarith [le_abs_self (u k * u (k - 1))]
  · dsimp only
    rw [sub_sq, sub_sq, sq_abs, sq_abs, mul_assoc, ← abs_mul]
    have hmul : u k0 * u (k0 - 1) < 0 := by linarith
    have habs : u k0 * u (k0 - 1) < |u k0 * u (k0 - 1)| := by
      linarith [abs_nonneg (u k0 * u (k0 - 1))]
    linarith

private lemma sum_nonneg_sq_le_sq_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma gap_telescope {N : ℕ} {x : ℕ → ℝ}
    (hx_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N → x i ≤ x j)
    {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ N) :
    x q - x p =
      ∑ m ∈ Finset.Icc 1 N,
        (if x p ≤ x (m - 1) ∧ x m ≤ x q then x m - x (m - 1) else 0) := by
  have hcongr2 :
      ∑ m ∈ Finset.Icc 1 N,
          (if x p ≤ x (m - 1) ∧ x m ≤ x q then x m - x (m - 1) else 0) =
        ∑ m ∈ Finset.Icc 1 N, (if p < m ∧ m ≤ q then x m - x (m - 1) else 0) := by
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
    have hm_mono : x (m - 1) ≤ x m := hx_mono (Nat.sub_le m 1) hmN
    by_cases h1 : p < m ∧ m ≤ q
    · have hpm1 : p ≤ m - 1 := by omega
      have h_cond : x p ≤ x (m - 1) ∧ x m ≤ x q :=
        ⟨hx_mono hpm1 (by omega), hx_mono h1.2 hq⟩
      simp [h1, h_cond]
    · split_ifs with h_cond
      · rcases not_and_or.mp h1 with hmp | hqm
        · have hmp' : m ≤ p := not_lt.mp hmp
          have hxp : x m ≤ x p := hx_mono hmp' (le_trans hpq hq)
          linarith [h_cond.1]
        · have hqm' : q < m := not_le.mp hqm
          have hqm1 : q ≤ m - 1 := by omega
          have hxq : x q ≤ x (m - 1) := hx_mono hqm1 (by omega)
          linarith [h_cond.2]
      · rfl
  rw [hcongr2]
  have hind : ∀ r ≤ N, p ≤ r →
      (∑ m ∈ Finset.Icc 1 N, (if p < m ∧ m ≤ r then x m - x (m - 1) else 0)) = x r - x p := by
    intro r hr hpr
    induction r with
    | zero =>
      have hp0 : p = 0 := by omega
      subst hp0
      have hzero : ∀ m : ℕ, ¬(0 < m ∧ m = 0) := by omega
      simp [hzero]
    | succ r ih =>
      by_cases hpr_eq : p = r + 1
      · subst hpr_eq
        have hzero : ∀ m : ℕ, ¬(r + 1 < m ∧ m ≤ r + 1) := by omega
        simp [hzero]
      · have hpr' : p ≤ r := by omega
        have ih' := ih (Nat.le_of_succ_le hr) hpr'
        have hstep :
            ∑ m ∈ Finset.Icc 1 N, (if p < m ∧ m ≤ r + 1 then x m - x (m - 1) else 0) =
              (∑ m ∈ Finset.Icc 1 N, (if p < m ∧ m ≤ r then x m - x (m - 1) else 0)) +
                (x (r + 1) - x r) := by
          have hr1_mem : r + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hr⟩
          rw [← Finset.sum_erase_add _ _ hr1_mem]
          have h_left :
              ∑ m ∈ (Finset.Icc 1 N).erase (r + 1), (if p < m ∧ m ≤ r + 1 then x m - x (m - 1) else 0) =
                ∑ m ∈ (Finset.Icc 1 N).erase (r + 1), (if p < m ∧ m ≤ r then x m - x (m - 1) else 0) := by
            refine Finset.sum_congr rfl (fun m hm => ?_)
            have hne : m ≠ r + 1 := (Finset.mem_erase.mp hm).1
            have : (p < m ∧ m ≤ r + 1) ↔ (p < m ∧ m ≤ r) := by omega
            simp [this]
          have h_right :
              (if p < r + 1 ∧ r + 1 ≤ r + 1 then x (r + 1) - x (r + 1 - 1) else 0) =
                x (r + 1) - x r := by
            have : p < r + 1 := by omega
            simp [this]
          have h_erase :
              ∑ m ∈ (Finset.Icc 1 N).erase (r + 1), (if p < m ∧ m ≤ r then x m - x (m - 1) else 0) =
                ∑ m ∈ Finset.Icc 1 N, (if p < m ∧ m ≤ r then x m - x (m - 1) else 0) := by
            rw [← Finset.sum_erase_add _ _ hr1_mem]
            simp
          rw [h_left, h_right, h_erase]
        rw [hstep, ih']
        ring
  exact (hind q hq hpq).symm

private lemma exists_crossing_of_gap {N : ℕ} {y x : ℕ → ℝ}
    (hy0 : y 0 = 0) (hx0 : x 0 = 0)
    (hx_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N → x i ≤ x j)
    (hy_vals : ∀ k ∈ Finset.Icc 0 N, ∃ m ∈ Finset.Icc 0 N, y k = x m)
    {m : ℕ} (hm : m ∈ Finset.Icc 1 N) (hgap : x (m - 1) < x m)
    (hr : ∃ r ∈ Finset.Icc 1 N, x m ≤ y r) :
    ∃ k ∈ Finset.Icc 1 N, y (k - 1) ≤ x (m - 1) ∧ x m ≤ y k := by
  classical
  have hm1 : m - 1 ≤ N := by
    have := (Finset.mem_Icc.mp hm).2
    omega
  let P : ℕ → Prop := fun r => 1 ≤ r ∧ r ≤ N ∧ x m ≤ y r
  have hex : ∃ r, P r := by
    obtain ⟨r, hr_mem, hry⟩ := hr
    exact ⟨r, (Finset.mem_Icc.mp hr_mem).1, (Finset.mem_Icc.mp hr_mem).2, hry⟩
  let k := Nat.find hex
  have hkP : P k := Nat.find_spec hex
  have hk1 : 1 ≤ k := hkP.1
  have hkN : k ≤ N := hkP.2.1
  have hkm : x m ≤ y k := hkP.2.2
  refine ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkN⟩, ?_, hkm⟩
  have hprev_lt : y (k - 1) < x m := by
    by_cases hk_eq : k = 1
    · rw [hk_eq, Nat.sub_self, hy0, ← hx0]
      exact lt_of_le_of_lt (hx_mono (Nat.zero_le (m - 1)) hm1) hgap
    · have hk_gt : 1 ≤ k - 1 := by omega
      have hnot : ¬ P (k - 1) := Nat.find_min hex (by omega)
      simp only [P, not_and, not_le] at hnot
      exact hnot hk_gt (by omega)
  obtain ⟨p, hp_mem, hyp⟩ := hy_vals (k - 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
  have hpN : p ≤ N := (Finset.mem_Icc.mp hp_mem).2
  rw [hyp] at hprev_lt ⊢
  by_cases hpm : p ≤ m - 1
  · exact hx_mono hpm hm1
  · exfalso
    have hmp : m ≤ p := by omega
    have := hx_mono hmp hpN
    linarith

theorem monotone_rearrangement_energy_le (N : ℕ) (y x : ℕ → ℝ)
    (hy0 : y 0 = 0) (hx0 : x 0 = 0)
    (hx_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N → x i ≤ x j)
    (hbij : ∃ σ : ℕ → ℕ, Set.BijOn σ (Finset.Icc 1 N) (Finset.Icc 1 N) ∧
      ∀ k ∈ Finset.Icc 1 N, x k = y (σ k)) :
    energy N x ≤ energy N y := by
  classical
  obtain ⟨σ, hσ_bij, hσ_eq⟩ := hbij
  have hy_vals : ∀ k ∈ Finset.Icc 0 N, ∃ m ∈ Finset.Icc 0 N, y k = x m := by
    intro k hk
    by_cases hk0 : k = 0
    · exact ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le N⟩, by rw [hk0, hy0, hx0]⟩
    · have hk_icc : k ∈ (Finset.Icc 1 N : Set ℕ) := by
        have := Finset.mem_Icc.mp hk
        exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
      obtain ⟨m, hm_mem, hmk⟩ := hσ_bij.2.2 hk_icc
      refine ⟨m, Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hm_mem).2⟩, ?_⟩
      rw [hσ_eq m hm_mem, hmk]
  let c : ℕ → ℕ → ℝ := fun k m =>
    if min (y (k - 1)) (y k) ≤ x (m - 1) ∧ x m ≤ max (y (k - 1)) (y k) then 1 else 0
  have hc_nonneg : ∀ k m, 0 ≤ c k m := fun k m => by dsimp [c]; split_ifs <;> norm_num
  have hstep_ge : ∀ k ∈ Finset.Icc 1 N,
      ∑ m ∈ Finset.Icc 1 N, c k m * (x m - x (m - 1)) ^ 2 ≤ (y k - y (k - 1)) ^ 2 := by
    intro k hk
    have hk_le : k ≤ N := (Finset.mem_Icc.mp hk).2
    obtain ⟨a, ha_mem, hya⟩ := hy_vals (k - 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
    obtain ⟨b, hb_mem, hyb⟩ := hy_vals k (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hk_le⟩)
    have haN : a ≤ N := (Finset.mem_Icc.mp ha_mem).2
    have hbN : b ≤ N := (Finset.mem_Icc.mp hb_mem).2
    have hdiff_abs : |y k - y (k - 1)| = ∑ m ∈ Finset.Icc 1 N, c k m * (x m - x (m - 1)) := by
      rcases le_total a b with hab | hba
      · have hxy : y (k - 1) ≤ y k := by rw [hya, hyb]; exact hx_mono hab hbN
        rw [abs_of_nonneg (sub_nonneg.mpr hxy), hya, hyb, gap_telescope hx_mono hab hbN]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        dsimp [c]
        rw [min_eq_left hxy, max_eq_right hxy, hya, hyb]
        split_ifs <;> ring
      · have hyx : y k ≤ y (k - 1) := by rw [hya, hyb]; exact hx_mono hba haN
        rw [abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub, hya, hyb, gap_telescope hx_mono hba haN]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        dsimp [c]
        rw [min_eq_right hyx, max_eq_left hyx, hya, hyb]
        split_ifs <;> ring
    have hsq_eq : (y k - y (k - 1)) ^ 2 = (∑ m ∈ Finset.Icc 1 N, c k m * (x m - x (m - 1))) ^ 2 := by
      rw [← hdiff_abs, sq_abs]
    rw [hsq_eq]
    have hterm_nonneg : ∀ m ∈ Finset.Icc 1 N, 0 ≤ c k m * (x m - x (m - 1)) := by
      intro m hm
      have hm_le : m ≤ N := (Finset.mem_Icc.mp hm).2
      exact mul_nonneg (hc_nonneg k m) (sub_nonneg.mpr (hx_mono (Nat.sub_le m 1) hm_le))
    have hsq_le := sum_nonneg_sq_le_sq_sum (Finset.Icc 1 N) (fun m => c k m * (x m - x (m - 1))) hterm_nonneg
    refine le_trans (Finset.sum_le_sum (fun m _ => ?_)) hsq_le
    dsimp [c]
    split_ifs <;> ring_nf <;> linarith
  have hsum_k :
      ∑ m ∈ Finset.Icc 1 N, (∑ k ∈ Finset.Icc 1 N, c k m) * (x m - x (m - 1)) ^ 2 ≤ energy N y := by
    calc
      ∑ m ∈ Finset.Icc 1 N, (∑ k ∈ Finset.Icc 1 N, c k m) * (x m - x (m - 1)) ^ 2
          = ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, c k m * (x m - x (m - 1)) ^ 2 := by
            refine Finset.sum_congr rfl (fun m _ => Finset.sum_mul _ _ _)
      _ = ∑ k ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, c k m * (x m - x (m - 1)) ^ 2 := Finset.sum_comm
      _ ≤ ∑ k ∈ Finset.Icc 1 N, (y k - y (k - 1)) ^ 2 := Finset.sum_le_sum hstep_ge
      _ = energy N y := rfl
  refine le_trans ?_ hsum_k
  unfold energy
  refine Finset.sum_le_sum (fun m hm => ?_)
  by_cases hgap : x (m - 1) < x m
  · have hcross : ∃ k ∈ Finset.Icc 1 N, y (k - 1) ≤ x (m - 1) ∧ x m ≤ y k :=
      exists_crossing_of_gap hy0 hx0 hx_mono hy_vals hm hgap
        ⟨σ m, hσ_bij.1 hm, by rw [hσ_eq m hm]⟩
    obtain ⟨k0, hk0, hk_lo, hk_hi⟩ := hcross
    have hck0 : c k0 m = 1 := by
      dsimp [c]
      simp [le_trans (min_le_left _ _) hk_lo, le_trans hk_hi (le_max_right _ _)]
    have hsum_ge_one : 1 ≤ ∑ k ∈ Finset.Icc 1 N, c k m := by
      calc (1 : ℝ) = c k0 m := hck0.symm
        _ ≤ ∑ k ∈ Finset.Icc 1 N, c k m :=
          Finset.single_le_sum (fun k _ => hc_nonneg k m) hk0
    nlinarith [sq_nonneg (x m - x (m - 1))]
  · have hm_le : m ≤ N := (Finset.mem_Icc.mp hm).2
    have heq : x m = x (m - 1) := le_antisymm (not_lt.mp hgap) (hx_mono (Nat.sub_le m 1) hm_le)
    simp [heq]

end DiscreteNash
