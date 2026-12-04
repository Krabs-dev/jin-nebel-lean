import JinNebel.Analytic.GaussTail

/-!
# §5, step 4b: the second tail

* uniform case (`b ≤ a`), `[2π/N, π/b]` : each sinc ratio is `≤ 2/3` and `≤ 2π/(Nt)` in modulus,
  `∫ fI ≥ -(Mz/N³) 4π³ (2/3)^{b-4}`;
* elongated case (`15b ≤ a`), `[2π/N, π/(2b)]` : each ratio is `≤ 3/10` and `≤ 12/(5Nt)`,
  `∫ fI ≥ -(Mz/N³) (8³/2) (3/10)^b (1/3 + 1/(b-3))`.
-/

namespace JinNebel.Analytic

open Real Finset MeasureTheory

theorem abs_sinc_le_inv {x : ℝ} (hx : 0 < x) : |sinc x| ≤ 1 / x := by
  rw [sinc_of_ne_zero hx.ne', abs_div, abs_of_pos hx]
  exact div_le_div_of_nonneg_right (abs_sin_le_one x) hx.le

theorem abs_sinc_le_of_pi_le {x : ℝ} (hx : π ≤ x) : |sinc x| ≤ 1 / (π + 1) := by
  have hx0 : 0 < x := pi_pos.trans_le hx
  rcases le_or_gt x (π + 1) with h | h
  · rw [sinc_of_ne_zero hx0.ne', abs_div, abs_of_pos hx0]
    have hs : |sin x| ≤ x - π := by
      have e : sin x = -sin (x - π) := by
        rw [← sin_add_pi (x - π)]; ring_nf
      rw [e, abs_neg]
      have := abs_sin_le_abs (x := x - π)
      rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x - π)] at this
    rw [div_le_div_iff₀ hx0 (by positivity)]
    nlinarith [pi_pos]
  · refine (abs_sinc_le_inv hx0).trans ?_
    exact one_div_le_one_div_of_le (by positivity) h.le

theorem sinc_ge_two_div_pi {v : ℝ} (hv0 : 0 < v) (hv : v ≤ π / 2) : 2 / π ≤ sinc v := by
  rw [sinc_of_ne_zero hv0.ne', le_div_iff₀ hv0]
  exact mul_le_sin hv0.le hv

/-- Ratio `sinc(u)/sinc(v)` with `0 < v ≤ u`, `sinc v ≥ s > 0`, and `u - v ≥ w ≥ 0`:
`|ρ| ≤ max(exp(-w²/6), 1/((π+1) s))` and `|ρ| ≤ 1/(u s)`. -/
theorem ratio_gen {u v s w : ℝ} (hv0 : 0 < v) (hvu : v ≤ u) (hs0 : 0 < s) (hs : s ≤ sinc v)
    (hw0 : 0 ≤ w) (hw : w ≤ u - v) {B : ℝ} (hB1 : exp (-(w ^ 2 / 6)) ≤ B) (hB2 : 1 / ((π + 1) * s) ≤ B) :
    |sinc u / sinc v| ≤ B ∧ |sinc u / sinc v| ≤ 1 / (u * s) := by
  have hsv : 0 < sinc v := hs0.trans_le hs
  have hu0 : 0 < u := hv0.trans_le hvu
  rw [abs_div, abs_of_pos hsv]
  constructor
  · rcases le_or_gt u π with hu | hu
    · have hsu : 0 ≤ sinc u := sinc_nonneg_of_le_pi hu0.le hu
      rw [abs_of_nonneg hsu, div_le_iff₀ hsv]
      have h := sinc_le_sinc_mul_exp hv0.le hvu hu
      have hw2 : w ^ 2 ≤ u ^ 2 - v ^ 2 := by nlinarith
      have he : exp (-(u ^ 2 - v ^ 2) / 6) ≤ exp (-(w ^ 2 / 6)) := exp_le_exp.mpr (by linarith)
      calc sinc u ≤ sinc v * exp (-(u ^ 2 - v ^ 2) / 6) := h
        _ ≤ sinc v * B := mul_le_mul_of_nonneg_left (he.trans hB1) hsv.le
        _ = B * sinc v := by ring
    · have h1 := abs_sinc_le_of_pi_le hu.le
      rw [div_le_iff₀ hsv]
      calc |sinc u| ≤ 1 / (π + 1) := h1
        _ = 1 / ((π + 1) * s) * s := by field_simp
        _ ≤ B * sinc v := mul_le_mul hB2 hs hs0.le (hB2.trans' (by positivity))
  · rw [div_le_iff₀ hsv]
    calc |sinc u| ≤ 1 / u := abs_sinc_le_inv hu0
      _ = 1 / (u * s) * s := by field_simp
      _ ≤ 1 / (u * s) * sinc v := mul_le_mul_of_nonneg_left hs (by positivity)

/-- `|Ψ_G| = M ∏ |ρ_j|` on `(0, 2π/b)`. -/
theorem abs_Psi_eq (a b : ℕ) {t : ℝ} (ht : 0 < t) (htb : (b : ℝ) * t < 2 * π) :
    |Psi (a * b) (G a b) t| = Mr a b * ∏ j ∈ range b,
      |sinc (((a : ℝ) + j + 1) * t / 2) / sinc (((j : ℝ) + 1) * t / 2)| := by
  rw [Psi_eq_sinc a b ht htb, abs_mul, abs_of_pos (Mr_pos a b), abs_prod]

/-- Product of ratio bounds: `k` factors by `P`, the rest by `B`. -/
theorem prod_split_bound (b k : ℕ) (hk : k ≤ b) (f : ℕ → ℝ) {P B : ℝ} (hf0 : ∀ j, 0 ≤ f j)
    (hP : ∀ j < b, f j ≤ P) (hB : ∀ j < b, f j ≤ B) :
    ∏ j ∈ range b, f j ≤ P ^ k * B ^ (b - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, b = k + m := ⟨b - k, by omega⟩
  rw [prod_range_add, show k + m - k = m by omega]
  have hP0 : ∀ j < k + m, 0 ≤ P := fun j hj => (hf0 j).trans (hP j hj)
  refine mul_le_mul ?_ ?_ (prod_nonneg fun j _ => hf0 _) ?_
  · calc ∏ x ∈ range k, f x ≤ ∏ _x ∈ range k, P :=
          prod_le_prod₀ (fun j _ => hf0 j) fun j hj => hP j (by have := mem_range.mp hj; omega)
      _ = P ^ k := by rw [prod_const, card_range]
  · calc ∏ x ∈ range m, f (k + x) ≤ ∏ _x ∈ range m, B :=
          prod_le_prod₀ (fun j _ => hf0 _) fun j hj => hB _ (by have := mem_range.mp hj; omega)
      _ = B ^ m := by rw [prod_const, card_range]
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · exact pow_nonneg (hP0 0 (by omega)) _

/-- Uniform case: pointwise bound on `[2π/N, π/b]`. -/
theorem Psi_unif (a b : ℕ) (hb : 4 ≤ b) (hba : b ≤ a) {t : ℝ} (ht1 : 2 * π ≤ ((a : ℝ) + b) * t)
    (ht2 : (b : ℝ) * t ≤ π) :
    |Psi (a * b) (G a b) t| ≤ Mr a b * ((2 * π / (((a : ℝ) + b) * t)) ^ 4 * (2 / 3 : ℝ) ^ (b - 4)) := by
  have hb' : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hba' : (b : ℝ) ≤ a := by exact_mod_cast hba
  have ht : 0 < t := by
    by_contra h; push Not at h; nlinarith [pi_pos]
  rw [abs_Psi_eq a b ht (by linarith [pi_pos])]
  refine mul_le_mul_of_nonneg_left ?_ (Mr_pos a b).le
  have hN : 0 < ((a : ℝ) + b) * t := by positivity
  have hR : ∀ j < b, |sinc (((a : ℝ) + j + 1) * t / 2) / sinc (((j : ℝ) + 1) * t / 2)| ≤ 2 / 3 ∧
      |sinc (((a : ℝ) + j + 1) * t / 2) / sinc (((j : ℝ) + 1) * t / 2)| ≤ 2 * π / (((a : ℝ) + b) * t) := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ b := by exact_mod_cast hj
    have hv0 : 0 < ((j : ℝ) + 1) * t / 2 := by positivity
    have hv : ((j : ℝ) + 1) * t / 2 ≤ π / 2 := by nlinarith
    have hw : π / 2 ≤ ((a : ℝ) + j + 1) * t / 2 - ((j : ℝ) + 1) * t / 2 := by nlinarith
    have hB1 : exp (-((π / 2) ^ 2 / 6)) ≤ 2 / 3 := by
      have := exp_neg_b_pi 1
      simp only [Nat.cast_one, one_mul, pow_one] at this
      convert this using 2; ring
    have hB2 : 1 / ((π + 1) * (2 / π)) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have := pi_gt_three
      field_simp
      nlinarith
    obtain ⟨h1, h2⟩ := ratio_gen hv0 (by nlinarith) (by positivity) (sinc_ge_two_div_pi hv0 hv)
      (by positivity) hw hB1 hB2
    refine ⟨h1, h2.trans ?_⟩
    have : ((a : ℝ) + b) * t ≤ 4 * (((a : ℝ) + j + 1) * t / 2) := by nlinarith
    have hpi := pi_pos
    have hu0 : 0 < ((a : ℝ) + j + 1) * t / 2 := by positivity
    calc 1 / (((a : ℝ) + j + 1) * t / 2 * (2 / π)) = π / (2 * (((a : ℝ) + j + 1) * t / 2)) := by
          field_simp
      _ ≤ 2 * π / (((a : ℝ) + b) * t) := by
          rw [div_le_div_iff₀ (by positivity) hN]; nlinarith
  exact prod_split_bound b 4 hb _ (fun j => abs_nonneg _) (fun j hj => (hR j hj).2)
    (fun j hj => (hR j hj).1)

/-- **Second tail, uniform case**. -/
theorem unif_tail (a b d : ℕ) {z : ℝ} (hb : 4 ≤ b) (hba : b ≤ a) (hz : 0 ≤ z) :
    -(Mr a b * z / ((a : ℝ) + b) ^ 3 * (4 * π ^ 3 * (2 / 3 : ℝ) ^ (b - 4))) ≤
      ∫ t in 2 * π / ((a : ℝ) + b)..π / b, fI a b d z t := by
  set N : ℝ := (a : ℝ) + b with hN
  have hb' : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hba' : (b : ℝ) ≤ a := by exact_mod_cast hba
  have hN0 : 0 < N := by positivity
  set M := Mr a b with hM
  have hM0 : 0 < M := Mr_pos a b
  set t1 := 2 * π / N with ht1
  set t2 := π / b with ht2
  have ht10 : 0 < t1 := by positivity
  have ht12 : t1 ≤ t2 := by
    rw [ht1, ht2, div_le_div_iff₀ hN0 (by positivity)]; nlinarith [pi_pos]
  set C := z * M / 2 * (2 / 3 : ℝ) ^ (b - 4) * (2 * π / N) ^ 4 with hC
  set g : ℝ → ℝ := fun t => M * ((2 * π / (N * t)) ^ 4 * (2 / 3 : ℝ) ^ (b - 4)) with hg
  have hgb : ∀ t ∈ Set.Icc t1 t2, |Psi (a * b) (G a b) t| ≤ g t := by
    intro t ⟨h1, h2⟩
    apply Psi_unif a b hb hba
    · rw [ht1, div_le_iff₀ hN0] at h1; linarith
    · rw [ht2, le_div_iff₀ (by positivity)] at h2; linarith
  have hcont : ContinuousOn (fun t => z * t ^ 2 / 2 * g t) (Set.Icc t1 t2) := by
    apply ContinuousOn.mul (by fun_prop)
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.mul _ continuousOn_const
    apply ContinuousOn.pow
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro t ht; have := ht10.trans_le ht.1; positivity
  have hint : IntervalIntegrable (fun t => z * t ^ 2 / 2 * g t) volume t1 t2 :=
    hcont.intervalIntegrable_of_Icc ht12
  refine le_trans ?_ (tail_lower a b d hz ht10.le ht12 g hgb hint)
  rw [neg_le_neg_iff]
  have hF : ∀ t ∈ Set.Icc t1 t2, HasDerivAt (fun t => -(C * t⁻¹)) (C * (t ^ 2)⁻¹) t := by
    intro t ht
    have ht0 : t ≠ 0 := (ht10.trans_le ht.1).ne'
    have := ((hasDerivAt_inv ht0).const_mul C).neg
    convert this using 1; ring
  have hF' : ContinuousOn (fun t => C * (t ^ 2)⁻¹) (Set.Icc t1 t2) := by
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.inv₀ (by fun_prop)
    intro t ht; have := ht10.trans_le ht.1; positivity
  have hle : ∀ t ∈ Set.Icc t1 t2, z * t ^ 2 / 2 * g t ≤ C * (t ^ 2)⁻¹ := by
    intro t ht
    have ht0 : 0 < t := ht10.trans_le ht.1
    apply le_of_eq
    simp only [g, hC]
    field_simp
  have hI := integral_le_antideriv ht12 hF hF' hint hle
  refine hI.trans ?_
  have hC0 : 0 ≤ C := by positivity
  have ht20 : 0 ≤ C * t2⁻¹ := by have : 0 < t2 := ht10.trans_le ht12; positivity
  have : C * t1⁻¹ = M * z / N ^ 3 * (4 * π ^ 3 * (2 / 3 : ℝ) ^ (b - 4)) := by
    rw [hC, ht1]
    have hpi := pi_pos
    field_simp
    ring
  linarith

/-- Elongated case: pointwise bounds on `[2π/N, π/(2b)]` when `15 b ≤ a`. -/
theorem Psi_elong (a b : ℕ) (hb : 1 ≤ b) (hba : 15 * b ≤ a) {t : ℝ}
    (ht1 : 2 * π ≤ ((a : ℝ) + b) * t) (ht2 : 2 * (b : ℝ) * t ≤ π) :
    |Psi (a * b) (G a b) t| ≤ Mr a b * (3 / 10 : ℝ) ^ b ∧
      |Psi (a * b) (G a b) t| ≤ Mr a b * (12 / (5 * (((a : ℝ) + b) * t))) ^ b := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hba' : 15 * (b : ℝ) ≤ a := by exact_mod_cast hba
  have ht : 0 < t := by
    by_contra h; push Not at h; nlinarith [pi_pos]
  rw [abs_Psi_eq a b ht (by nlinarith [pi_pos])]
  have hN : 0 < ((a : ℝ) + b) * t := by positivity
  have hpi3 := pi_gt_d2
  have hpi4 := pi_lt_d2
  have hR : ∀ j < b, |sinc (((a : ℝ) + j + 1) * t / 2) / sinc (((j : ℝ) + 1) * t / 2)| ≤ 3 / 10 ∧
      |sinc (((a : ℝ) + j + 1) * t / 2) / sinc (((j : ℝ) + 1) * t / 2)| ≤
        12 / (5 * (((a : ℝ) + b) * t)) := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ b := by exact_mod_cast hj
    have hv0 : 0 < ((j : ℝ) + 1) * t / 2 := by positivity
    have hv : ((j : ℝ) + 1) * t / 2 ≤ π / 4 := by nlinarith
    have hs : (8 / 9 : ℝ) ≤ sinc (((j : ℝ) + 1) * t / 2) := by
      refine le_trans ?_ (one_sub_sq_div_six_le_sinc hv0.le)
      have : (((j : ℝ) + 1) * t / 2) ^ 2 ≤ (π / 4) ^ 2 := pow_le_pow_left₀ hv0.le hv 2
      nlinarith
    have hw : 15 * π / 16 ≤ ((a : ℝ) + j + 1) * t / 2 - ((j : ℝ) + 1) * t / 2 := by nlinarith
    have hB1 : exp (-((15 * π / 16) ^ 2 / 6)) ≤ 3 / 10 := by
      have hx : (144 / 100 : ℝ) ≤ (15 * π / 16) ^ 2 / 6 := by nlinarith
      have h := sum_le_exp_of_nonneg (x := (144 / 100 : ℝ)) (by norm_num) 4
      simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
      norm_num at h
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      have := exp_le_exp.mpr hx
      norm_num
      linarith
    have hB2 : 1 / ((π + 1) * (8 / 9)) ≤ 3 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    obtain ⟨h1, h2⟩ := ratio_gen hv0 (by nlinarith) (by norm_num) hs (by positivity) hw hB1 hB2
    refine ⟨h1, h2.trans ?_⟩
    have hu : 15 * (((a : ℝ) + b) * t) / 32 ≤ ((a : ℝ) + j + 1) * t / 2 := by nlinarith
    rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith
  set f : ℕ → ℝ := fun j => |sinc (((a : ℝ) + j + 1) * t / 2) / sinc (((j : ℝ) + 1) * t / 2)| with hf
  have h0 : ∀ j, 0 ≤ f j := fun j => abs_nonneg _
  have hM := (Mr_pos a b).le
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ hM
    have := prod_split_bound b 0 (Nat.zero_le _) f h0 (fun j hj => (hR j hj).2) (fun j hj => (hR j hj).1)
    simpa using this
  · refine mul_le_mul_of_nonneg_left ?_ hM
    have := prod_split_bound b b le_rfl f h0 (fun j hj => (hR j hj).2) (fun j hj => (hR j hj).1)
    simpa using this

end JinNebel.Analytic
