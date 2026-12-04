import JinNebel.Analytic.FarTail

/-!
# §5, step 5d: the far slices with explicit constants

* `X = (N/b)^b (N/a)^a`, `(N/a)^a ≥ 2^b` (`b ≤ a`, concavity of `log`), `(N/a)^a ≥ e^{ab/N}`.
* `unif_slice` (`b ≤ a`): on `[λπ/b, μπ/b]`, if `b sin(λπ/(2b)) ≥ 1/C` and `e^C ≤ 4q²`,
  `∫ fI ≥ -(Mz/N³) (4/3) e √b q^b (μ³ - λ³) π³`.
* `elong_far` (`N ≥ T² b`): on `[π/(2b), π]`, if `ρ² e^{15/16 - 8/(3T)} ≥ 1`,
  `∫ fI ≥ -(Mz/N³) (e/6) π³ √b b³ T⁶ (ρ/T)^b`.
-/

namespace JinNebel.Analytic

open Real Finset MeasureTheory

theorem Xab_eq (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Xab a b = (((a : ℝ) + b) / b) ^ b * (((a : ℝ) + b) / a) ^ a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [Xab, div_pow, div_pow, pow_add]
  field_simp

theorem two_pow_le_npow (a b : ℕ) (hb : 1 ≤ b) (hba : b ≤ a) :
    (2 : ℝ) ^ b ≤ (((a : ℝ) + b) / a) ^ a := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hba' : (b : ℝ) ≤ a := by exact_mod_cast hba
  have ha' : (0 : ℝ) < a := by linarith
  set x := (b : ℝ) / a with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one ha']; exact hba'
  have hc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr one_pos)
    (Set.mem_Ioi.mpr two_pos) (sub_nonneg.mpr hx1) hx0 (by ring : (1 - x) + x = 1)
  simp only [smul_eq_mul, log_one, mul_zero, zero_add] at hc
  have e1 : (1 - x) * 1 + x * 2 = ((a : ℝ) + b) / a := by rw [hx]; field_simp; ring
  rw [e1] at hc
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
  calc (b : ℝ) * log 2 = a * (x * log 2) := by rw [hx]; field_simp
    _ ≤ a * log (((a : ℝ) + b) / a) := mul_le_mul_of_nonneg_left hc ha'.le

theorem exp_le_npow (a b : ℕ) (ha : 1 ≤ a) :
    exp ((a : ℝ) * b / ((a : ℝ) + b)) ≤ (((a : ℝ) + b) / a) ^ a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hN : (0 : ℝ) < (a : ℝ) + b := by positivity
  have h := one_sub_inv_le_log_of_pos (x := ((a : ℝ) + b) / a) (by positivity)
  rw [inv_div] at h
  rw [← exp_log (by positivity : (0 : ℝ) < (((a : ℝ) + b) / a) ^ a), log_pow]
  apply exp_le_exp.mpr
  have : (a : ℝ) * b / ((a : ℝ) + b) = a * (1 - a / ((a : ℝ) + b)) := by field_simp; ring
  rw [this]
  exact mul_le_mul_of_nonneg_left h ha'.le

theorem sqrt_ab_le (a b : ℕ) : 2 * sqrt ((a : ℝ) * b) ≤ (a : ℝ) + b := by
  have h : sqrt ((a : ℝ) * b) ≤ ((a : ℝ) + b) / 2 := by
    rw [sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg ((a : ℝ) - b)]
  linarith

/-- **Uniform slice**. -/
theorem unif_slice (a b d : ℕ) (ha : 1 ≤ a) (hb : 6 ≤ b) (hba : b ≤ a) {z : ℝ} (hz : 0 ≤ z)
    (l m : ℕ) (hl : 1 ≤ l) (hlm : l ≤ m) (hmb : m ≤ b) {C q : ℝ} (hC : 0 < C) (hq : 0 ≤ q)
    (hσ : 1 / (C * b) ≤ sin (l * π / b / 2)) (hCq : exp C ≤ 4 * q ^ 2) :
    -(Mr a b * z / ((a : ℝ) + b) ^ 3 * (4 / 3 * exp 1 * sqrt b * q ^ b * (((m : ℝ) ^ 3 - (l : ℝ) ^ 3) * π ^ 3))) ≤
      ∫ t in l * π / b..m * π / b, fI a b d z t := by
  have hb' : (6 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hba' : (b : ℝ) ≤ a := by exact_mod_cast hba
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlm' : (l : ℝ) ≤ m := by exact_mod_cast hlm
  have hmb' : (m : ℝ) ≤ b := by exact_mod_cast hmb
  set N : ℝ := (a : ℝ) + b with hN
  have hN0 : 0 < N := by positivity
  set u := N / b with hu
  have hu2 : 2 ≤ u := by rw [hu, le_div_iff₀ hb0]; linarith
  have hu0 : 0 < u := by linarith
  set S := 8 * exp 1 * sqrt b * q ^ b / u ^ 3 with hS
  have hα : 0 < (l : ℝ) * π / b := by positivity
  have hαβ : (l : ℝ) * π / b ≤ m * π / b := by
    apply div_le_div_of_nonneg_right _ hb0.le; nlinarith [pi_pos]
  have hβ : (m : ℝ) * π / b ≤ π := by rw [div_le_iff₀ hb0]; nlinarith [pi_pos]
  have hσ0 : 0 < 1 / (C * b) := by positivity
  have hSX : exp 1 ^ 2 * b * exp (2 * sqrt ((a : ℝ) * b) / (((a : ℝ) + b) * (1 / (C * b)))) ≤
      S ^ 2 * Xab a b := by
    -- exponent ≤ C b
    have hE : exp (2 * sqrt ((a : ℝ) * b) / (((a : ℝ) + b) * (1 / (C * b)))) ≤ (4 * q ^ 2) ^ b := by
      have h1 : 2 * sqrt ((a : ℝ) * b) / (((a : ℝ) + b) * (1 / (C * b))) ≤ b * C := by
        rw [div_le_iff₀ (by positivity)]
        have := sqrt_ab_le a b
        have e : (b : ℝ) * C * (((a : ℝ) + b) * (1 / (C * b))) = (a : ℝ) + b := by field_simp
        linarith
      calc exp (2 * sqrt ((a : ℝ) * b) / (((a : ℝ) + b) * (1 / (C * b)))) ≤ exp (b * C) :=
            exp_le_exp.mpr h1
        _ = exp C ^ b := by rw [exp_nat_mul]
        _ ≤ (4 * q ^ 2) ^ b := pow_le_pow_left₀ (exp_pos C).le hCq b
    have hX : u ^ 6 * (4 : ℝ) ^ b / 64 ≤ Xab a b := by
      rw [Xab_eq a b ha (by omega)]
      have h2 := two_pow_le_npow a b (by omega) hba
      obtain ⟨n, rfl⟩ : ∃ n, b = n + 6 := ⟨b - 6, by omega⟩
      have h3 : (2 : ℝ) ^ n ≤ u ^ n := pow_le_pow_left₀ (by norm_num) hu2 n
      have e : u ^ 6 * (4 : ℝ) ^ (n + 6) / 64 = (u ^ 6 * 2 ^ n) * 2 ^ (n + 6) := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
      rw [e, ← hu, pow_add u n 6]
      apply mul_le_mul _ h2 (by positivity) (by positivity)
      rw [mul_comm (u ^ n)]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have hsq : sqrt (b : ℝ) ^ 2 = b := sq_sqrt hb0.le
    have hS2 : S ^ 2 = 64 * exp 1 ^ 2 * b * (q ^ 2) ^ b / u ^ 6 := by
      rw [hS, div_pow, mul_pow, mul_pow, mul_pow, hsq, ← pow_mul, ← pow_mul, mul_comm b 2]; ring
    rw [hS2]
    calc exp 1 ^ 2 * b * exp (2 * sqrt ((a : ℝ) * b) / (((a : ℝ) + b) * (1 / (C * b))))
        ≤ exp 1 ^ 2 * b * (4 * q ^ 2) ^ b := mul_le_mul_of_nonneg_left hE (by positivity)
      _ = 64 * exp 1 ^ 2 * b * (q ^ 2) ^ b / u ^ 6 * (u ^ 6 * (4 : ℝ) ^ b / 64) := by
          rw [mul_pow]; field_simp
      _ ≤ 64 * exp 1 ^ 2 * b * (q ^ 2) ^ b / u ^ 6 * Xab a b :=
          mul_le_mul_of_nonneg_left hX (by positivity)
  have h := far_slice a b d ha (by omega) hz hα hαβ hβ hσ0 hσ (by positivity) hSX
  refine le_trans (le_of_eq ?_) h
  congr 1
  rw [hS, hu]
  field_simp
  ring

/-- **Elongated far region**. -/
theorem elong_far (a b d : ℕ) (ha : 1 ≤ a) (hb : 6 ≤ b) {z : ℝ} (hz : 0 ≤ z) (T : ℕ) (hT : 4 ≤ T)
    (hTb : T ^ 2 * b ≤ a + b) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : 1 ≤ ρ ^ 2 * exp (15 / 16 - 8 / (3 * T)))
    (hσ : 3 / (4 * b) ≤ sin (π / (2 * b) / 2)) :
    -(Mr a b * z / ((a : ℝ) + b) ^ 3 * (exp 1 / 6 * π ^ 3 * sqrt b * (b : ℝ) ^ 3 * (T : ℝ) ^ 6 * (ρ / T) ^ b)) ≤
      ∫ t in π / (2 * b)..π, fI a b d z t := by
  have hb' : (6 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hT' : (4 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hTb' : (T : ℝ) ^ 2 * b ≤ (a : ℝ) + b := by exact_mod_cast hTb
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  set N : ℝ := (a : ℝ) + b with hN
  have hN0 : 0 < N := by positivity
  have h15 : 15 * (b : ℝ) ≤ a := by
    have h16 : (16 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h16 hb0.le
    rw [hN] at hTb'
    linarith
  set u := N / b with hu
  have huT : (T : ℝ) ^ 2 ≤ u := by rw [hu, le_div_iff₀ hb0]; linarith
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) huT
  set S := exp 1 * sqrt b * (T : ℝ) ^ 6 * ρ ^ b / ((T : ℝ) ^ b * u ^ 3) with hS
  have hα : 0 < π / (2 * b) := by positivity
  have hαβ : π / (2 * b) ≤ π := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [pi_pos]
  have hσ0 : 0 < 3 / (4 * (b : ℝ)) := by positivity
  have hSX : exp 1 ^ 2 * b * exp (2 * sqrt ((a : ℝ) * b) / (((a : ℝ) + b) * (3 / (4 * b)))) ≤
      S ^ 2 * Xab a b := by
    have hE : exp (2 * sqrt ((a : ℝ) * b) / (((a : ℝ) + b) * (3 / (4 * b)))) ≤
        exp (8 / (3 * T)) ^ b := by
      rw [← exp_nat_mul]
      apply exp_le_exp.mpr
      have hs : sqrt ((a : ℝ) * b) * T ≤ N := by
        have h1 : sqrt ((a : ℝ) * b) ≤ N / T := by
          rw [sqrt_le_left (by positivity), div_pow, le_div_iff₀ (by positivity)]
          have : (a : ℝ) ≤ N := by rw [hN]; linarith
          have h2 : (a : ℝ) * b * T ^ 2 ≤ N * N := by
            calc (a : ℝ) * b * T ^ 2 = a * (T ^ 2 * b) := by ring
              _ ≤ N * N := mul_le_mul this hTb' (by positivity) hN0.le
          nlinarith
        rwa [le_div_iff₀ hT0] at h1
      rw [div_le_iff₀ (by positivity)]
      have e : (b : ℝ) * (8 / (3 * T)) * (((a : ℝ) + b) * (3 / (4 * b))) = 2 * N / T := by
        rw [hN]; field_simp; ring
      rw [e, le_div_iff₀ hT0]
      linarith
    have hX : u ^ 6 * ((T : ℝ) ^ 2) ^ (b - 6) * exp (15 / 16) ^ b ≤ Xab a b := by
      rw [Xab_eq a b ha (by omega), ← hu]
      have h2 : exp (15 / 16) ^ b ≤ (((a : ℝ) + b) / a) ^ a := by
        refine le_trans ?_ (exp_le_npow a b ha)
        rw [← exp_nat_mul]
        apply exp_le_exp.mpr
        rw [le_div_iff₀ hN0]
        nlinarith
      obtain ⟨n, rfl⟩ : ∃ n, b = n + 6 := ⟨b - 6, by omega⟩
      rw [show n + 6 - 6 = n by omega, pow_add u n 6]
      have h3 : ((T : ℝ) ^ 2) ^ n ≤ u ^ n := pow_le_pow_left₀ (by positivity) huT n
      apply mul_le_mul _ h2 (by positivity) (by positivity)
      rw [mul_comm (u ^ n)]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have hsq : sqrt (b : ℝ) ^ 2 = b := sq_sqrt hb0.le
    have hρb : exp (8 / (3 * T)) ^ b ≤ (ρ ^ 2) ^ b * exp (15 / 16) ^ b := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (exp_pos _).le
      have : exp (15 / 16 - 8 / (3 * T)) = exp (15 / 16) / exp (8 / (3 * T)) := exp_sub _ _
      rw [this, mul_div_assoc', le_div_iff₀ (exp_pos _)] at hρ
      linarith
    obtain ⟨n, rfl⟩ : ∃ n, b = n + 6 := ⟨b - 6, by omega⟩
    have hT2 : ((T : ℝ) ^ 2) ^ (n + 6 - 6) = (T : ℝ) ^ (2 * n) := by
      rw [show n + 6 - 6 = n by omega, ← pow_mul]
    rw [hT2] at hX
    have hS2 : S ^ 2 = exp 1 ^ 2 * ((n + 6 : ℕ) : ℝ) * (ρ ^ 2) ^ (n + 6) /
        ((T : ℝ) ^ (2 * n) * u ^ 6) := by
      rw [hS, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, hsq]
      field_simp
      ring
    rw [hS2]
    calc exp 1 ^ 2 * ((n + 6 : ℕ) : ℝ) * exp (2 * sqrt ((a : ℝ) * (n + 6 : ℕ)) /
          (((a : ℝ) + (n + 6 : ℕ)) * (3 / (4 * ((n + 6 : ℕ) : ℝ)))))
        ≤ exp 1 ^ 2 * ((n + 6 : ℕ) : ℝ) * ((ρ ^ 2) ^ (n + 6) * exp (15 / 16) ^ (n + 6)) :=
          mul_le_mul_of_nonneg_left (hE.trans hρb) (by positivity)
      _ = exp 1 ^ 2 * ((n + 6 : ℕ) : ℝ) * (ρ ^ 2) ^ (n + 6) / ((T : ℝ) ^ (2 * n) * u ^ 6) *
            (u ^ 6 * (T : ℝ) ^ (2 * n) * exp (15 / 16) ^ (n + 6)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hX (by positivity)
  have h := far_slice a b d ha (by omega) hz hα hαβ le_rfl hσ0 hσ (by positivity) hSX
  refine le_trans ?_ h
  rw [neg_le_neg_iff]
  have hS0 : 0 ≤ S := by positivity
  have hMz : 0 ≤ Mr a b * z / 2 * S := by have := (Mr_pos a b).le; positivity
  calc Mr a b * z / 2 * S * ((π ^ 3 - (π / (2 * b)) ^ 3) / 3)
      ≤ Mr a b * z / 2 * S * (π ^ 3 / 3) := by
        apply mul_le_mul_of_nonneg_left _ hMz
        have : 0 ≤ (π / (2 * b)) ^ 3 := by positivity
        linarith
    _ = _ := by
        rw [hS, hu, div_pow (ρ : ℝ)]
        field_simp
        ring

end JinNebel.Analytic
