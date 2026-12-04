import JinNebel.Analytic.Extract

/-!
# §5, step 5b: lower bound on `M = C(N, b)` and the far bound on `Ψ_G`

* `N!/a! ≥ N^N e^{-b}/a^a` (growth of `n! eⁿ/nⁿ`), `b! ≤ e√b (b/e)^b` (Stirling, Mathlib);
  hence `M ≥ X/(e√b)` with `X = N^N/(a^a b^b)`.
* `Psi_extract` with `r² = b/a` : `Ψ_G(t)² ≤ X exp(2√(ab)/(N sin(t/2)))`.
-/

namespace JinNebel.Analytic

open Real Finset

/-- `Q n = n! eⁿ / nⁿ` is nondecreasing. -/
theorem fact_exp_step (n : ℕ) :
    (n.factorial : ℝ) * exp n / (n : ℝ) ^ n ≤ ((n + 1).factorial : ℝ) * exp (n + 1) / ((n : ℝ) + 1) ^ (n + 1) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpow : ((n : ℝ) + 1) ^ n ≤ exp 1 * (n : ℝ) ^ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 : (n : ℝ) + 1 ≤ (n : ℝ) * exp (1 / n) := by
        have := add_one_le_exp (1 / (n : ℝ))
        rw [show (n : ℝ) + 1 = n * (1 / n + 1) by field_simp; ring]
        exact mul_le_mul_of_nonneg_left this hn'.le
      calc ((n : ℝ) + 1) ^ n ≤ ((n : ℝ) * exp (1 / n)) ^ n := pow_le_pow_left₀ hn1.le h1 n
        _ = exp 1 * (n : ℝ) ^ n := by
          rw [mul_pow, ← exp_nat_mul, mul_one_div_cancel hn'.ne', mul_comm]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.factorial_succ, Nat.cast_mul, exp_add,
    pow_succ]
  push_cast
  have he : 0 < exp (n : ℝ) := exp_pos _
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ n.factorial * exp n * ((n : ℝ) + 1))
  linarith

theorem fact_exp_mono (a : ℕ) : ∀ b : ℕ,
    (a.factorial : ℝ) * exp a / (a : ℝ) ^ a ≤ ((a + b).factorial : ℝ) * exp ((a + b : ℕ) : ℝ) / ((a + b : ℕ) : ℝ) ^ (a + b)
  | 0 => by simp
  | b + 1 => by
    refine (fact_exp_mono a b).trans ?_
    have := fact_exp_step (a + b)
    rw [show a + (b + 1) = a + b + 1 by ring]
    push_cast at this ⊢
    exact this

/-- Stirling (Mathlib): `n! ≤ e √n (n/e)^n` for `n ≥ 1`. -/
theorem factorial_le_stirling (n : ℕ) (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ exp 1 * sqrt n * ((n : ℝ) / exp 1) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  rw [Stirling.stirlingSeq] at h
  have hpos : 0 < sqrt (2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1) := by positivity
  rw [div_le_iff₀ hpos] at h
  have hs : sqrt (2 * ((m + 1 : ℕ) : ℝ)) = sqrt 2 * sqrt ((m + 1 : ℕ) : ℝ) := sqrt_mul (by norm_num) _
  rw [hs] at h
  have h2 : sqrt 2 ≠ 0 := by positivity
  calc ((m + 1).factorial : ℝ) ≤ exp 1 / sqrt 2 * (sqrt 2 * sqrt ((m + 1 : ℕ) : ℝ) *
        (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1)) := h
    _ = _ := by field_simp

/-- `X = N^N/(a^a b^b)`. -/
noncomputable def Xab (a b : ℕ) : ℝ := ((a : ℝ) + b) ^ (a + b) / ((a : ℝ) ^ a * (b : ℝ) ^ b)

theorem Mr_eq (a b : ℕ) : Mr a b = ((a + b).factorial : ℝ) / (a.factorial * b.factorial) := by
  induction b with
  | zero =>
    have : (0 : ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
    simp [Mr, this.ne']
  | succ b ih =>
    rw [Mr, prod_range_succ, ← Mr, ih, ← add_assoc, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp

/-- `M ≥ X/(e√b)`. -/
theorem Mr_lower (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Xab a b ≤ exp 1 * sqrt b * Mr a b := by
  have hQ := fact_exp_mono a b
  have hS := factorial_le_stirling b hb
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [Mr_eq, Xab]
  push_cast at hQ ⊢
  have hfa : (0 : ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
  have hfb : (0 : ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
  have hN : (0 : ℝ) < a + b := by positivity
  rw [exp_add] at hQ
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hQ
  -- hQ : a! e^a (N^N) ≤ N! e^a e^b a^a
  rw [show exp 1 * sqrt b * (((a + b).factorial : ℝ) / (a.factorial * b.factorial)) =
      exp 1 * sqrt b * (a + b).factorial / (a.factorial * b.factorial) by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hS' : (b.factorial : ℝ) * exp b ≤ exp 1 * sqrt b * (b : ℝ) ^ b := by
    have e1 : ((b : ℝ) / exp 1) ^ b = (b : ℝ) ^ b / exp b := by
      rw [div_pow, ← exp_nat_mul, mul_one]
    rw [e1] at hS
    have := exp_pos (b : ℝ)
    rw [mul_div_assoc', le_div_iff₀ this] at hS
    linarith
  have hea := exp_pos (a : ℝ)
  -- multiply hQ by b! e^b ≤ e√b b^b
  have h1 : (a.factorial : ℝ) * exp a * ((a : ℝ) + b) ^ (a + b) * (b.factorial * exp b) ≤
      ((a + b).factorial : ℝ) * (exp a * exp b) * (a : ℝ) ^ a * (exp 1 * sqrt b * (b : ℝ) ^ b) := by
    calc _ ≤ ((a + b).factorial : ℝ) * (exp a * exp b) * (a : ℝ) ^ a * (b.factorial * exp b) :=
          mul_le_mul_of_nonneg_right hQ (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hS' (by positivity)
  have heb := exp_pos (b : ℝ)
  have : ((a : ℝ) + b) ^ (a + b) * (a.factorial * b.factorial) * (exp a * exp b) ≤
      exp 1 * sqrt b * (a + b).factorial * ((a : ℝ) ^ a * (b : ℝ) ^ b) * (exp a * exp b) := by
    linarith [h1]
  exact le_of_mul_le_mul_right this (by positivity)

/-- Far bound: `Ψ_G(t)² ≤ X exp(2√(ab)/(N sin(t/2)))` for `0 < t ≤ π`. -/
theorem Psi_far (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) {t : ℝ} (ht0 : 0 < t) (htπ : t ≤ π) :
    (Psi (a * b) (G a b) t) ^ 2 ≤
      Xab a b * exp (2 * sqrt ((a : ℝ) * b) / (((a : ℝ) + b) * sin (t / 2))) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set r := sqrt ((b : ℝ) / a) with hr
  have hr0 : 0 < r := sqrt_pos.mpr (by positivity)
  have hr2 : r ^ 2 = (b : ℝ) / a := sq_sqrt (by positivity)
  have h := Psi_extract a b ht0 htπ hr0
  rw [hr2] at h
  have e1 : 1 + (b : ℝ) / a = ((a : ℝ) + b) / a := by field_simp
  have e2 : 2 * r / ((1 + (b : ℝ) / a) * sin (t / 2)) =
      2 * sqrt ((a : ℝ) * b) / (((a : ℝ) + b) * sin (t / 2)) := by
    rw [e1, hr, sqrt_div' _ ha'.le]
    have hsa : sqrt (a : ℝ) ≠ 0 := (sqrt_pos.mpr ha').ne'
    have hsa2 : sqrt (a : ℝ) * sqrt a = a := mul_self_sqrt ha'.le
    rw [sqrt_mul ha'.le]
    field_simp
    rw [sq_sqrt ha'.le]
  rw [e2, pow_mul, hr2, e1] at h
  have hX : ((((a : ℝ) + b) / a) ^ (a + b)) = Xab a b * ((b : ℝ) / a) ^ b := by
    rw [Xab, div_pow, div_pow]
    field_simp
    ring
  rw [hX] at h
  have hp : 0 < ((b : ℝ) / a) ^ b := by positivity
  nlinarith [exp_pos (2 * sqrt ((a : ℝ) * b) / (((a : ℝ) + b) * sin (t / 2)))]

end JinNebel.Analytic
