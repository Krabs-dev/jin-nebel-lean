import JinNebel.Analytic.Slices

/-!
# §5, step 6: numerical comparisons

All constants are rational after `π ∈ (3.14, 3.15)`, `e < 2.7183`, `√b ≤ r`.
* `num_unif` (`b ≥ 36`): the tails are below `(32/5) K / b^{3/2}` (decay `b^k q^b` from `b = 36`);
* `num_elong` (`11 ≤ b ≤ 35`): same, from a rational inequality checked by `norm_num` per `b`.
-/

namespace JinNebel.Analytic

open Real Finset

theorem b_sin_ge {y b : ℝ} (hb : 0 < b) (hy : 0 ≤ y) : y - y ^ 3 / (6 * b ^ 2) ≤ b * sin (y / b) := by
  have h := sin_ge_sub_cube (x := y / b) (by positivity)
  have e : y - y ^ 3 / (6 * b ^ 2) = b * (y / b - (y / b) ^ 3 / 6) := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h hb.le

theorem exp_one_lt' : exp 1 < 27183 / 10000 := by
  have := exp_one_lt_d9; norm_num at this ⊢; linarith

/-- `exp(m/n) ≤ r` from `e^m ≤ r^n`. -/
theorem exp_div_le {m n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) (h : (27183 / 10000 : ℝ) ^ m ≤ r ^ n) :
    exp ((m : ℝ) / n) ≤ r := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : exp ((m : ℝ) / n) ^ n = exp 1 ^ m := by
    rw [← exp_nat_mul, ← exp_nat_mul]; congr 1; field_simp
  have h2 : exp 1 ^ m ≤ (27183 / 10000 : ℝ) ^ m := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt'.le m
  rw [← pow_le_pow_iff_left₀ (exp_pos _).le hr hn.ne', h1]
  exact h2.trans h

/-- `b^k q^b` decreases from `b = 36` (`k ≤ 5`, `q ≤ 7/10`). -/
theorem decay (k : ℕ) (hk : k ≤ 5) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 7 / 10) :
    ∀ b : ℕ, 36 ≤ b → (b : ℝ) ^ k * q ^ b ≤ 36 ^ k * q ^ 36 := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    refine le_trans ?_ ih
    have hn' : (36 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : ((n : ℝ) + 1) ^ k ≤ (37 / 36) ^ k * (n : ℝ) ^ k := by
      rw [← mul_pow]; apply pow_le_pow_left₀ (by positivity); linarith
    have h2 : (37 / 36 : ℝ) ^ k ≤ (37 / 36) ^ 5 := pow_le_pow_right₀ (by norm_num) hk
    have h3 : ((n : ℝ) + 1) ^ k * q ≤ (n : ℝ) ^ k := by
      have : (37 / 36 : ℝ) ^ 5 * (7 / 10) ≤ 1 := by norm_num
      calc ((n : ℝ) + 1) ^ k * q ≤ (37 / 36) ^ 5 * (n : ℝ) ^ k * (7 / 10) :=
            mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))) hq hq0 (by positivity)
        _ = ((37 / 36 : ℝ) ^ 5 * (7 / 10)) * (n : ℝ) ^ k := by ring
        _ ≤ 1 * (n : ℝ) ^ k := mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := one_mul _
    push_cast
    calc ((n : ℝ) + 1) ^ k * q ^ (n + 1) = (((n : ℝ) + 1) ^ k * q) * q ^ n := by ring
      _ ≤ (n : ℝ) ^ k * q ^ n := mul_le_mul_of_nonneg_right h3 (by positivity)

theorem K_mono {b : ℝ} (hb : 36 ≤ b) :
    (1 - 2 / (3 * 36 : ℝ)) ^ 2 * (1 - 2 / 36) ≤ (1 - 2 / (3 * b)) ^ 2 * (1 - 2 / b) := by
  have h1 : 1 - 2 / (3 * 36 : ℝ) ≤ 1 - 2 / (3 * b) := by
    have : 2 / (3 * b) ≤ 2 / (3 * 36) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have h2 : 1 - 2 / (36 : ℝ) ≤ 1 - 2 / b := by
    have : 2 / b ≤ 2 / 36 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb
    linarith
  have h0 : (0 : ℝ) ≤ 1 - 2 / (3 * 36) := by norm_num
  exact mul_le_mul (pow_le_pow_left₀ h0 h1 2) h2 (by norm_num) (by positivity)

/-- **Numerics, uniform case** (`b ≥ 36`). -/
theorem num_unif (b : ℕ) (hb : 36 ≤ b) :
    (6 * π + 72 / (π * b)) / ((1 / 2) ^ 2 * b) * (2 / 3 : ℝ) ^ b + 4 * π ^ 3 * (2 / 3 : ℝ) ^ (b - 4) +
      4 / 3 * exp 1 * sqrt b * (7 / 10 : ℝ) ^ b * ((2 ^ 3 - 1 ^ 3) * π ^ 3) +
      4 / 3 * exp 1 * sqrt b * (3 / 5 : ℝ) ^ b * ((4 ^ 3 - 2 ^ 3) * π ^ 3) +
      4 / 3 * exp 1 * sqrt b * (5 / 9 : ℝ) ^ b * ((8 ^ 3 - 4 ^ 3) * π ^ 3) +
      4 / 3 * exp 1 * sqrt b * (10 / 19 : ℝ) ^ b * (((b : ℝ) ^ 3 - 8 ^ 3) * π ^ 3) ≤
    32 / 5 * ((1 - 2 / (3 * (b : ℝ))) ^ 2 * (1 - 2 / (b : ℝ))) / sqrt b ^ 3 := by
  have hb' : (36 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  set s := sqrt (b : ℝ) with hs
  have hs2 : s ^ 2 = b := sq_sqrt hb0.le
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hs6 : 6 ≤ s := by nlinarith
  have hsb : s ≤ b / 6 := by nlinarith
  have hs3 : 0 < s ^ 3 := by positivity
  rw [le_div_iff₀ hs3]
  have hpi1 : (314 / 100 : ℝ) < π := by have := pi_gt_d2; norm_num at this ⊢; linarith
  have hpi2 : π < 315 / 100 := by have := pi_lt_d2; norm_num at this ⊢; linarith
  have hpi2' : π ≤ 315 / 100 := hpi2.le
  have he := exp_one_lt'
  have he' : exp 1 ≤ 27183 / 10000 := he.le
  have he0 := exp_pos 1
  -- the individual terms
  have q23 : (2 / 3 : ℝ) ^ b = (2 / 3) ^ (b - 4) * (16 / 81) := by
    rw [show (16 / 81 : ℝ) = (2 / 3) ^ 4 by norm_num, ← pow_add, show b - 4 + 4 = b by omega]
  have hπ3 : π ^ 3 ≤ (315 / 100) ^ 3 := pow_le_pow_left₀ pi_pos.le hpi2.le 3
  have hd1 := decay 1 (by norm_num) (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num) b hb
  have hd2 := decay 2 (by norm_num) (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num) b hb
  have hd3 := decay 2 (by norm_num) (by norm_num : (0 : ℝ) ≤ 7 / 10) (by norm_num) b hb
  have hd4 := decay 2 (by norm_num) (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num) b hb
  have hd5 := decay 2 (by norm_num) (by norm_num : (0 : ℝ) ≤ 5 / 9) (by norm_num) b hb
  have hd6 := decay 5 (by norm_num) (by norm_num : (0 : ℝ) ≤ 10 / 19) (by norm_num) b hb
  have t1 : (6 * π + 72 / (π * b)) / ((1 / 2) ^ 2 * b) * (2 / 3 : ℝ) ^ b * s ^ 3 ≤
      4 * (6 * (315 / 100) + 72 / ((314 / 100) * 36)) / 6 * (36 * (2 / 3 : ℝ) ^ 36) := by
    have e : (6 * π + 72 / (π * b)) / ((1 / 2) ^ 2 * b) * (2 / 3 : ℝ) ^ b * s ^ 3 =
        4 * (6 * π + 72 / (π * b)) * s * (2 / 3 : ℝ) ^ b := by
      rw [show s ^ 3 = s ^ 2 * s by ring, hs2]; field_simp; ring
    rw [e]
    have hA : 6 * π + 72 / (π * b) ≤ 6 * (315 / 100) + 72 / ((314 / 100) * 36) := by
      have : 72 / (π * b) ≤ 72 / ((314 / 100) * 36) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
      linarith
    have hA0 : 0 ≤ 6 * π + 72 / (π * b) := by positivity
    calc 4 * (6 * π + 72 / (π * b)) * s * (2 / 3 : ℝ) ^ b
        ≤ 4 * (6 * (315 / 100) + 72 / ((314 / 100) * 36)) * (b / 6) * (2 / 3 : ℝ) ^ b := by gcongr
      _ = 4 * (6 * (315 / 100) + 72 / ((314 / 100) * 36)) / 6 * ((b : ℝ) ^ 1 * (2 / 3 : ℝ) ^ b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa using hd1) (by norm_num)
  have t2 : 4 * π ^ 3 * (2 / 3 : ℝ) ^ (b - 4) * s ^ 3 ≤
      4 * (315 / 100) ^ 3 * (81 / 16) / 6 * (36 ^ 2 * (2 / 3 : ℝ) ^ 36) := by
    have hs3b : s ^ 3 ≤ (b : ℝ) ^ 2 / 6 := by
      rw [show s ^ 3 = s ^ 2 * s by ring, hs2]
      calc (b : ℝ) * s ≤ b * (b / 6) := mul_le_mul_of_nonneg_left hsb hb0.le
        _ = _ := by ring
    have e : (2 / 3 : ℝ) ^ (b - 4) = (81 / 16) * (2 / 3) ^ b := by rw [q23]; ring
    rw [e]
    calc 4 * π ^ 3 * ((81 / 16) * (2 / 3 : ℝ) ^ b) * s ^ 3
        ≤ 4 * (315 / 100) ^ 3 * ((81 / 16) * (2 / 3 : ℝ) ^ b) * ((b : ℝ) ^ 2 / 6) := by gcongr
      _ = 4 * (315 / 100) ^ 3 * (81 / 16) / 6 * ((b : ℝ) ^ 2 * (2 / 3 : ℝ) ^ b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd2 (by norm_num)
  have tq : ∀ (q c : ℝ), 0 ≤ q → 0 ≤ c → (b : ℝ) ^ 2 * q ^ b ≤ 36 ^ 2 * q ^ 36 →
      4 / 3 * exp 1 * s * q ^ b * (c * π ^ 3) * s ^ 3 ≤
        4 / 3 * (27183 / 10000) * c * (315 / 100) ^ 3 * (36 ^ 2 * q ^ 36) := by
    intro q c hq hc hd
    have e : 4 / 3 * exp 1 * s * q ^ b * (c * π ^ 3) * s ^ 3 =
        4 / 3 * exp 1 * c * π ^ 3 * ((b : ℝ) ^ 2 * q ^ b) := by
      have : 4 / 3 * exp 1 * s * q ^ b * (c * π ^ 3) * s ^ 3 =
          4 / 3 * exp 1 * c * π ^ 3 * ((s ^ 2) ^ 2 * q ^ b) := by ring
      rw [this, hs2]
    rw [e]
    have : 0 ≤ (b : ℝ) ^ 2 * q ^ b := by positivity
    calc 4 / 3 * exp 1 * c * π ^ 3 * ((b : ℝ) ^ 2 * q ^ b)
        ≤ 4 / 3 * (27183 / 10000) * c * (315 / 100) ^ 3 * ((b : ℝ) ^ 2 * q ^ b) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  have t3 := tq (7 / 10) (2 ^ 3 - 1 ^ 3) (by norm_num) (by norm_num) hd3
  have t4 := tq (3 / 5) (4 ^ 3 - 2 ^ 3) (by norm_num) (by norm_num) hd4
  have t5 := tq (5 / 9) (8 ^ 3 - 4 ^ 3) (by norm_num) (by norm_num) hd5
  have t6 : 4 / 3 * exp 1 * s * (10 / 19 : ℝ) ^ b * (((b : ℝ) ^ 3 - 8 ^ 3) * π ^ 3) * s ^ 3 ≤
      4 / 3 * (27183 / 10000) * (315 / 100) ^ 3 * (36 ^ 5 * (10 / 19 : ℝ) ^ 36) := by
    have e : 4 / 3 * exp 1 * s * (10 / 19 : ℝ) ^ b * (((b : ℝ) ^ 3 - 8 ^ 3) * π ^ 3) * s ^ 3 =
        4 / 3 * exp 1 * π ^ 3 * (((b : ℝ) ^ 3 - 8 ^ 3) * (b : ℝ) ^ 2 * (10 / 19 : ℝ) ^ b) := by
      have : 4 / 3 * exp 1 * s * (10 / 19 : ℝ) ^ b * (((b : ℝ) ^ 3 - 8 ^ 3) * π ^ 3) * s ^ 3 =
          4 / 3 * exp 1 * π ^ 3 * (((b : ℝ) ^ 3 - 8 ^ 3) * (s ^ 2) ^ 2 * (10 / 19 : ℝ) ^ b) := by ring
      rw [this, hs2]
    rw [e]
    have hb3 : 0 ≤ (b : ℝ) ^ 3 - 8 ^ 3 := by nlinarith
    have h5 : ((b : ℝ) ^ 3 - 8 ^ 3) * (b : ℝ) ^ 2 * (10 / 19 : ℝ) ^ b ≤ (b : ℝ) ^ 5 * (10 / 19 : ℝ) ^ b := by
      have : ((b : ℝ) ^ 3 - 8 ^ 3) * (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 5 := by nlinarith [pow_pos hb0 2]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h0 : 0 ≤ ((b : ℝ) ^ 3 - 8 ^ 3) * (b : ℝ) ^ 2 * (10 / 19 : ℝ) ^ b := by positivity
    calc 4 / 3 * exp 1 * π ^ 3 * (((b : ℝ) ^ 3 - 8 ^ 3) * (b : ℝ) ^ 2 * (10 / 19 : ℝ) ^ b)
        ≤ 4 / 3 * (27183 / 10000) * (315 / 100) ^ 3 * (((b : ℝ) ^ 3 - 8 ^ 3) * (b : ℝ) ^ 2 * (10 / 19 : ℝ) ^ b) := by
          gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (h5.trans hd6) (by norm_num)
  have hK := K_mono hb'
  have hfin : 4 * (6 * (315 / 100) + 72 / ((314 / 100) * 36)) / 6 * (36 * (2 / 3 : ℝ) ^ 36) +
      4 * (315 / 100) ^ 3 * (81 / 16) / 6 * (36 ^ 2 * (2 / 3 : ℝ) ^ 36) +
      4 / 3 * (27183 / 10000) * (2 ^ 3 - 1 ^ 3) * (315 / 100) ^ 3 * (36 ^ 2 * (7 / 10 : ℝ) ^ 36) +
      4 / 3 * (27183 / 10000) * (4 ^ 3 - 2 ^ 3) * (315 / 100) ^ 3 * (36 ^ 2 * (3 / 5 : ℝ) ^ 36) +
      4 / 3 * (27183 / 10000) * (8 ^ 3 - 4 ^ 3) * (315 / 100) ^ 3 * (36 ^ 2 * (5 / 9 : ℝ) ^ 36) +
      4 / 3 * (27183 / 10000) * (315 / 100) ^ 3 * (36 ^ 5 * (10 / 19 : ℝ) ^ 36) ≤
      32 / 5 * ((1 - 2 / (3 * 36 : ℝ)) ^ 2 * (1 - 2 / 36)) := by norm_num
  have e : ((6 * π + 72 / (π * b)) / ((1 / 2) ^ 2 * b) * (2 / 3 : ℝ) ^ b + 4 * π ^ 3 * (2 / 3 : ℝ) ^ (b - 4) +
      4 / 3 * exp 1 * s * (7 / 10 : ℝ) ^ b * ((2 ^ 3 - 1 ^ 3) * π ^ 3) +
      4 / 3 * exp 1 * s * (3 / 5 : ℝ) ^ b * ((4 ^ 3 - 2 ^ 3) * π ^ 3) +
      4 / 3 * exp 1 * s * (5 / 9 : ℝ) ^ b * ((8 ^ 3 - 4 ^ 3) * π ^ 3) +
      4 / 3 * exp 1 * s * (10 / 19 : ℝ) ^ b * (((b : ℝ) ^ 3 - 8 ^ 3) * π ^ 3)) * s ^ 3 =
      (6 * π + 72 / (π * b)) / ((1 / 2) ^ 2 * b) * (2 / 3 : ℝ) ^ b * s ^ 3 +
      4 * π ^ 3 * (2 / 3 : ℝ) ^ (b - 4) * s ^ 3 +
      4 / 3 * exp 1 * s * (7 / 10 : ℝ) ^ b * ((2 ^ 3 - 1 ^ 3) * π ^ 3) * s ^ 3 +
      4 / 3 * exp 1 * s * (3 / 5 : ℝ) ^ b * ((4 ^ 3 - 2 ^ 3) * π ^ 3) * s ^ 3 +
      4 / 3 * exp 1 * s * (5 / 9 : ℝ) ^ b * ((8 ^ 3 - 4 ^ 3) * π ^ 3) * s ^ 3 +
      4 / 3 * exp 1 * s * (10 / 19 : ℝ) ^ b * (((b : ℝ) ^ 3 - 8 ^ 3) * π ^ 3) * s ^ 3 := by ring
  rw [e]
  linarith

end JinNebel.Analytic

namespace JinNebel.Analytic

open Real Finset

/-- **Numerics, elongated case**, reduced to a rational inequality. -/
theorem num_elong (b T : ℕ) (hb : 11 ≤ b) {ρ r : ℝ} (hr0 : 0 ≤ r) (hr : (b : ℝ) ≤ r ^ 2) (hρ0 : 0 ≤ ρ)
    (hrat : 256 / 225 * r * (6 * (315 / 100) + 72 / ((314 / 100) * b)) * (2 / 3 : ℝ) ^ b +
      r * b * (8 ^ 3 / 2 * (3 / 10 : ℝ) ^ b * (1 / 3 + 1 / ((b : ℝ) - 3))) +
      27183 / 10000 / 6 * (315 / 100) ^ 3 * (b : ℝ) ^ 5 * (T : ℝ) ^ 6 * (ρ / T) ^ b ≤
      32 / 5 * ((1 - 2 / (3 * (b : ℝ))) ^ 2 * (1 - 2 / (b : ℝ)))) :
    (6 * π + 72 / (π * b)) / ((15 / 16) ^ 2 * b) * (2 / 3 : ℝ) ^ b +
      8 ^ 3 / 2 * (3 / 10 : ℝ) ^ b * (1 / 3 + 1 / ((b : ℝ) - 3)) +
      exp 1 / 6 * π ^ 3 * sqrt b * (b : ℝ) ^ 3 * (T : ℝ) ^ 6 * (ρ / T) ^ b ≤
    32 / 5 * ((1 - 2 / (3 * (b : ℝ))) ^ 2 * (1 - 2 / (b : ℝ))) / sqrt b ^ 3 := by
  have hb' : (11 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  set s := sqrt (b : ℝ) with hs
  have hs2 : s ^ 2 = b := sq_sqrt hb0.le
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hsr : s ≤ r := by rw [hs, sqrt_le_left hr0]; exact hr
  have hs3 : 0 < s ^ 3 := by
    have : 0 < s := sqrt_pos.mpr hb0
    positivity
  rw [le_div_iff₀ hs3]
  have hpi1 : (314 / 100 : ℝ) < π := by have := pi_gt_d2; norm_num at this ⊢; linarith
  have hpi2 : π < 315 / 100 := by have := pi_lt_d2; norm_num at this ⊢; linarith
  have hpi2' : π ≤ 315 / 100 := hpi2.le
  have he' : exp 1 ≤ 27183 / 10000 := exp_one_lt'.le
  have hb3 : 0 < (b : ℝ) - 3 := by linarith
  have t1 : (6 * π + 72 / (π * b)) / ((15 / 16) ^ 2 * b) * (2 / 3 : ℝ) ^ b * s ^ 3 ≤
      256 / 225 * r * (6 * (315 / 100) + 72 / ((314 / 100) * b)) * (2 / 3 : ℝ) ^ b := by
    have e : (6 * π + 72 / (π * b)) / ((15 / 16) ^ 2 * b) * (2 / 3 : ℝ) ^ b * s ^ 3 =
        256 / 225 * s * (6 * π + 72 / (π * b)) * (2 / 3 : ℝ) ^ b := by
      rw [show s ^ 3 = s ^ 2 * s by ring, hs2]; field_simp; ring
    rw [e]
    have hA : 6 * π + 72 / (π * b) ≤ 6 * (315 / 100) + 72 / ((314 / 100) * b) := by
      have : 72 / (π * b) ≤ 72 / ((314 / 100) * b) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      linarith
    have hA0 : 0 ≤ 6 * π + 72 / (π * b) := by have := pi_pos; positivity
    gcongr
  have t2 : 8 ^ 3 / 2 * (3 / 10 : ℝ) ^ b * (1 / 3 + 1 / ((b : ℝ) - 3)) * s ^ 3 ≤
      r * b * (8 ^ 3 / 2 * (3 / 10 : ℝ) ^ b * (1 / 3 + 1 / ((b : ℝ) - 3))) := by
    have e : s ^ 3 = s * b := by rw [show s ^ 3 = s ^ 2 * s by ring, hs2]; ring
    rw [e]
    have h0 : 0 ≤ 8 ^ 3 / 2 * (3 / 10 : ℝ) ^ b * (1 / 3 + 1 / ((b : ℝ) - 3)) := by positivity
    have : s * b ≤ r * b := mul_le_mul_of_nonneg_right hsr hb0.le
    nlinarith
  have t3 : exp 1 / 6 * π ^ 3 * s * (b : ℝ) ^ 3 * (T : ℝ) ^ 6 * (ρ / T) ^ b * s ^ 3 ≤
      27183 / 10000 / 6 * (315 / 100) ^ 3 * (b : ℝ) ^ 5 * (T : ℝ) ^ 6 * (ρ / T) ^ b := by
    have e : exp 1 / 6 * π ^ 3 * s * (b : ℝ) ^ 3 * (T : ℝ) ^ 6 * (ρ / T) ^ b * s ^ 3 =
        exp 1 / 6 * π ^ 3 * (b : ℝ) ^ 5 * (T : ℝ) ^ 6 * (ρ / T) ^ b := by
      have : exp 1 / 6 * π ^ 3 * s * (b : ℝ) ^ 3 * (T : ℝ) ^ 6 * (ρ / T) ^ b * s ^ 3 =
          exp 1 / 6 * π ^ 3 * ((s ^ 2) ^ 2 * (b : ℝ) ^ 3) * (T : ℝ) ^ 6 * (ρ / T) ^ b := by ring
      rw [this, hs2]; ring
    rw [e]
    have := pi_pos
    gcongr
  have e : ((6 * π + 72 / (π * b)) / ((15 / 16) ^ 2 * b) * (2 / 3 : ℝ) ^ b +
      8 ^ 3 / 2 * (3 / 10 : ℝ) ^ b * (1 / 3 + 1 / ((b : ℝ) - 3)) +
      exp 1 / 6 * π ^ 3 * s * (b : ℝ) ^ 3 * (T : ℝ) ^ 6 * (ρ / T) ^ b) * s ^ 3 =
      (6 * π + 72 / (π * b)) / ((15 / 16) ^ 2 * b) * (2 / 3 : ℝ) ^ b * s ^ 3 +
      8 ^ 3 / 2 * (3 / 10 : ℝ) ^ b * (1 / 3 + 1 / ((b : ℝ) - 3)) * s ^ 3 +
      exp 1 / 6 * π ^ 3 * s * (b : ℝ) ^ 3 * (T : ℝ) ^ 6 * (ρ / T) ^ b * s ^ 3 := by ring
  rw [e]
  linarith

/-- `b sin(y/b) ≥ c`-type lower bound used for the slices. -/
theorem sin_lb {y c b : ℝ} (hb : 0 < b) (hy : 0 ≤ y) (h : c ≤ y - y ^ 3 / (6 * b ^ 2)) :
    c / b ≤ sin (y / b) := by
  rw [div_le_iff₀ hb, mul_comm]
  exact h.trans (b_sin_ge hb hy)

theorem rho_ok (T : ℕ) {ρ : ℝ} (hx : 0 ≤ 15 / 16 - 8 / (3 * (T : ℝ)))
    (h : 1 ≤ ρ ^ 2 * ∑ i ∈ range 5, (15 / 16 - 8 / (3 * (T : ℝ))) ^ i / (i.factorial : ℝ)) :
    1 ≤ ρ ^ 2 * exp (15 / 16 - 8 / (3 * (T : ℝ))) :=
  h.trans (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg hx 5) (sq_nonneg ρ))

end JinNebel.Analytic
