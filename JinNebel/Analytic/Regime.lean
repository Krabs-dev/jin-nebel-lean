import JinNebel.Analytic.Numerics
import JinNebel.Analytic.Diff
import JinNebel.Main

/-!
# §5: assembly — `FourierRegime`

For `ab < 2k ≤ ab + d`, `z = (d+ab+1)/2 - k ∈ [1/2, d/2]` and `dl((1+q^d)G) k = (4/π) ∫_0^π fI`.
The integral is split at `t0, π/(a+1), 2π/N`, then `π/b, 2π/b, 4π/b, 8π/b` (uniform, `b ≥ 36`) or
`π/(2b)` (elongated, `11 ≤ b ≤ 35`, `a ≥ thr b`, i.e. `N ≥ T² b`).
-/

namespace JinNebel.Analytic

open Real Finset MeasureTheory

theorem split_adj (f : ℝ → ℝ) (hf : Continuous f) (x y w : ℝ) :
    ∫ t in x..w, f t = (∫ t in x..y, f t) + ∫ t in y..w, f t :=
  (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)).symm

/-- Positive arc plus the nonnegative stretch `[t0, π/(a+1)]`. -/
theorem head_lower (a b d : ℕ) {z : ℝ} (ha : 1 ≤ a) (hb : 4 ≤ b) (hba : b ≤ a) (hd : d ≤ a + 1)
    (hz0 : 0 ≤ z) (hz : 2 * z ≤ d) :
    Mr a b * z * (32 / 5) * ((1 - 2 / (3 * (b : ℝ))) ^ 2 * (1 - 2 / (b : ℝ))) /
        (((a : ℝ) + b) ^ 3 * sqrt b ^ 3) ≤
      ∫ t in (0 : ℝ)..π / ((a : ℝ) + 1), fI a b d z t := by
  have hb' : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hβ : 2 ≤ sqrt (b : ℝ) := by
    rw [show (2 : ℝ) = sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt hb'
  have ht0p : 4 / (((a : ℝ) + b) * sqrt b) ≤ π / ((a : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := pi_gt_three
    have h1 : (a : ℝ) + 1 ≤ a + b := by linarith
    have h2 : 4 ≤ π * sqrt b := by nlinarith
    have h3 := mul_le_mul h2 h1 (by positivity) (by positivity)
    nlinarith
  rw [split_adj _ (continuous_fI a b d z) 0 (4 / (((a : ℝ) + b) * sqrt b))]
  have h1 := pos_arc a b d ha hb hd hz0 hz
  have h2 : 0 ≤ ∫ t in 4 / (((a : ℝ) + b) * sqrt b)..π / ((a : ℝ) + 1), fI a b d z t :=
    intervalIntegral.integral_nonneg ht0p fun t ht =>
      arc_nonneg a b d ha (by omega) (by omega) hd hz0 hz ((by positivity : (0 : ℝ) ≤ _).trans ht.1) ht.2
  linarith

/-- **Uniform case**, `b ≥ 36`. -/
theorem fourier_unif (a b d : ℕ) {z : ℝ} (ha : 1 ≤ a) (hb : 36 ≤ b) (hba : b ≤ a) (hd : d ≤ a + 1)
    (hz0 : 0 ≤ z) (hz : 2 * z ≤ d) : 0 ≤ ∫ t in (0 : ℝ)..π, fI a b d z t := by
  have hb' : (36 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hpi1 : (314 / 100 : ℝ) < π := by have := pi_gt_d2; norm_num at this ⊢; linarith
  have hpi2 : π < 315 / 100 := by have := pi_lt_d2; norm_num at this ⊢; linarith
  have hf := continuous_fI a b d z
  have hH := head_lower a b d ha (by omega) hba hd hz0 hz
  have h1 := gauss_tail a b d (W := 1 / 2) ha (by omega) hba hz0 (by norm_num) (by
    have : (b : ℝ) ≤ a := by exact_mod_cast hba
    linarith)
  have h2 := unif_tail a b d (by omega) hba hz0
  have hσ : ∀ (l : ℕ) (c : ℝ), c ≤ l * π / 2 - (l * π / 2) ^ 3 / (6 * 36 ^ 2) →
      c / b ≤ sin (l * π / b / 2) := by
    intro l c hc
    rw [show (l : ℝ) * π / b / 2 = (l * π / 2) / b by ring]
    apply sin_lb hb0 (by positivity)
    refine hc.trans ?_
    have : (l * π / 2) ^ 3 / (6 * (b : ℝ) ^ 2) ≤ (l * π / 2) ^ 3 / (6 * 36 ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
    linarith
  have hσ' : ∀ (l : ℕ) (C : ℝ), 0 < C → 1 / C ≤ l * π / 2 - (l * π / 2) ^ 3 / (6 * 36 ^ 2) →
      1 / (C * b) ≤ sin (l * π / b / 2) := by
    intro l C hC h
    have := hσ l (1 / C) h
    rwa [div_div] at this
  have hπ3 : π ^ 3 ≤ (315 / 100) ^ 3 := pow_le_pow_left₀ pi_pos.le hpi2.le 3
  have s1 := unif_slice a b d ha (by omega) hba hz0 1 2 le_rfl (by norm_num) (by omega)
    (C := 2 / 3) (q := 7 / 10) (by norm_num) (by norm_num)
    (hσ' 1 _ (by norm_num) (by push_cast; nlinarith))
    (by have h := exp_div_le (m := 2) (n := 3) (by norm_num) (r := 49 / 25) (by norm_num) (by norm_num)
        norm_num at h ⊢; linarith)
  have s2 := unif_slice a b d ha (by omega) hba hz0 2 4 (by norm_num) (by norm_num) (by omega)
    (C := 1 / 3) (q := 3 / 5) (by norm_num) (by norm_num)
    (hσ' 2 _ (by norm_num) (by push_cast; nlinarith))
    (by have h := exp_div_le (m := 1) (n := 3) (by norm_num) (r := 36 / 25) (by norm_num) (by norm_num)
        norm_num at h ⊢; linarith)
  have s3 := unif_slice a b d ha (by omega) hba hz0 4 8 (by norm_num) (by norm_num) (by omega)
    (C := 1 / 5) (q := 5 / 9) (by norm_num) (by norm_num)
    (hσ' 4 _ (by norm_num) (by push_cast; nlinarith))
    (by have h := exp_div_le (m := 1) (n := 5) (by norm_num) (r := 100 / 81) (by norm_num) (by norm_num)
        norm_num at h ⊢; linarith)
  have s4 := unif_slice a b d ha (by omega) hba hz0 8 b (by norm_num) (by omega) le_rfl
    (C := 1 / 10) (q := 10 / 19) (by norm_num) (by norm_num)
    (hσ' 8 _ (by norm_num) (by push_cast; nlinarith))
    (by have h := exp_div_le (m := 1) (n := 10) (by norm_num) (r := 400 / 361) (by norm_num) (by norm_num)
        norm_num at h ⊢; linarith)
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at s1 s2 s3 s4
  rw [mul_div_cancel_left₀ π hb0.ne'] at s4
  have hnum := num_unif b hb
  set Λ := Mr a b * z / ((a : ℝ) + b) ^ 3 with hΛ
  have hΛ0 : 0 ≤ Λ := by have := (Mr_pos a b).le; positivity
  have hn := mul_le_mul_of_nonneg_left hnum hΛ0
  have eP : Λ * (32 / 5 * ((1 - 2 / (3 * (b : ℝ))) ^ 2 * (1 - 2 / (b : ℝ))) / sqrt b ^ 3) =
      Mr a b * z * (32 / 5) * ((1 - 2 / (3 * (b : ℝ))) ^ 2 * (1 - 2 / (b : ℝ))) /
        (((a : ℝ) + b) ^ 3 * sqrt b ^ 3) := by
    have : (0 : ℝ) < sqrt b := sqrt_pos.mpr hb0
    have : (0 : ℝ) < (a : ℝ) + b := by positivity
    rw [hΛ]; field_simp
  rw [eP, mul_add, mul_add, mul_add, mul_add, mul_add] at hn
  rw [split_adj _ hf 0 (π / ((a : ℝ) + 1)), split_adj _ hf (π / ((a : ℝ) + 1)) (2 * π / ((a : ℝ) + b)),
    split_adj _ hf (2 * π / ((a : ℝ) + b)) (π / b), split_adj _ hf (π / b) (2 * π / b),
    split_adj _ hf (2 * π / b) (4 * π / b), split_adj _ hf (4 * π / b) (8 * π / b)]
  linarith

/-- **Elongated case**, `11 ≤ b`, `N ≥ T² b`, with a rational budget. -/
theorem fourier_elong (a b d : ℕ) {z : ℝ} (ha : 1 ≤ a) (hb : 11 ≤ b) (hd : d ≤ a + 1)
    (hz0 : 0 ≤ z) (hz : 2 * z ≤ d) (T : ℕ) (hT : 4 ≤ T) (hTb : T ^ 2 * b ≤ a + b) {ρ r : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : 1 ≤ ρ ^ 2 * exp (15 / 16 - 8 / (3 * T))) (hr0 : 0 ≤ r) (hr : (b : ℝ) ≤ r ^ 2)
    (hrat : 256 / 225 * r * (6 * (315 / 100) + 72 / ((314 / 100) * b)) * (2 / 3 : ℝ) ^ b +
      r * b * (8 ^ 3 / 2 * (3 / 10 : ℝ) ^ b * (1 / 3 + 1 / ((b : ℝ) - 3))) +
      27183 / 10000 / 6 * (315 / 100) ^ 3 * (b : ℝ) ^ 5 * (T : ℝ) ^ 6 * (ρ / T) ^ b ≤
      32 / 5 * ((1 - 2 / (3 * (b : ℝ))) ^ 2 * (1 - 2 / (b : ℝ)))) :
    0 ≤ ∫ t in (0 : ℝ)..π, fI a b d z t := by
  have hb' : (11 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have h16 : 16 * b ≤ T ^ 2 * b := Nat.mul_le_mul_right _ (by nlinarith)
  have h15 : 15 * b ≤ a := by omega
  have hf := continuous_fI a b d z
  have hH := head_lower a b d ha (by omega) (by omega) hd hz0 hz
  have h1 := gauss_tail a b d (W := 15 / 16) ha (by omega) (by omega) hz0 (by norm_num) (by
    have : 15 * (b : ℝ) ≤ a := by exact_mod_cast h15
    linarith)
  have h2 := elong_tail a b d (by omega) h15 hz0
  have hσ : 3 / (4 * (b : ℝ)) ≤ sin (π / (2 * b) / 2) := by
    rw [show π / (2 * b) / 2 = (π / 4) / b by ring, ← div_div]
    apply sin_lb hb0 (by positivity)
    have hpi1 : (314 / 100 : ℝ) < π := by have := pi_gt_d2; norm_num at this ⊢; linarith
    have hpi2 : π < 315 / 100 := by have := pi_lt_d2; norm_num at this ⊢; linarith
    have : (π / 4) ^ 3 / (6 * (b : ℝ) ^ 2) ≤ (π / 4) ^ 3 / (6 * 11 ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
    have : (π / 4) ^ 3 ≤ (315 / 400) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    have : (315 / 400 : ℝ) ^ 3 / (6 * 11 ^ 2) ≤ 1 / 100 := by norm_num
    have : (π / 4) ^ 3 / (6 * 11 ^ 2) ≤ (315 / 400) ^ 3 / (6 * 11 ^ 2) :=
      div_le_div_of_nonneg_right (by assumption) (by norm_num)
    linarith
  have h3 := elong_far a b d ha (by omega) hz0 T hT hTb hρ0 hρ hσ
  have hnum := num_elong b T hb hr0 hr hρ0 hrat
  set Λ := Mr a b * z / ((a : ℝ) + b) ^ 3 with hΛ
  have hΛ0 : 0 ≤ Λ := by have := (Mr_pos a b).le; positivity
  have hn := mul_le_mul_of_nonneg_left hnum hΛ0
  have eP : Λ * (32 / 5 * ((1 - 2 / (3 * (b : ℝ))) ^ 2 * (1 - 2 / (b : ℝ))) / sqrt b ^ 3) =
      Mr a b * z * (32 / 5) * ((1 - 2 / (3 * (b : ℝ))) ^ 2 * (1 - 2 / (b : ℝ))) /
        (((a : ℝ) + b) ^ 3 * sqrt b ^ 3) := by
    have : (0 : ℝ) < sqrt b := sqrt_pos.mpr hb0
    have : (0 : ℝ) < (a : ℝ) + b := by positivity
    rw [hΛ]; field_simp
  rw [eP, mul_add, mul_add] at hn
  rw [split_adj _ hf 0 (π / ((a : ℝ) + 1)), split_adj _ hf (π / ((a : ℝ) + 1)) (2 * π / ((a : ℝ) + b)),
    split_adj _ hf (2 * π / ((a : ℝ) + b)) (π / (2 * b))]
  linarith

theorem rho4 : 1 ≤ (22/25 : ℝ) ^ 2 * exp (15 / 16 - 8 / (3 * ((4 : ℕ) : ℝ))) :=
  rho_ok 4 (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])

theorem rho5 : 1 ≤ (41/50 : ℝ) ^ 2 * exp (15 / 16 - 8 / (3 * ((5 : ℕ) : ℝ))) :=
  rho_ok 5 (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])

theorem rho6 : 1 ≤ (79/100 : ℝ) ^ 2 * exp (15 / 16 - 8 / (3 * ((6 : ℕ) : ℝ))) :=
  rho_ok 6 (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])

theorem rho7 : 1 ≤ (19/25 : ℝ) ^ 2 * exp (15 / 16 - 8 / (3 * ((7 : ℕ) : ℝ))) :=
  rho_ok 7 (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])

theorem rho8 : 1 ≤ (37/50 : ℝ) ^ 2 * exp (15 / 16 - 8 / (3 * ((8 : ℕ) : ℝ))) :=
  rho_ok 8 (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])

theorem rho10 : 1 ≤ (18/25 : ℝ) ^ 2 * exp (15 / 16 - 8 / (3 * ((10 : ℕ) : ℝ))) :=
  rho_ok 10 (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- From `0 ≤ ∫_0^π fI` for every admissible `z` to the target (formula (4), `target_of_band`). -/
theorem target_of_integral (a b d : ℕ)
    (hint : ∀ z : ℝ, 0 ≤ z → 2 * z ≤ d → 0 ≤ ∫ t in (0 : ℝ)..π, fI a b d z t) : Target a b d := by
  apply target_of_band
  intro k hk1 hk2
  have hm : (0 : ℤ) ≤ ((a * b : ℕ) : ℤ) := Int.natCast_nonneg _
  have hk1' : 1 ≤ k := by linarith
  have hk1'' : ((a * b : ℕ) : ℤ) + 1 ≤ 2 * k := Int.lt_iff_add_one_le.mp hk1
  have hk2' : k ≤ ((d + a * b : ℕ) : ℤ) := by rw [Nat.cast_add, add_comm]; linarith
  have h := dl_integral a b d k hk1' hk2'
  set z : ℝ := ((((d + a * b : ℕ) : ℝ) + 1) / 2 - k) with hz
  have hr1 : (((a * b : ℕ) : ℝ) + 1 ≤ 2 * (k : ℝ)) := by exact_mod_cast hk1''
  have hr2 : 2 * (k : ℝ) ≤ ((a * b : ℕ) : ℝ) + d := by exact_mod_cast hk2
  have hcast : ((d + a * b : ℕ) : ℝ) = d + ((a * b : ℕ) : ℝ) := by push_cast; ring
  have hz0 : 0 ≤ z := by rw [hz, hcast]; linarith
  have hz2 : 2 * z ≤ d := by rw [hz, hcast]; linarith
  have hI := hint z hz0 hz2
  have : (0 : ℝ) ≤ (dl ((1 + Polynomial.X ^ d) * G a b) k : ℝ) := by
    rw [h]
    exact mul_nonneg (div_nonneg (by norm_num) pi_pos.le) hI
  exact_mod_cast this

end JinNebel.Analytic

namespace JinNebel

open Analytic

/-- **§5**: the Fourier regime (`b ≥ 11`). -/
theorem fourierRegime : FourierRegime := by
  intro a b d hb11 hba hthr hd
  have hd' : d ≤ a + 1 := by rcases hd with rfl | rfl <;> omega
  apply target_of_integral
  intro z hz0 hz
  rcases le_or_gt 36 b with hb36 | hb35
  · exact fourier_unif a b d (by omega) hb36 hba hd' hz0 hz
  · have hthr' := hthr (by omega)
    interval_cases b
    · exact fourier_elong a 11 d (by omega) (by norm_num) hd' hz0 hz 10 (by norm_num)
        (by simp [thr] at hthr'; norm_num; omega) (ρ := 18/25) (r := 332/100) (by norm_num) rho10
        (by norm_num) (by norm_num) (by norm_num)
    · exact fourier_elong a 12 d (by omega) (by norm_num) hd' hz0 hz 8 (by norm_num)
        (by simp [thr] at hthr'; norm_num; omega) (ρ := 37/50) (r := 347/100) (by norm_num) rho8
        (by norm_num) (by norm_num) (by norm_num)
    · exact fourier_elong a 13 d (by omega) (by norm_num) hd' hz0 hz 7 (by norm_num)
        (by simp [thr] at hthr'; norm_num; omega) (ρ := 19/25) (r := 361/100) (by norm_num) rho7
        (by norm_num) (by norm_num) (by norm_num)
    · exact fourier_elong a 14 d (by omega) (by norm_num) hd' hz0 hz 6 (by norm_num)
        (by simp [thr] at hthr'; norm_num; omega) (ρ := 79/100) (r := 375/100) (by norm_num) rho6
        (by norm_num) (by norm_num) (by norm_num)
    · exact fourier_elong a 15 d (by omega) (by norm_num) hd' hz0 hz 5 (by norm_num)
        (by simp [thr] at hthr'; norm_num; omega) (ρ := 41/50) (r := 388/100) (by norm_num) rho5
        (by norm_num) (by norm_num) (by norm_num)
    · exact fourier_elong a 16 d (by omega) (by norm_num) hd' hz0 hz 5 (by norm_num)
        (by simp [thr] at hthr'; norm_num; omega) (ρ := 41/50) (r := 400/100) (by norm_num) rho5
        (by norm_num) (by norm_num) (by norm_num)
    · exact fourier_elong a 17 d (by omega) (by norm_num) hd' hz0 hz 5 (by norm_num)
        (by simp [thr] at hthr'; norm_num; omega) (ρ := 41/50) (r := 413/100) (by norm_num) rho5
        (by norm_num) (by norm_num) (by norm_num)
    · exact fourier_elong a 18 d (by omega) (by norm_num) hd' hz0 hz 4 (by norm_num)
        (by simp [thr] at hthr'; norm_num; omega) (ρ := 22/25) (r := 425/100) (by norm_num) rho4
        (by norm_num) (by norm_num) (by norm_num)
    · exact fourier_elong a 19 d (by omega) (by norm_num) hd' hz0 hz 4 (by norm_num)
        (by simp [thr] at hthr'; norm_num; omega) (ρ := 22/25) (r := 436/100) (by norm_num) rho4
        (by norm_num) (by norm_num) (by norm_num)
    · exact fourier_elong a 20 d (by omega) (by norm_num) hd' hz0 hz 4 (by norm_num)
        (by simp [thr] at hthr'; norm_num; omega) (ρ := 22/25) (r := 448/100) (by norm_num) rho4
        (by norm_num) (by norm_num) (by norm_num)
    · exact fourier_elong a 21 d (by omega) (by norm_num) hd' hz0 hz 4 (by norm_num)
        (by simp [thr] at hthr'; norm_num; omega) (ρ := 22/25) (r := 459/100) (by norm_num) rho4
        (by norm_num) (by norm_num) (by norm_num)
    · exact fourier_elong a 22 d (by omega) (by norm_num) hd' hz0 hz 4 (by norm_num)
        (by simp [thr] at hthr'; norm_num; omega) (ρ := 22/25) (r := 470/100) (by norm_num) rho4
        (by norm_num) (by norm_num) (by norm_num)
    · exact fourier_elong a 23 d (by omega) (by norm_num) hd' hz0 hz 4 (by norm_num)
        (by simp [thr] at hthr'; norm_num; omega) (ρ := 22/25) (r := 480/100) (by norm_num) rho4
        (by norm_num) (by norm_num) (by norm_num)
    · exact fourier_elong a 24 d (by omega) (by norm_num) hd' hz0 hz 4 (by norm_num)
        (by simp [thr] at hthr'; norm_num; omega) (ρ := 22/25) (r := 490/100) (by norm_num) rho4
        (by norm_num) (by norm_num) (by norm_num)
    · exact fourier_elong a 25 d (by omega) (by norm_num) hd' hz0 hz 4 (by norm_num)
        (by simp [thr] at hthr'; norm_num; omega) (ρ := 22/25) (r := 500/100) (by norm_num) rho4
        (by norm_num) (by norm_num) (by norm_num)
    · exact fourier_elong a 26 d (by omega) (by norm_num) hd' hz0 hz 4 (by norm_num)
        (by simp [thr] at hthr'; norm_num; omega) (ρ := 22/25) (r := 510/100) (by norm_num) rho4
        (by norm_num) (by norm_num) (by norm_num)
    · exact fourier_elong a 27 d (by omega) (by norm_num) hd' hz0 hz 4 (by norm_num)
        (by simp [thr] at hthr'; norm_num; omega) (ρ := 22/25) (r := 520/100) (by norm_num) rho4
        (by norm_num) (by norm_num) (by norm_num)
    · exact fourier_elong a 28 d (by omega) (by norm_num) hd' hz0 hz 4 (by norm_num)
        (by simp [thr] at hthr'; norm_num; omega) (ρ := 22/25) (r := 530/100) (by norm_num) rho4
        (by norm_num) (by norm_num) (by norm_num)
    · exact fourier_elong a 29 d (by omega) (by norm_num) hd' hz0 hz 4 (by norm_num)
        (by simp [thr] at hthr'; norm_num; omega) (ρ := 22/25) (r := 539/100) (by norm_num) rho4
        (by norm_num) (by norm_num) (by norm_num)
    · exact fourier_elong a 30 d (by omega) (by norm_num) hd' hz0 hz 4 (by norm_num)
        (by simp [thr] at hthr'; norm_num; omega) (ρ := 22/25) (r := 548/100) (by norm_num) rho4
        (by norm_num) (by norm_num) (by norm_num)
    · exact fourier_elong a 31 d (by omega) (by norm_num) hd' hz0 hz 4 (by norm_num)
        (by simp [thr] at hthr'; norm_num; omega) (ρ := 22/25) (r := 557/100) (by norm_num) rho4
        (by norm_num) (by norm_num) (by norm_num)
    · exact fourier_elong a 32 d (by omega) (by norm_num) hd' hz0 hz 4 (by norm_num)
        (by simp [thr] at hthr'; norm_num; omega) (ρ := 22/25) (r := 566/100) (by norm_num) rho4
        (by norm_num) (by norm_num) (by norm_num)
    · exact fourier_elong a 33 d (by omega) (by norm_num) hd' hz0 hz 4 (by norm_num)
        (by simp [thr] at hthr'; norm_num; omega) (ρ := 22/25) (r := 575/100) (by norm_num) rho4
        (by norm_num) (by norm_num) (by norm_num)
    · exact fourier_elong a 34 d (by omega) (by norm_num) hd' hz0 hz 4 (by norm_num)
        (by simp [thr] at hthr'; norm_num; omega) (ρ := 22/25) (r := 584/100) (by norm_num) rho4
        (by norm_num) (by norm_num) (by norm_num)
    · exact fourier_elong a 35 d (by omega) (by norm_num) hd' hz0 hz 4 (by norm_num)
        (by simp [thr] at hthr'; norm_num; omega) (ρ := 22/25) (r := 592/100) (by norm_num) rho4
        (by norm_num) (by norm_num) (by norm_num)

end JinNebel
