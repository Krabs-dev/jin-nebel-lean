import JinNebel.Analytic.Binom

/-!
# §5, steps 3–4: the integrand, the positive arc and the tails

`fI t = Ψ_G(t) cos(dt/2) sin(zt) sin(t/2)` (formula (4) up to `4/π`).
* `pos_arc` : `∫_0^{t0} fI ≥ M z (32/5) K / (N³ b^{3/2})`, `t0 = 4/(N√b)`, `K = (1-2/(3b))²(1-2/b)`;
* `arc_nonneg` : `fI ≥ 0` on `[0, π/(a+1)]`;
* `tail_lower` : `∫_α^β fI ≥ -∫_α^β z t² g(t)/2` when `|Ψ_G| ≤ g` on `[α, β]`.
-/

namespace JinNebel.Analytic

open Real Finset MeasureTheory

/-- The integrand of formula (4). -/
noncomputable def fI (a b d : ℕ) (z t : ℝ) : ℝ :=
  Psi (a * b) (G a b) t * cos ((d : ℝ) * t / 2) * sin (z * t) * sin (t / 2)

theorem continuous_fI (a b d : ℕ) (z : ℝ) : Continuous (fI a b d z) := by
  unfold fI
  exact (((continuous_Psi _ _).mul (by fun_prop)).mul (by fun_prop)).mul (by fun_prop)

theorem fI_abs (a b d : ℕ) {z t : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t) :
    |fI a b d z t| ≤ z * t ^ 2 / 2 * |Psi (a * b) (G a b) t| := by
  unfold fI
  rw [abs_mul, abs_mul, abs_mul]
  have h1 := abs_cos_le_one ((d : ℝ) * t / 2)
  have h2 : |sin (z * t)| ≤ z * t := by
    have := abs_sin_le_abs (x := z * t); rwa [abs_of_nonneg (show 0 ≤ z * t by positivity)] at this
  have h3 : |sin (t / 2)| ≤ t / 2 := by
    have := abs_sin_le_abs (x := t / 2); rwa [abs_of_nonneg (show 0 ≤ t / 2 by positivity)] at this
  have hP := abs_nonneg (Psi (a * b) (G a b) t)
  calc |Psi (a * b) (G a b) t| * |cos ((d : ℝ) * t / 2)| * |sin (z * t)| * |sin (t / 2)|
      ≤ |Psi (a * b) (G a b) t| * 1 * (z * t) * (t / 2) := by gcongr
    _ = _ := by ring

/-- Generic tail bound. -/
theorem tail_lower (a b d : ℕ) {z α β : ℝ} (hz : 0 ≤ z) (hα : 0 ≤ α) (hαβ : α ≤ β) (g : ℝ → ℝ)
    (hg : ∀ t ∈ Set.Icc α β, |Psi (a * b) (G a b) t| ≤ g t)
    (hint : IntervalIntegrable (fun t => z * t ^ 2 / 2 * g t) volume α β) :
    -∫ t in α..β, z * t ^ 2 / 2 * g t ≤ ∫ t in α..β, fI a b d z t := by
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_mono_on hαβ hint.neg
    ((continuous_fI a b d z).intervalIntegrable _ _) fun t ht => ?_
  have ht0 : 0 ≤ t := hα.trans ht.1
  have h1 := fI_abs a b d hz ht0
  have h2 : z * t ^ 2 / 2 * |Psi (a * b) (G a b) t| ≤ z * t ^ 2 / 2 * g t :=
    mul_le_mul_of_nonneg_left (hg t ht) (by positivity)
  have := neg_abs_le (fI a b d z t)
  linarith

/-- On `[0, π/(a+1)]` the integrand is nonnegative (`z ≤ d/2`, `d ≤ a+1`, `b ≤ a + 2`). -/
theorem arc_nonneg (a b d : ℕ) {z t : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hba : b ≤ a + 2) (hd : d ≤ a + 1)
    (hz0 : 0 ≤ z) (hz : 2 * z ≤ d) (ht0 : 0 ≤ t) (ht : t ≤ π / ((a : ℝ) + 1)) :
    0 ≤ fI a b d z t := by
  have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hd' : (d : ℝ) ≤ a + 1 := by exact_mod_cast hd
  have hb' : (b : ℝ) ≤ a + 2 := by exact_mod_cast hba
  have hta : t * ((a : ℝ) + 1) ≤ π := by rwa [le_div_iff₀ ha1] at ht
  rcases eq_or_lt_of_le ht0 with rfl | htp
  · simp [fI]
  have hPsi : 0 ≤ Psi (a * b) (G a b) t := by
    refine (Psi_gauss a b htp ?_ hb ha).1
    · nlinarith [pi_pos]
  have hcos : 0 ≤ cos ((d : ℝ) * t / 2) := by
    apply cos_nonneg_of_mem_Icc
    constructor
    · have : 0 ≤ (d : ℝ) * t / 2 := by positivity
      linarith [pi_pos]
    · nlinarith
  have hsz : 0 ≤ sin (z * t) := by
    apply sin_nonneg_of_nonneg_of_le_pi (by positivity)
    nlinarith
  have hst : 0 ≤ sin (t / 2) := by
    apply sin_nonneg_of_nonneg_of_le_pi (by positivity)
    have : t ≤ π := by nlinarith [pi_pos]
    linarith
  unfold fI
  positivity

/-- **Positive arc (5)**. -/
theorem pos_arc (a b d : ℕ) {z : ℝ} (ha : 1 ≤ a) (hb : 4 ≤ b) (hd : d ≤ a + 1) (hz0 : 0 ≤ z)
    (hz : 2 * z ≤ d) :
    Mr a b * z * (32 / 5) * ((1 - 2 / (3 * (b : ℝ))) ^ 2 * (1 - 2 / (b : ℝ))) /
        (((a : ℝ) + b) ^ 3 * sqrt b ^ 3) ≤
      ∫ t in (0 : ℝ)..4 / (((a : ℝ) + b) * sqrt b), fI a b d z t := by
  set N : ℝ := (a : ℝ) + b with hN
  set β := sqrt (b : ℝ) with hβ
  have hb' : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hβ2 : β ^ 2 = b := sq_sqrt (by positivity)
  have hβ0 : 2 ≤ β := by nlinarith [sqrt_nonneg (b : ℝ)]
  have hN0 : 0 < N := by positivity
  have hd' : (d : ℝ) ≤ a + 1 := by exact_mod_cast hd
  have hdN : (d : ℝ) ≤ N := by rw [hN]; linarith
  set K := (1 - 2 / (3 * (b : ℝ))) ^ 2 * (1 - 2 / (b : ℝ)) with hK
  set M := Mr a b with hM
  have hM0 : 0 < M := Mr_pos a b
  set t0 := 4 / (N * β) with ht0
  have ht0N : t0 * N * β = 4 := by rw [ht0]; field_simp
  have ht00 : 0 ≤ t0 := by positivity
  -- pointwise lower bound
  set c := M * K * z / 2 with hc
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) t0,
      c * (t ^ 2 - (b : ℝ) * N ^ 2 / 24 * t ^ 4) ≤ fI a b d z t := by
    intro t ⟨h0, h1⟩
    have hNt : N * t * β ≤ 4 := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ N * β)
      nlinarith
    have hNt2 : (N * t) ^ 2 * b ≤ 16 := by
      rw [← hβ2]; nlinarith [mul_nonneg (mul_nonneg hN0.le h0) (by linarith : (0 : ℝ) ≤ β)]
    rcases eq_or_lt_of_le h0 with rfl | htp
    · simp [fI]
    have hx : ∀ x : ℝ, 0 ≤ x → x ≤ N * t / 2 → x ^ 2 ≤ 4 / b := by
      intro x hx0 hx1
      rw [le_div_iff₀ (by positivity)]
      have h2 := pow_le_pow_left₀ hx0 hx1 2
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ b)
      have : (N * t / 2) ^ 2 * b = (N * t) ^ 2 * b / 4 := by ring
      linarith
    have hb0 : (0 : ℝ) < b := by linarith
    -- Ψ
    have hNt' : N * t ≤ 2 := by
      have := mul_le_mul_of_nonneg_left hβ0 (by positivity : (0 : ℝ) ≤ N * t)
      linarith
    have hP := Psi_lower a b htp (by rw [← hN]; linarith [pi_gt_three]) ha
    have hP0 : 0 ≤ 1 - (b : ℝ) * N ^ 2 * t ^ 2 / 24 := by
      have : (b : ℝ) * N ^ 2 * t ^ 2 = (N * t) ^ 2 * b := by ring
      rw [this]; linarith
    -- cos
    have hdt : (d : ℝ) * t / 2 ≤ N * t / 2 := by
      have := mul_le_mul_of_nonneg_right hdN htp.le; linarith
    have hc1 := hx _ (by positivity) hdt
    have hcos : 1 - 2 / (b : ℝ) ≤ cos ((d : ℝ) * t / 2) := by
      have := one_sub_sq_div_two_le_cos (x := (d : ℝ) * t / 2)
      have : 2 / (b : ℝ) = 4 / b / 2 := by ring
      linarith
    have hK2 : 0 ≤ 1 - 2 / (b : ℝ) := by
      rw [sub_nonneg, div_le_one hb0]; linarith
    -- sin(zt)
    have hzt : z * t ≤ N * t / 2 := by
      have := mul_le_mul_of_nonneg_right (hz.trans hdN) htp.le; linarith
    have hz1 := hx _ (by positivity) hzt
    have hK1 : 0 ≤ 1 - 2 / (3 * (b : ℝ)) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have hsz : (1 - 2 / (3 * (b : ℝ))) * (z * t) ≤ sin (z * t) := by
      have := sin_ge_sub_cube (x := z * t) (by positivity)
      have h6 : (z * t) ^ 3 / 6 ≤ 2 / (3 * (b : ℝ)) * (z * t) := by
        have : (z * t) ^ 3 / 6 = (z * t) ^ 2 * (z * t) / 6 := by ring
        rw [this]
        have h4 : (z * t) ^ 2 * (z * t) ≤ 4 / b * (z * t) :=
          mul_le_mul_of_nonneg_right hz1 (by positivity)
        have : 2 / (3 * (b : ℝ)) * (z * t) = 4 / b * (z * t) / 6 := by field_simp; ring
        linarith
      linarith
    -- sin(t/2)
    have ht2 : t / 2 ≤ N * t / 2 := by
      have : (1 : ℝ) ≤ N := by rw [hN]; linarith
      have := mul_le_mul_of_nonneg_right this htp.le; linarith
    have hs1 := hx _ (by positivity) ht2
    have hst : (1 - 2 / (3 * (b : ℝ))) * (t / 2) ≤ sin (t / 2) := by
      have := sin_ge_sub_cube (x := t / 2) (by positivity)
      have h6 : (t / 2) ^ 3 / 6 ≤ 2 / (3 * (b : ℝ)) * (t / 2) := by
        have : (t / 2) ^ 3 / 6 = (t / 2) ^ 2 * (t / 2) / 6 := by ring
        rw [this]
        have h4 : (t / 2) ^ 2 * (t / 2) ≤ 4 / b * (t / 2) :=
          mul_le_mul_of_nonneg_right hs1 (by positivity)
        have : 2 / (3 * (b : ℝ)) * (t / 2) = 4 / b * (t / 2) / 6 := by field_simp; ring
        linarith
      linarith
    have e : c * (t ^ 2 - (b : ℝ) * N ^ 2 / 24 * t ^ 4) =
        (M * (1 - (b : ℝ) * N ^ 2 * t ^ 2 / 24)) * (1 - 2 / (b : ℝ)) *
          ((1 - 2 / (3 * (b : ℝ))) * (z * t)) * ((1 - 2 / (3 * (b : ℝ))) * (t / 2)) := by
      rw [hc, hK]; ring
    rw [e]
    unfold fI
    have hA : 0 ≤ M * (1 - (b : ℝ) * N ^ 2 * t ^ 2 / 24) := mul_nonneg hM0.le hP0
    have hPs0 : 0 ≤ Psi (a * b) (G a b) t := hA.trans hP
    have hc0 : 0 ≤ cos ((d : ℝ) * t / 2) := hK2.trans hcos
    have hC0 : 0 ≤ (1 - 2 / (3 * (b : ℝ))) * (z * t) := mul_nonneg hK1 (by positivity)
    have hD0 : 0 ≤ (1 - 2 / (3 * (b : ℝ))) * (t / 2) := mul_nonneg hK1 (by positivity)
    exact mul_le_mul (mul_le_mul (mul_le_mul hP hcos hK2 hPs0) hsz hC0 (mul_nonneg hPs0 hc0)) hst hD0
      (mul_nonneg (mul_nonneg hPs0 hc0) (hC0.trans hsz))
  have hint : IntervalIntegrable (fun t => c * (t ^ 2 - (b : ℝ) * N ^ 2 / 24 * t ^ 4)) volume 0 t0 :=
    (by fun_prop : Continuous fun t : ℝ => c * (t ^ 2 - (b : ℝ) * N ^ 2 / 24 * t ^ 4)).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on ht00 hint
    ((continuous_fI a b d z).intervalIntegrable _ _) hpt
  refine le_trans (le_of_eq ?_) hmono
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (f := fun x : ℝ => x ^ 2)
      (g := fun x : ℝ => (b : ℝ) * N ^ 2 / 24 * x ^ 4)
      ((by fun_prop : Continuous fun x : ℝ => x ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ => (b : ℝ) * N ^ 2 / 24 * x ^ 4).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  have hβ0' : β ≠ 0 := by positivity
  have ht05 : t0 ^ 5 = t0 ^ 3 * t0 ^ 2 := by ring
  have ht03 : t0 ^ 3 = 64 / (N ^ 3 * β ^ 3) := by rw [ht0]; field_simp; ring
  have ht02 : t0 ^ 2 = 16 / (N ^ 2 * β ^ 2) := by rw [ht0]; field_simp; ring
  rw [hc, hK]
  rw [ht05, ht03, ht02, hβ2]
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end JinNebel.Analytic
