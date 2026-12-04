import JinNebel.Analytic.ProductReal

/-!
# §5, step 2: the first differences as an integral (formula (4))

For `P = (1 + q^d) G(a,b)` (palindromic of degree `D' = d + ab`), `Ψ_P(t) = 2 cos(dt/2) Ψ_G(t)` and,
for `1 ≤ k ≤ D'`, with `z = (D' + 1)/2 - k`,
`P_k - P_{k-1} = (4/π) ∫_0^π Ψ_G(t) cos(dt/2) sin(zt) sin(t/2) dt`.
-/

namespace JinNebel.Analytic

open Complex Polynomial Finset

theorem ev_mul (p q : ℕ[X]) (t : ℝ) : ev (p * q) t = ev p t * ev q t := by
  simp [ev, Polynomial.map_mul, eval_mul]

theorem ev_one_add_X_pow (d : ℕ) (t : ℝ) : ev (1 + X ^ d) t = 1 + cexp (t * I) ^ d := by
  simp [ev]

theorem one_add_cexp (θ : ℝ) : (1 : ℂ) + cexp (2 * θ * I) = 2 * Complex.cos θ * cexp (θ * I) := by
  rw [Complex.cos]
  have h1 : cexp (2 * θ * I) = cexp (θ * I) * cexp (θ * I) := by
    rw [← Complex.exp_add]; ring_nf
  have h2 : cexp (-↑θ * I) * cexp (θ * I) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [h1]
  linear_combination (-1 : ℂ) * h2

theorem continuous_Psi (D : ℕ) (p : ℕ[X]) : Continuous (Psi D p) := by
  unfold Psi; fun_prop

/-- `Ψ_{(1+q^d)G}(t) = 2 cos(dt/2) Ψ_G(t)`. -/
theorem Psi_one_add_mul (a b d : ℕ) (t : ℝ) :
    Psi (d + a * b) ((1 + X ^ d) * G a b) t = 2 * Real.cos ((d : ℝ) * t / 2) * Psi (a * b) (G a b) t := by
  have h1 := ev_eq_Psi ((palin_one_add_X_pow d).mul (palin_G a b)) t
  rw [ev_mul, ev_one_add_X_pow, ev_eq_Psi (palin_G a b), ev_pow_X] at h1
  have h3 := one_add_cexp ((d : ℝ) * t / 2)
  push_cast at h1 h3
  rw [h3] at h1
  have hne : cexp (((d : ℂ) + (a : ℂ) * b) * t / 2 * I) ≠ 0 := Complex.exp_ne_zero _
  have e : cexp ((d : ℂ) * t / 2 * I) * cexp ((a : ℂ) * b * t / 2 * I) =
      cexp (((d : ℂ) + (a : ℂ) * b) * t / 2 * I) := by
    rw [← Complex.exp_add]; ring_nf
  have h4 : cexp (((d : ℂ) + (a : ℂ) * b) * t / 2 * I) * (Psi (d + a * b) ((1 + X ^ d) * G a b) t : ℂ) =
      cexp (((d : ℂ) + (a : ℂ) * b) * t / 2 * I) *
        ((2 * Real.cos ((d : ℝ) * t / 2) * Psi (a * b) (G a b) t : ℝ) : ℂ) := by
    push_cast
    linear_combination (-1 : ℂ) * h1 + 2 * Complex.cos ((d : ℂ) * t / 2) * (Psi (a * b) (G a b) t : ℂ) * e
  exact_mod_cast mul_left_cancel₀ hne h4

/-- **Formula (4)**. -/
theorem dl_integral (a b d : ℕ) (k : ℤ) (hk1 : 1 ≤ k) (hk2 : k ≤ (d + a * b : ℕ)) :
    (dl ((1 + X ^ d) * G a b) k : ℝ) = 4 / Real.pi * ∫ t in (0 : ℝ)..Real.pi,
      Psi (a * b) (G a b) t * Real.cos ((d : ℝ) * t / 2) *
        Real.sin (((((d + a * b : ℕ) : ℝ) + 1) / 2 - k) * t) * Real.sin (t / 2) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n := ⟨k.toNat, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hP := (palin_one_add_X_pow d).mul (palin_G a b)
  set D := d + a * b with hD
  have hm : m + 1 ≤ D := by exact_mod_cast hk2
  have hdl : (dl ((1 + X ^ d) * G a b) ((m + 1 : ℕ) : ℤ) : ℝ) =
      (((1 + X ^ d) * G a b).coeff (m + 1) : ℝ) - (((1 + X ^ d) * G a b).coeff m : ℝ) := by
    unfold dl
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring, cz_nat, cz_nat]
    push_cast; ring
  rw [hdl, coeff_eq_integral hP hm, coeff_eq_integral hP (by omega : m ≤ D)]
  have hc : ∀ j : ℕ, Continuous fun t => Psi D ((1 + X ^ d) * G a b) t * Real.cos (((j : ℝ) - D / 2) * t) :=
    fun j => (continuous_Psi _ _).mul (by fun_prop)
  rw [← mul_sub, ← intervalIntegral.integral_sub ((hc _).intervalIntegrable _ _) ((hc _).intervalIntegrable _ _),
    show (4 : ℝ) / Real.pi = 1 / Real.pi * 4 by ring, mul_assoc, ← intervalIntegral.integral_const_mul (4 : ℝ)]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [hD, Psi_one_add_mul]
  have e : Real.cos ((((m + 1 : ℕ) : ℝ) - ((d + a * b : ℕ) : ℝ) / 2) * t) -
      Real.cos (((m : ℝ) - ((d + a * b : ℕ) : ℝ) / 2) * t) =
      2 * Real.sin (((((d + a * b : ℕ) : ℝ) + 1) / 2 - ((m + 1 : ℕ) : ℤ)) * t) * Real.sin (t / 2) := by
    rw [Real.cos_sub_cos]
    push_cast
    rw [show ((m : ℝ) + 1 - ((d : ℝ) + a * b) / 2) * t + ((m : ℝ) - ((d : ℝ) + a * b) / 2) * t =
        -((((d : ℝ) + a * b + 1) / 2 - (m + 1)) * t) * 2 by ring,
      show ((m : ℝ) + 1 - ((d : ℝ) + a * b) / 2) * t - ((m : ℝ) - ((d : ℝ) + a * b) / 2) * t =
        t / 2 * 2 by ring]
    rw [mul_div_cancel_right₀ _ (two_ne_zero), mul_div_cancel_right₀ _ (two_ne_zero), Real.sin_neg]
    ring
  rw [← mul_sub, e]
  ring

end JinNebel.Analytic
