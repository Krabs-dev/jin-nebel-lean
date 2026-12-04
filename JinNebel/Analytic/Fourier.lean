import JinNebel.Centered

/-!
# §5, Fourier inversion for palindromic polynomials

For `p` palindromic of degree `D`, with the centred cosine transform
`Ψ_p(t) = ∑_{j ≤ D} p_j cos((j - D/2) t)`, every coefficient is recovered as
`p_k = (1/π) ∫_0^π Ψ_p(t) cos((k - D/2) t) dt`.
-/

namespace JinNebel.Analytic

open Real Polynomial Finset intervalIntegral

theorem integral_cos_int_mul (n : ℤ) :
    ∫ t in (0 : ℝ)..π, cos (n * t) = if n = 0 then π else 0 := by
  split_ifs with h
  · subst h; simp
  · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left (fun t => cos t) hn, integral_cos]
    simp [sin_int_mul_pi]

/-- Centred cosine transform. -/
noncomputable def Psi (D : ℕ) (p : ℕ[X]) (t : ℝ) : ℝ :=
  ∑ j ∈ range (D + 1), (p.coeff j : ℝ) * cos (((j : ℝ) - D / 2) * t)

theorem integral_cos_mul_cos (j k D : ℕ) :
    ∫ t in (0 : ℝ)..π, cos (((j : ℝ) - D / 2) * t) * cos (((k : ℝ) - D / 2) * t) =
      π / 2 * ((if j = k then 1 else 0) + (if j + k = D then 1 else 0)) := by
  have e : ∀ t : ℝ, cos (((j : ℝ) - D / 2) * t) * cos (((k : ℝ) - D / 2) * t) =
      (cos ((((j : ℤ) - k : ℤ) : ℝ) * t) + cos ((((j : ℤ) + k - D : ℤ) : ℝ) * t)) / 2 := by
    intro t
    rw [show ((((j : ℤ) - k : ℤ) : ℝ) * t) = ((j : ℝ) - D / 2) * t - ((k : ℝ) - D / 2) * t by
        push_cast; ring,
      show ((((j : ℤ) + k - D : ℤ) : ℝ) * t) = ((j : ℝ) - D / 2) * t + ((k : ℝ) - D / 2) * t by
        push_cast; ring, cos_sub, cos_add]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    ((Continuous.intervalIntegrable (by fun_prop) _ _))
    ((Continuous.intervalIntegrable (by fun_prop) _ _)),
    integral_cos_int_mul, integral_cos_int_mul]
  have h1 : ((j : ℤ) - k = 0) ↔ j = k := by omega
  have h2 : ((j : ℤ) + k - D = 0) ↔ j + k = D := by omega
  simp only [h1, h2]
  split_ifs <;> ring

theorem coeff_eq_integral {D : ℕ} {p : ℕ[X]} (hp : Palin D p) {k : ℕ} (hk : k ≤ D) :
    (p.coeff k : ℝ) = (1 / π) * ∫ t in (0 : ℝ)..π, Psi D p t * cos (((k : ℝ) - D / 2) * t) := by
  unfold Psi
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp_rw [mul_assoc]
  simp_rw [intervalIntegral.integral_const_mul, integral_cos_mul_cos]
  have hsym : (p.coeff (D - k) : ℝ) = p.coeff k := by
    rw [hp.coeff_eq (by omega : D - k ≤ D), show D - (D - k) = k by omega]
  have e2 : ∀ j, (j + k = D) ↔ j = D - k := fun j => by omega
  simp only [e2, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_range]
  rw [ite_eq_left (by omega), ite_eq_left (by omega), hsym]
  field_simp
  ring

end JinNebel.Analytic
