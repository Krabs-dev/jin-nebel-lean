import JinNebel.Analytic.SincProduct

/-!
# §5, step 1: the real product formula

For `p` palindromic of degree `D`, `p(e^{it}) = e^{iDt/2} Ψ_p(t)`; with `ev_G_mul` and
`1 - e^{imt} = -2i sin(mt/2) e^{imt/2}`, this gives
`Ψ_G(t) · ∏_{j=1}^b sin(jt/2) = ∏_{j=1}^b sin((a+j)t/2)`.
-/

namespace JinNebel.Analytic

open Complex Polynomial Finset

theorem sum_sin_palin {D : ℕ} {p : ℕ[X]} (hp : Palin D p) (t : ℝ) :
    ∑ j ∈ range (D + 1), (p.coeff j : ℝ) * Real.sin (((j : ℝ) - D / 2) * t) = 0 := by
  have h := Finset.sum_range_reflect (fun j => (p.coeff j : ℝ) * Real.sin (((j : ℝ) - D / 2) * t)) (D + 1)
  have h2 : ∑ j ∈ range (D + 1), (p.coeff (D + 1 - 1 - j) : ℝ) *
        Real.sin ((((D + 1 - 1 - j : ℕ) : ℝ) - D / 2) * t) =
      -∑ j ∈ range (D + 1), (p.coeff j : ℝ) * Real.sin (((j : ℝ) - D / 2) * t) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ D := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [show D + 1 - 1 - j = D - j by omega, hp.coeff_eq (by omega : D - j ≤ D),
      show D - (D - j) = j by omega, Nat.cast_sub hj',
      show ((D : ℝ) - j - D / 2) * t = -(((j : ℝ) - D / 2) * t) by ring, Real.sin_neg]
    ring
  linarith

/-- For palindromic `p`, `p(e^{it}) = e^{iDt/2} Ψ_p(t)`. -/
theorem ev_eq_Psi {D : ℕ} {p : ℕ[X]} (hp : Palin D p) (t : ℝ) :
    ev p t = cexp ((D : ℝ) * t / 2 * I) * (Psi D p t : ℂ) := by
  have hdeg : (p.map (Nat.castRingHom ℂ)).natDegree < D + 1 :=
    lt_of_le_of_lt ((natDegree_map_le).trans hp.1) (Nat.lt_succ_self D)
  rw [ev, eval_eq_sum_range' hdeg]
  have e1 : ∀ j ∈ range (D + 1), (p.map (Nat.castRingHom ℂ)).coeff j * cexp (t * I) ^ j =
      cexp ((D : ℝ) * t / 2 * I) * (((p.coeff j : ℝ) * Real.cos (((j : ℝ) - D / 2) * t) : ℝ) +
        ((p.coeff j : ℝ) * Real.sin (((j : ℝ) - D / 2) * t) : ℝ) * I) := by
    intro j _
    rw [coeff_map, ← Complex.exp_nat_mul]
    push_cast
    rw [mul_assoc (p.coeff j : ℂ), ← mul_add (p.coeff j : ℂ), ← Complex.exp_mul_I]
    rw [show (j : ℂ) * (t * I) = (D : ℂ) * t / 2 * I + ((j : ℂ) - D / 2) * t * I by ring,
      Complex.exp_add]
    ring
  rw [sum_congr rfl e1, ← mul_sum, sum_add_distrib, ← sum_mul]
  simp only [← Complex.ofReal_sum]
  rw [sum_sin_palin hp, Psi]
  simp

theorem one_sub_pow_cexp (m : ℕ) (t : ℝ) :
    (1 : ℂ) - cexp (t * I) ^ m = -2 * I * (Real.sin ((m : ℝ) * t / 2) : ℂ) * cexp (((m : ℝ) * t / 2 : ℝ) * I) := by
  rw [ev_pow_X]
  have := one_sub_cexp ((m : ℝ) * t / 2)
  push_cast at this ⊢
  rw [this]

/-- **Product formula**: `Ψ_G(t) ∏_{j=1}^b sin(jt/2) = ∏_{j=1}^b sin((a+j)t/2)`. -/
theorem Psi_G_prod (a b : ℕ) (t : ℝ) :
    Psi (a * b) (G a b) t * ∏ j ∈ range b, Real.sin (((j : ℝ) + 1) * t / 2) =
      ∏ j ∈ range b, Real.sin (((a : ℝ) + j + 1) * t / 2) := by
  have h := ev_G_mul a b t
  simp_rw [one_sub_pow_cexp] at h
  rw [ev_eq_Psi (palin_G a b)] at h
  simp only [prod_mul_distrib, prod_const, card_range, ← Complex.exp_sum] at h
  have hsum : ∑ j ∈ range b, ((((j + 1 : ℕ) : ℝ) * t / 2 : ℝ) : ℂ) * I + ((a * b : ℕ) : ℝ) * t / 2 * I =
      ∑ j ∈ range b, ((((a + j + 1 : ℕ) : ℝ) * t / 2 : ℝ) : ℂ) * I := by
    rw [← sum_mul, ← sum_mul, ← add_mul]
    congr 1
    push_cast
    simp only [add_mul, add_div, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    ring
  rw [← hsum, Complex.exp_add] at h
  have hne : (-2 * I) ^ b * (cexp (∑ j ∈ range b, ((((j + 1 : ℕ) : ℝ) * t / 2 : ℝ) : ℂ) * I) *
      cexp (((a * b : ℕ) : ℝ) * t / 2 * I)) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ ?_) (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
    simp [Complex.I_ne_zero]
  have h2 : (-2 * I) ^ b * (cexp (∑ j ∈ range b, ((((j + 1 : ℕ) : ℝ) * t / 2 : ℝ) : ℂ) * I) *
      cexp (((a * b : ℕ) : ℝ) * t / 2 * I)) *
      ((Psi (a * b) (G a b) t * ∏ j ∈ range b, Real.sin (((j : ℝ) + 1) * t / 2) : ℝ) : ℂ) =
      (-2 * I) ^ b * (cexp (∑ j ∈ range b, ((((j + 1 : ℕ) : ℝ) * t / 2 : ℝ) : ℂ) * I) *
      cexp (((a * b : ℕ) : ℝ) * t / 2 * I)) *
      ((∏ j ∈ range b, Real.sin (((a : ℝ) + j + 1) * t / 2) : ℝ) : ℂ) := by
    push_cast at h ⊢
    linear_combination h
  exact_mod_cast mul_left_cancel₀ hne h2

end JinNebel.Analytic
