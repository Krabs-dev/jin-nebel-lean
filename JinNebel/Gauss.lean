import JinNebel.Statement

/-!
# Gaussian binomials: q-factorial identity, symmetry, palindromicity

We write `G a b = gauss (a + b) b` (partitions in an `a × b` box).
-/

namespace JinNebel

open Polynomial Finset

theorem gauss_zero_right (m : ℕ) : gauss m 0 = 1 := by
  cases m <;> rfl

theorem gauss_succ_succ (m k : ℕ) :
    gauss (m + 1) (k + 1) = gauss m k + X ^ (k + 1) * gauss m (k + 1) := rfl

theorem gauss_eq_zero_of_lt : ∀ m k : ℕ, m < k → gauss m k = 0
  | 0, k + 1, _ => rfl
  | m + 1, k + 1, h => by
    rw [gauss_succ_succ, gauss_eq_zero_of_lt m k (by omega),
      gauss_eq_zero_of_lt m (k + 1) (by omega)]
    simp

theorem gauss_self : ∀ m : ℕ, gauss m m = 1
  | 0 => rfl
  | m + 1 => by
    rw [gauss_succ_succ, gauss_self m, gauss_eq_zero_of_lt m (m + 1) (by omega)]
    simp

/-- The box form `G a b = [a+b, b]_q`. -/
noncomputable def G (a b : ℕ) : ℕ[X] := gauss (a + b) b

theorem G_zero_right (a : ℕ) : G a 0 = 1 := gauss_zero_right _

theorem G_zero_left (b : ℕ) : G 0 b = 1 := by
  simp [G, gauss_self]

theorem G_pascal (a b : ℕ) :
    G (a + 1) (b + 1) = G (a + 1) b + X ^ (b + 1) * G a (b + 1) := by
  simp only [G]
  rw [show a + 1 + (b + 1) = (a + 1 + b) + 1 by omega, gauss_succ_succ,
    show a + 1 + b = a + (b + 1) by omega]

/-! ### q-integers and q-factorials -/

theorem qint_zero : qint 0 = 0 := by simp [qint]

theorem qint_succ (n : ℕ) : qint (n + 1) = qint n + X ^ n := by
  simp [qint, sum_range_succ]

theorem qint_succ' (n : ℕ) : qint (n + 1) = 1 + X * qint n := by
  simp only [qint, sum_range_succ', pow_zero, mul_sum, ← pow_succ']
  ring

theorem qint_add (m n : ℕ) : qint (m + n) = qint m + X ^ m * qint n := by
  induction n with
  | zero => simp [qint_zero]
  | succ n ih => rw [← add_assoc, qint_succ, ih, qint_succ, pow_add]; ring

theorem qint_coeff (n k : ℕ) : (qint n).coeff k = if k < n then 1 else 0 := by
  simp [qint, coeff_X_pow]

noncomputable def qfact (n : ℕ) : ℕ[X] := ∏ i ∈ range n, qint (i + 1)

theorem qfact_succ (n : ℕ) : qfact (n + 1) = qfact n * qint (n + 1) := by
  simp [qfact, prod_range_succ]

theorem qint_succ_ne_zero (n : ℕ) : qint (n + 1) ≠ 0 := by
  intro h
  have := congrArg (fun p => p.coeff 0) h
  simp [qint_coeff] at this

theorem qfact_ne_zero (n : ℕ) : qfact n ≠ 0 := by
  simp only [qfact]
  exact prod_ne_zero_iff.mpr fun i _ => qint_succ_ne_zero i

theorem G_qfact (a b : ℕ) : G a b * qfact a * qfact b = qfact (a + b) := by
  induction b generalizing a with
  | zero => simp [G_zero_right, qfact]
  | succ b ihb =>
    induction a with
    | zero => simp [G_zero_left, qfact]
    | succ a iha =>
      have e1 := ihb (a + 1)
      rw [qfact_succ a] at e1
      rw [G_pascal, qfact_succ a, qfact_succ b]
      calc (G (a + 1) b + X ^ (b + 1) * G a (b + 1)) * (qfact a * qint (a + 1)) *
            (qfact b * qint (b + 1))
          = qint (b + 1) * (G (a + 1) b * (qfact a * qint (a + 1)) * qfact b) +
            X ^ (b + 1) * qint (a + 1) * (G a (b + 1) * qfact a * (qfact b * qint (b + 1))) := by
            ring
        _ = qint (b + 1) * qfact (a + 1 + b) +
            X ^ (b + 1) * qint (a + 1) * qfact (a + (b + 1)) := by
            rw [e1, ← qfact_succ b, iha]
        _ = qfact (a + 1 + (b + 1)) := by
            rw [show a + 1 + b = a + b + 1 by omega, show a + (b + 1) = a + b + 1 by omega,
              show a + 1 + (b + 1) = (a + b + 1) + 1 by omega, qfact_succ (a + b + 1),
              show a + b + 1 + 1 = (b + 1) + (a + 1) by omega, qint_add (b + 1) (a + 1)]
            ring

/-- Symmetry of the box: `G a b = G b a`. -/
theorem G_comm (a b : ℕ) : G a b = G b a := by
  have h1 := G_qfact a b
  have h2 := G_qfact b a
  rw [add_comm b a, mul_assoc, mul_comm (qfact b)] at h2
  rw [mul_assoc] at h1
  exact mul_right_cancel₀ (mul_ne_zero (qfact_ne_zero a) (qfact_ne_zero b)) (h1.trans h2.symm)

/-- The second Pascal rule. -/
theorem G_pascal' (a b : ℕ) :
    G (a + 1) (b + 1) = G a (b + 1) + X ^ (a + 1) * G (a + 1) b := by
  rw [G_comm, G_pascal, G_comm (b + 1) a, G_comm b (a + 1)]

theorem G_natDegree_le (a b : ℕ) : (G a b).natDegree ≤ a * b := by
  induction b generalizing a with
  | zero => simp [G_zero_right]
  | succ b ihb =>
    induction a with
    | zero => simp [G_zero_left]
    | succ a iha =>
      rw [G_pascal]
      refine (natDegree_add_le _ _).trans (max_le ((ihb (a + 1)).trans ?_) ?_)
      · exact Nat.mul_le_mul_left _ (by omega)
      · refine (natDegree_mul_le).trans ?_
        have := natDegree_X_pow_le (R := ℕ) (b + 1)
        have := iha
        nlinarith

/-- Palindromicity of `G a b`, of degree `a * b`. -/
theorem G_reflect (a b : ℕ) : reflect (a * b) (G a b) = G a b := by
  induction b generalizing a with
  | zero => rw [G_zero_right, mul_zero, ← C_1, reflect_C]; simp
  | succ b ihb =>
    induction a with
    | zero => rw [G_zero_left, zero_mul, ← C_1, reflect_C]; simp
    | succ a iha =>
      conv_lhs => rw [G_pascal]
      rw [reflect_add]
      have h1 : reflect ((a + 1) * (b + 1)) (G (a + 1) b) = X ^ (a + 1) * G (a + 1) b := by
        rw [show (a + 1) * (b + 1) = (a + 1) + (a + 1) * b by ring,
          show G (a + 1) b = 1 * G (a + 1) b by ring,
          reflect_mul _ _ (by simp) (G_natDegree_le _ _), ← C_1, reflect_C, ihb]
        simp
      have h2 : reflect ((a + 1) * (b + 1)) (X ^ (b + 1) * G a (b + 1)) = G a (b + 1) := by
        rw [show (a + 1) * (b + 1) = (b + 1) + a * (b + 1) by ring,
          reflect_mul _ _ (natDegree_X_pow_le _) (G_natDegree_le _ _), reflect_monomial, iha]
        simp
      rw [h1, h2, G_pascal']
      ring

end JinNebel
