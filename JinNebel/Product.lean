import JinNebel.Criterion

/-!
# The product formula over `ℤ` and integer-indexed coefficients

`(∏_{i=1}^b (1 - q^i)) · G(a,b) = ∏_{i=1}^b (1 - q^{a+i})` in `ℤ[X]`, and the first
differences `dl` of `(1+q)^σ G(a,b)` as coefficients of `F₀ = (1-q) G(a,b)`.
-/

namespace JinNebel

open Polynomial Finset

/-- `G a b` in `ℤ[X]`. -/
noncomputable def Gz (a b : ℕ) : ℤ[X] := (G a b).map (Nat.castRingHom ℤ)

/-- `∏_{i=1}^n (1 - q^i)`. -/
noncomputable def pq (n : ℕ) : ℤ[X] := ∏ i ∈ range n, (1 - X ^ (i + 1))

theorem qfact_map_mul (n : ℕ) :
    (qfact n).map (Nat.castRingHom ℤ) * (1 - X) ^ n = pq n := by
  induction n with
  | zero => simp [qfact, pq]
  | succ n ih =>
    rw [qfact_succ, Polynomial.map_mul, pq, prod_range_succ, ← pq, ← ih, pow_succ]
    have : (qint (n + 1)).map (Nat.castRingHom ℤ) * (1 - X) = 1 - X ^ (n + 1) := by
      simp [qint, Polynomial.map_sum, geom_sum_mul_neg]
    rw [← this]; ring

theorem pq_ne_zero (n : ℕ) : pq n ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i _ h => ?_
  have := congrArg (fun p : ℤ[X] => p.coeff 0) h
  simp [coeff_one, coeff_X_pow] at this

/-- The product formula. -/
theorem pq_mul_Gz (a b : ℕ) : pq b * Gz a b = ∏ i ∈ range b, (1 - X ^ (a + i + 1)) := by
  have h := congrArg (fun p => p.map (Nat.castRingHom ℤ) * (1 - X) ^ (a + b)) (G_qfact a b)
  simp only [Polynomial.map_mul] at h
  rw [qfact_map_mul, pow_add] at h
  have h2 : pq a * (pq b * Gz a b) = pq a * ∏ i ∈ range b, (1 - X ^ (a + i + 1)) := by
    rw [← qfact_map_mul a, ← qfact_map_mul b, Gz]
    calc _ = (G a b).map (Nat.castRingHom ℤ) * (qfact a).map (Nat.castRingHom ℤ) *
          (qfact b).map (Nat.castRingHom ℤ) * ((1 - X) ^ a * (1 - X) ^ b) := by ring
      _ = pq (a + b) := h
      _ = _ := by
        rw [pq, prod_range_add, qfact_map_mul a, pq]
  exact mul_left_cancel₀ (pq_ne_zero a) h2

/-- Low-order part of the numerator. -/
theorem numer_low (a b : ℕ) : ∃ R : ℤ[X],
    ∏ i ∈ range b, (1 - X ^ (a + i + 1)) =
      1 - ∑ i ∈ range b, X ^ (a + i + 1) + X ^ (2 * a + 3) * R := by
  induction b with
  | zero => exact ⟨0, by simp⟩
  | succ b ih =>
    obtain ⟨R, hR⟩ := ih
    rw [prod_range_succ, hR, sum_range_succ]
    cases b with
    | zero =>
      refine ⟨R * (1 - X ^ (a + 1)), ?_⟩
      simp only [range_zero, sum_empty, prod_empty, sub_zero, zero_add] at hR ⊢
      ring
    | succ b =>
      refine ⟨R + X ^ b * ∑ i ∈ range (b + 1), X ^ i - X ^ (a + b + 2) * R, ?_⟩
      have e1 : ∀ i, X ^ (a + (b + 1) + 1) * X ^ (a + i + 1) =
          (X ^ (2 * a + 3) * X ^ b * X ^ i : ℤ[X]) := fun i => by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
      have e2 : (X ^ (a + (b + 1) + 1) * X ^ (2 * a + 3) : ℤ[X]) =
          X ^ (2 * a + 3) * X ^ (a + b + 2) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have e3 : X ^ (a + (b + 1) + 1) * ∑ i ∈ range (b + 1), (X ^ (a + i + 1) : ℤ[X]) =
          X ^ (2 * a + 3) * (X ^ b * ∑ i ∈ range (b + 1), X ^ i) := by
        rw [mul_sum, mul_sum, mul_sum]; refine sum_congr rfl fun i _ => ?_
        rw [e1]; ring
      linear_combination e3 - R * e2

/-! ### Integer-indexed coefficients -/

/-- Coefficients of an integer polynomial indexed by `ℤ`, zero at negative indices. -/
def fz (p : ℤ[X]) (j : ℤ) : ℤ := if j < 0 then 0 else p.coeff j.toNat

theorem fz_neg (p : ℤ[X]) {j : ℤ} (hj : j < 0) : fz p j = 0 := by simp [fz, hj]

theorem fz_add (p q : ℤ[X]) (j : ℤ) : fz (p + q) j = fz p j + fz q j := by
  unfold fz; split_ifs <;> simp

theorem fz_sub (p q : ℤ[X]) (j : ℤ) : fz (p - q) j = fz p j - fz q j := by
  unfold fz; split_ifs <;> simp

theorem fz_X_pow_mul (p : ℤ[X]) (m : ℕ) (j : ℤ) : fz (X ^ m * p) j = fz p (j - m) := by
  unfold fz
  by_cases hj : j < 0
  · simp [hj, show j - m < 0 by omega]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, by omega⟩
    simp only [hj, ite_false, Int.toNat_natCast, coeff_X_pow_mul']
    by_cases hm : m ≤ k
    · rw [ite_eq_left hm, ite_eq_right (by omega), show ((k : ℤ) - m).toNat = k - m by omega]
    · rw [ite_eq_right hm, ite_eq_left (by omega)]

theorem fz_one_sub_X_pow_mul (p : ℤ[X]) (m : ℕ) (j : ℤ) :
    fz ((1 - X ^ m) * p) j = fz p j - fz p (j - m) := by
  rw [sub_mul, one_mul, fz_sub, fz_X_pow_mul]

theorem fz_one_add_X_mul (p : ℤ[X]) (j : ℤ) : fz ((1 + X) * p) j = fz p j + fz p (j - 1) := by
  have := fz_X_pow_mul p 1 j
  rw [pow_one, Nat.cast_one] at this
  rw [add_mul, one_mul, fz_add, this]

theorem fz_one (j : ℤ) : fz 1 j = if j = 0 then 1 else 0 := by
  unfold fz
  by_cases h : j < 0
  · rw [ite_eq_left h, ite_eq_right (by omega)]
  · rw [ite_eq_right h, coeff_one]
    by_cases h0 : j = 0
    · subst h0; simp
    · rw [ite_eq_right (by omega), ite_eq_right h0]

theorem fz_X_pow (m : ℕ) (j : ℤ) : fz (X ^ m) j = if j = m then 1 else 0 := by
  have := fz_X_pow_mul 1 m j
  rw [mul_one] at this
  rw [this, fz_one]
  split_ifs <;> omega

theorem fz_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (j : ℤ) :
    fz (∑ i ∈ s, f i) j = ∑ i ∈ s, fz (f i) j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fz]
  | insert x s hx ih => rw [sum_insert hx, sum_insert hx, fz_add, ih]

/-- Low-order coefficients of the numerator. -/
theorem fz_numer (a b : ℕ) {k : ℤ} (hk : k < 2 * a + 3) :
    fz (∏ i ∈ range b, (1 - X ^ (a + i + 1))) k =
      (if k = 0 then 1 else 0) - ∑ i ∈ range b, (if k = a + i + 1 then 1 else 0) := by
  obtain ⟨R, hR⟩ := numer_low a b
  rw [hR, fz_add, fz_sub, fz_one, fz_sum, fz_X_pow_mul, fz_neg _ (by push_cast; omega)]
  simp [fz_X_pow]

/-! ### First differences as coefficients of `F₀ = (1 - q) G` -/

/-- `F₀ = (1 - q) G(a,b)`. -/
noncomputable def F0 (a b : ℕ) : ℤ[X] := (1 - X) * Gz a b

theorem fz_Gz (a b : ℕ) (j : ℤ) : fz (Gz a b) j = cz (G a b) j := by
  unfold fz cz Gz; split_ifs <;> simp

theorem dl_G (a b : ℕ) (j : ℤ) : dl (G a b) j = fz (F0 a b) j := by
  rw [F0, ← pow_one (X : ℤ[X]), fz_one_sub_X_pow_mul, fz_Gz, fz_Gz, dl]; push_cast; rfl

theorem cz_one_add_X_mul (Q : ℕ[X]) (j : ℤ) : cz ((1 + X) * Q) j = cz Q j + cz Q (j - 1) := by
  have := cz_one_add_X_pow_mul Q 1 j
  simpa using this

theorem dl_Qab (a b d : ℕ) (j : ℤ) :
    dl (Qab a b d) j = fz (F0 a b) j + sigma a b d * fz (F0 a b) (j - 1) := by
  rcases Nat.lt_or_ge (sigma a b d) 1 with h | h
  · have h0 : sigma a b d = 0 := by omega
    rw [Qab, h0, pow_zero, one_mul, dl_G]; simp
  · have h1 : sigma a b d = 1 := le_antisymm (sigma_le_one a b d) h
    rw [Qab, h1, pow_one]
    unfold dl
    rw [cz_one_add_X_mul, cz_one_add_X_mul]
    have e1 := dl_G a b j
    have e2 := dl_G a b (j - 1)
    unfold dl at e1 e2
    push_cast
    linarith

/-- The recurrence: `(∏_{i=2}^b (1 - q^i)) F₀ = ∏_{i=1}^b (1 - q^{a+i})`. -/
theorem F0_rec (a b : ℕ) :
    (∏ i ∈ range b, (1 - X ^ (i + 2))) * F0 a (b + 1) =
      ∏ i ∈ range (b + 1), (1 - X ^ (a + i + 1)) := by
  rw [← pq_mul_Gz, F0, pq, prod_range_succ']
  ring

end JinNebel
