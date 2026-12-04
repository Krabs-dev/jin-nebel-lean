import JinNebel.Product

/-!
# §4, the kernel `E` and the subset expansion of second differences

`E_b(k) = [q^k] (1-q)^2 / ∏_{i=1}^b (1-q^i)` (zero for `k < 0`), and
`[q^v] (1-q)^2 G(a,b) = ∑_{J ⊆ {1..b}} (-1)^{|J|} E_b(v - ∑_{i∈J} (a+i))`
(Section 4 of the note), from the product formula `∏(1-q^i) G(a,b) = ∏(1-q^{a+i})`.
-/

namespace JinNebel

open Finset

/-- `1/(1 - q^(i+1))` as a power series. -/
noncomputable def geomS (i : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if (i + 1) ∣ n then 1 else 0

theorem one_sub_X_pow_mul_geomS (i : ℕ) : (1 - PowerSeries.X ^ (i + 1)) * geomS i = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one, geomS,
    PowerSeries.coeff_mk]
  by_cases hn : i + 1 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hd : (i + 1 ∣ i + 1 + m) ↔ (i + 1 ∣ m) := Nat.dvd_add_right (dvd_refl _)
    simp only [hd, show i + 1 + m - (i + 1) = m by omega, PowerSeries.coeff_mk,
      show i + 1 + m ≠ 0 by omega, ite_false, hn, ite_true, sub_self]
  · have hd : (i + 1 ∣ n) ↔ n = 0 := ⟨fun h => by
      by_contra h0; have := Nat.le_of_dvd (by omega) h; omega, fun h => h ▸ dvd_zero _⟩
    simp only [hd, hn, ite_false, sub_zero]

/-- The series `(1-q)^2 / ∏_{i=1}^b (1-q^i)`. -/
noncomputable def Kser (b : ℕ) : PowerSeries ℤ :=
  (1 - PowerSeries.X) ^ 2 * ∏ i ∈ range b, geomS i

/-- The kernel `E_b(k)`, `k ∈ ℕ`. -/
noncomputable def E (b k : ℕ) : ℤ := PowerSeries.coeff k (Kser b)

/-- The kernel indexed by integers, zero at negative indices. -/
noncomputable def Ez (b : ℕ) (k : ℤ) : ℤ := if k < 0 then 0 else E b k.toNat

theorem coe_pq (b : ℕ) :
    ((pq b : Polynomial ℤ) : PowerSeries ℤ) = ∏ i ∈ range b, (1 - PowerSeries.X ^ (i + 1)) := by
  rw [pq, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  simp [Polynomial.coeToPowerSeries.ringHom_apply]

theorem Kser_mul_pq (b : ℕ) : Kser b * (pq b : PowerSeries ℤ) = (1 - PowerSeries.X) ^ 2 := by
  rw [coe_pq, Kser, mul_assoc, ← prod_mul_distrib]
  simp_rw [mul_comm (geomS _), one_sub_X_pow_mul_geomS]
  simp

theorem second_diff_ser (a b : ℕ) :
    (1 - PowerSeries.X) ^ 2 * ((Gz a b : Polynomial ℤ) : PowerSeries ℤ) =
      Kser b * ∏ i ∈ range b, (1 - PowerSeries.X ^ (a + i + 1)) := by
  have h := congrArg (fun p : Polynomial ℤ => (p : PowerSeries ℤ)) (pq_mul_Gz a b)
  simp only [Polynomial.coe_mul] at h
  rw [← Kser_mul_pq, mul_assoc, h, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  simp [Polynomial.coeToPowerSeries.ringHom_apply]

theorem prod_one_sub_X_pow (b a : ℕ) :
    ∏ i ∈ range b, (1 - PowerSeries.X ^ (a + i + 1) : PowerSeries ℤ) =
      ∑ t ∈ (range b).powerset, (-1) ^ t.card * PowerSeries.X ^ (∑ i ∈ t, (a + i + 1)) := by
  have : ∀ i, (1 - PowerSeries.X ^ (a + i + 1) : PowerSeries ℤ) =
      (-PowerSeries.X ^ (a + i + 1)) + 1 := fun i => by ring
  simp_rw [this, prod_add, prod_const_one, mul_one]
  refine sum_congr rfl fun t _ => ?_
  rw [show (fun i => -PowerSeries.X ^ (a + i + 1) : ℕ → PowerSeries ℤ) =
      fun i => (-1) * PowerSeries.X ^ (a + i + 1) from funext fun i => by ring,
    prod_mul_distrib, prod_const, prod_pow_eq_pow_sum]

/-- **Subset expansion**: the second differences of `G(a,b)` through the kernel. -/
theorem fz_second (a b : ℕ) (v : ℤ) :
    fz ((1 - Polynomial.X) ^ 2 * Gz a b) v =
      ∑ t ∈ (range b).powerset, (-1) ^ t.card * Ez b (v - ∑ i ∈ t, (a + i + 1 : ℕ)) := by
  by_cases hv : v < 0
  · rw [fz_neg _ hv]
    refine (sum_eq_zero fun t _ => ?_).symm
    rw [Ez, ite_eq_left (by omega), mul_zero]
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, v = n := ⟨v.toNat, by omega⟩
  have hc : ((1 - Polynomial.X) ^ 2 * Gz a b).coeff n =
      PowerSeries.coeff n ((1 - PowerSeries.X) ^ 2 * ((Gz a b : Polynomial ℤ) : PowerSeries ℤ)) := by
    rw [← Polynomial.coeff_coe, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_X]
  rw [fz, ite_eq_right hv, Int.toNat_natCast, hc, second_diff_ser, prod_one_sub_X_pow, mul_sum, map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [show Kser b * ((-1) ^ t.card * PowerSeries.X ^ (∑ i ∈ t, (a + i + 1))) =
      PowerSeries.C ((-1 : ℤ) ^ t.card) * (PowerSeries.X ^ (∑ i ∈ t, (a + i + 1)) * Kser b) by
      simp only [map_pow, map_neg, map_one]; ring,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', Ez]
  by_cases hs : ∑ i ∈ t, (a + i + 1) ≤ n
  · rw [ite_eq_left hs, ite_eq_right (by omega), E]
    rw [show ((n : ℤ) - ((∑ i ∈ t, (a + i + 1) : ℕ) : ℤ)).toNat = n - ∑ i ∈ t, (a + i + 1) by omega]
  · rw [ite_eq_right hs, ite_eq_left (by omega)]

end JinNebel
