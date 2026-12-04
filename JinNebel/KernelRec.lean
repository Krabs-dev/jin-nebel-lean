import JinNebel.Kernel

/-!
# §4, (B1)–(B2): the kernel `E_b` is a polynomial on each residue class modulo `ℓ`

For `ℓ` divisible by `6` and by `1, …, b`, the series `Kser b · (1 - q^ℓ)^{b-2}` is the
polynomial `(1 - q + q²) · S_6 · ∏_{i=4}^{b} S_i`, `S_i = (1 - q^ℓ)/(1 - q^i)`, of degree
`< (b-2) ℓ`. Hence the recurrence `Σ_j (-1)^j C(b-2, j) E(n - jℓ) = 0` for `n ≥ (b-2)ℓ`, and
by the Gregory–Newton formula `E(ρ + mℓ) = Σ_{k < b-2} C(m,k) Δ^k u(0)` with
`u j = E(ρ + jℓ)`.
-/

namespace JinNebel

open Finset

/-- `Σ_{j<n} q^{m j}`. -/
noncomputable def Sg (m n : ℕ) : Polynomial ℤ := ∑ j ∈ range n, Polynomial.X ^ (m * j)

theorem one_sub_mul_Sg (m n : ℕ) : (1 - Polynomial.X ^ m) * Sg m n = 1 - Polynomial.X ^ (m * n) := by
  rw [Sg, mul_comm]
  simp_rw [pow_mul]
  rw [geom_sum_mul_neg]

theorem Sg_natDegree (m n : ℕ) : (Sg m n).natDegree ≤ m * (n - 1) := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  rw [Polynomial.natDegree_X_pow]
  exact Nat.mul_le_mul_left _ (by simp at hj; omega)

/-- The polynomial `Kser b · (1 - q^ℓ)^{b-2}`. -/
noncomputable def Kpoly (b ℓ : ℕ) : Polynomial ℤ :=
  (1 - Polynomial.X + Polynomial.X ^ 2) * Sg 6 (ℓ / 6) * ∏ i ∈ Ico 3 b, Sg (i + 1) (ℓ / (i + 1))

theorem coe_Sg_mul {m n : ℕ} :
    ((1 - Polynomial.X ^ m : Polynomial ℤ) : PowerSeries ℤ) * (Sg m n : PowerSeries ℤ) =
      1 - PowerSeries.X ^ (m * n) := by
  rw [← Polynomial.coe_mul, one_sub_mul_Sg, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_pow, Polynomial.coe_X]

theorem Kser_mul_eq (b ℓ : ℕ) (hb : 3 ≤ b) (h6 : 6 ∣ ℓ) (hd : ∀ i < b, i + 1 ∣ ℓ) :
    Kser b * (1 - PowerSeries.X ^ ℓ) ^ (b - 2) = (Kpoly b ℓ : PowerSeries ℤ) := by
  have hX : ((1 - Polynomial.X ^ 1 : Polynomial ℤ) : PowerSeries ℤ) = 1 - PowerSeries.X := by simp
  have g0 := one_sub_X_pow_mul_geomS 0
  have g1 := one_sub_X_pow_mul_geomS 1
  have g2 := one_sub_X_pow_mul_geomS 2
  have e6 : (1 - PowerSeries.X ^ ℓ : PowerSeries ℤ) =
      (1 - PowerSeries.X ^ 3) * (1 + PowerSeries.X) * (1 - PowerSeries.X + PowerSeries.X ^ 2) *
        (Sg 6 (ℓ / 6) : PowerSeries ℤ) := by
    have := @coe_Sg_mul 6 (ℓ / 6)
    rw [Nat.mul_div_cancel' h6] at this
    rw [← this]; simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_X]; ring
  have ei : ∀ i ∈ Ico 3 b, geomS i * (1 - PowerSeries.X ^ ℓ) = (Sg (i + 1) (ℓ / (i + 1)) : PowerSeries ℤ) := by
    intro i hi
    have := @coe_Sg_mul (i + 1) (ℓ / (i + 1))
    rw [Nat.mul_div_cancel' (hd i (by simp at hi; omega))] at this
    rw [← this]
    simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
    rw [← mul_assoc, mul_comm (geomS i), one_sub_X_pow_mul_geomS, one_mul]
  have hsplit : ∏ i ∈ range b, geomS i = geomS 0 * geomS 1 * geomS 2 * ∏ i ∈ Ico 3 b, geomS i := by
    rw [← prod_range_mul_prod_Ico _ hb]; simp [prod_range_succ]
  have hpow : (1 - PowerSeries.X ^ ℓ : PowerSeries ℤ) ^ (b - 2) =
      (1 - PowerSeries.X ^ ℓ) * ∏ i ∈ Ico 3 b, (1 - PowerSeries.X ^ ℓ) := by
    rw [prod_const, Nat.card_Ico, ← pow_succ']; congr 1; omega
  have hprod : ((∏ i ∈ Ico 3 b, Sg (i + 1) (ℓ / (i + 1)) : Polynomial ℤ) : PowerSeries ℤ) =
      ∏ i ∈ Ico 3 b, (Sg (i + 1) (ℓ / (i + 1)) : PowerSeries ℤ) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]; rfl
  rw [Kser, hsplit, hpow, Kpoly, Polynomial.coe_mul, Polynomial.coe_mul, hprod,
    ← prod_congr rfl ei, prod_mul_distrib]
  have key : (1 - PowerSeries.X) ^ 2 * (geomS 0 * geomS 1 * geomS 2) * (1 - PowerSeries.X ^ ℓ) =
      ((1 - Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ) *
        (Sg 6 (ℓ / 6) : PowerSeries ℤ) := by
    rw [e6]
    calc _ = ((1 - PowerSeries.X ^ (0 + 1)) * geomS 0) * ((1 - PowerSeries.X ^ (1 + 1)) * geomS 1) *
          ((1 - PowerSeries.X ^ (2 + 1)) * geomS 2) *
          ((1 - PowerSeries.X + PowerSeries.X ^ 2) * (Sg 6 (ℓ / 6) : PowerSeries ℤ)) := by ring
      _ = _ := by
        rw [g0, g1, g2]
        simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
          Polynomial.coe_X]
        ring
  calc _ = ((1 - PowerSeries.X) ^ 2 * (geomS 0 * geomS 1 * geomS 2) * (1 - PowerSeries.X ^ ℓ)) *
        ((∏ i ∈ Ico 3 b, geomS i) * ∏ i ∈ Ico 3 b, (1 - PowerSeries.X ^ ℓ)) := by ring
    _ = _ := by rw [key]

theorem Kpoly_natDegree (b ℓ : ℕ) (hb : 3 ≤ b) (h6 : 6 ∣ ℓ) (hd : ∀ i < b, i + 1 ∣ ℓ)
    (hl : 0 < ℓ) : (Kpoly b ℓ).natDegree < (b - 2) * ℓ := by
  have h6' : 6 ≤ ℓ := Nat.le_of_dvd hl h6
  have hS : ∀ m, 0 < m → m ∣ ℓ → (Sg m (ℓ / m)).natDegree ≤ ℓ - m := fun m hm hdm => by
    refine (Sg_natDegree m _).trans (le_of_eq ?_)
    rw [Nat.mul_sub, Nat.mul_div_cancel' hdm, mul_one]
  have h1 : (1 - Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ).natDegree ≤ 2 := by
    compute_degree!
  have h2 : (∏ i ∈ Ico 3 b, Sg (i + 1) (ℓ / (i + 1))).natDegree ≤ (b - 3) * (ℓ - 4) := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have : ∀ i ∈ Ico 3 b, (Sg (i + 1) (ℓ / (i + 1))).natDegree ≤ ℓ - 4 := fun i hi => by
      simp at hi
      exact (hS (i + 1) (by omega) (hd i (by omega))).trans (by omega)
    refine (sum_le_sum this).trans ?_
    simp
  unfold Kpoly
  refine lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans (add_le_add
    (Polynomial.natDegree_mul_le.trans (add_le_add h1 (hS 6 (by norm_num) h6))) h2)) ?_
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h6'
  simp only [show 3 + c - 3 = c by omega, show 3 + c - 2 = c + 1 by omega,
    show 6 + m - 4 = m + 2 by omega, show 6 + m - 6 = m by omega]
  nlinarith

/-- Hypotheses on the period `ℓ`. -/
structure Period (b ℓ : ℕ) : Prop where
  hb : 3 ≤ b
  pos : 0 < ℓ
  six : 6 ∣ ℓ
  dvd : ∀ i < b, i + 1 ∣ ℓ

/-- (B1) The recurrence with step `ℓ` beyond the degree. -/
theorem E_rec {b ℓ : ℕ} (hP : Period b ℓ) (n : ℕ) (hn : (b - 2) * ℓ ≤ n) :
    ∑ j ∈ range (b - 1), (-1) ^ j * ((b - 2).choose j : ℤ) * Ez b ((n : ℤ) - (j * ℓ : ℕ)) = 0 := by
  have h := congrArg (PowerSeries.coeff n) (Kser_mul_eq b ℓ hP.hb hP.six hP.dvd)
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
    ((Kpoly_natDegree b ℓ hP.hb hP.six hP.dvd hP.pos).trans_le hn)] at h
  rw [← h, sub_eq_neg_add, add_pow, mul_sum, map_sum, show b - 2 + 1 = b - 1 by have := hP.hb; omega]
  refine sum_congr rfl fun j _ => ?_
  rw [show Kser b * ((-PowerSeries.X ^ ℓ) ^ j * 1 ^ (b - 2 - j) * ((b - 2).choose j : PowerSeries ℤ)) =
      PowerSeries.C ((-1) ^ j * ((b - 2).choose j : ℤ)) * (PowerSeries.X ^ (j * ℓ) * Kser b) by
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast, one_pow, mul_one]
      ring,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', Ez]
  by_cases hs : j * ℓ ≤ n
  · rw [ite_eq_left hs, ite_eq_right (by omega), E, show ((n : ℤ) - (j * ℓ : ℕ)).toNat = n - j * ℓ by omega]
  · rw [ite_eq_right hs, ite_eq_left (by omega)]

theorem fwdDiff_iter_zero (k : ℕ) : (fwdDiff 1)^[k] (0 : ℕ → ℤ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; funext x; simp [fwdDiff]

/-- (B2) Gregory–Newton on a residue class. -/
theorem E_class {b ℓ : ℕ} (hP : Period b ℓ) (ρ m : ℕ) :
    E b (ρ + m * ℓ) = ∑ k ∈ range (b - 2),
      (m.choose k : ℤ) * (fwdDiff 1)^[k] (fun j => E b (ρ + j * ℓ)) 0 := by
  set u : ℕ → ℤ := fun j => E b (ρ + j * ℓ) with hu
  have hb := hP.hb
  have hz : (fwdDiff 1)^[b - 2] u = 0 := by
    funext j
    rw [fwdDiff_iter_eq_sum_shift]
    have := E_rec hP (ρ + (j + (b - 2)) * ℓ) (by nlinarith)
    rw [show b - 1 = b - 2 + 1 by omega, ← sum_range_reflect] at this
    rw [Pi.zero_apply, ← this]
    refine sum_congr rfl fun k hk => ?_
    simp only [mem_range] at hk
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show k ≤ b - 2 by omega)
    have e : ((ρ + (j + (b - 2)) * ℓ : ℕ) : ℤ) - ((b - 2 + 1 - 1 - k) * ℓ : ℕ) =
        ((ρ + (j + k) * ℓ : ℕ) : ℤ) := by
      rw [show b - 2 + 1 - 1 - k = r by omega, hr]; push_cast; ring
    rw [show b - 2 + 1 - 1 - k = b - 2 - k by omega] at e ⊢
    rw [Nat.choose_symm (by omega), e, Ez, ite_eq_right (by omega), Int.toNat_natCast, smul_eq_mul, hu]
    simp only [smul_eq_mul, mul_one]
  have hk : ∀ k, b - 2 ≤ k → (fwdDiff 1)^[k] u 0 = 0 := fun k hk => by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm, Function.iterate_add_apply, hz, fwdDiff_iter_zero]; rfl
  have hn := shift_eq_sum_fwdDiff_iter 1 u m 0
  simp only [zero_add, smul_eq_mul, mul_one] at hn
  rw [show E b (ρ + m * ℓ) = u m from rfl, hn]
  simp only [nsmul_eq_mul]
  have hf : ∀ k, (m.choose k : ℤ) * (fwdDiff 1)^[k] u 0 ≠ 0 → k < m + 1 ∧ k < b - 2 := fun k hne => by
    refine ⟨?_, ?_⟩
    · by_contra h; exact hne (by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp)
    · by_contra h; exact hne (by rw [hk k (by omega)]; simp)
  rw [sum_subset (range_subset_range.mpr (le_max_left (m + 1) (b - 2)))
      (fun k _ hk => by by_contra hne; exact hk (mem_range.mpr (hf k hne).1)),
    sum_subset (range_subset_range.mpr (le_max_right (m + 1) (b - 2)))
      (fun k _ hk => by by_contra hne; exact hk (mem_range.mpr (hf k hne).2))]

end JinNebel
