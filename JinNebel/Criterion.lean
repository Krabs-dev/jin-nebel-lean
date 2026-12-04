import JinNebel.Sylvester
import JinNebel.Reduction

/-!
# Criterion (2): unimodality of `(1 + q^d) Q` for `Q` symmetric unimodal

With integer-indexed coefficients `cz Q j` (zero for `j < 0`) and first differences
`dl Q j = cz Q j - cz Q (j-1)`, for `Q` palindromic of degree `D` and increasing to the
middle, `(1+q^d) Q` is unimodal as soon as `dl Q (D+1-k) ≤ dl Q (k-d)` for
`D < 2k ≤ D + d` (`unimodal_of_crit`).
-/

namespace JinNebel

open Polynomial

/-- Coefficients indexed by integers, zero at negative indices. -/
def cz (Q : ℕ[X]) (j : ℤ) : ℤ := if j < 0 then 0 else (Q.coeff j.toNat : ℤ)

/-- First differences. -/
def dl (Q : ℕ[X]) (j : ℤ) : ℤ := cz Q j - cz Q (j - 1)

theorem cz_nat (Q : ℕ[X]) (k : ℕ) : cz Q k = Q.coeff k := by simp [cz]

theorem cz_one_add_X_pow_mul (Q : ℕ[X]) (d : ℕ) (j : ℤ) :
    cz ((1 + X ^ d) * Q) j = cz Q j + cz Q (j - d) := by
  unfold cz
  by_cases hj : j < 0
  · simp [hj, show j - d < 0 by omega]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, by omega⟩
    simp only [hj, ite_false, Int.toNat_natCast, add_mul, one_mul, coeff_add, coeff_X_pow_mul',
      Nat.cast_add]
    by_cases hd : d ≤ k
    · rw [ite_eq_left hd, ite_eq_right (by omega), show ((k : ℤ) - d).toNat = k - d by omega]
    · rw [ite_eq_right hd, ite_eq_left (by omega)]; simp

theorem Palin.cz_symm {D : ℕ} {Q : ℕ[X]} (h : Palin D Q) (j : ℤ) : cz Q j = cz Q (D - j) := by
  unfold cz
  by_cases hj : j < 0
  · rw [ite_eq_left hj, ite_eq_right (by omega), h.coeff_gt (by omega)]; simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, by omega⟩
    rw [ite_eq_right hj, Int.toNat_natCast]
    by_cases hk : k ≤ D
    · rw [ite_eq_right (by omega), h.coeff_eq hk, show ((D : ℤ) - k).toNat = D - k by omega]
    · rw [ite_eq_left (by omega), h.coeff_gt (by omega)]; simp

theorem Palin.dl_symm {D : ℕ} {Q : ℕ[X]} (h : Palin D Q) (j : ℤ) :
    dl Q j = - dl Q (D + 1 - j) := by
  unfold dl
  rw [h.cz_symm j, h.cz_symm (j - 1), show (D : ℤ) + 1 - j - 1 = D - j by ring,
    show (D : ℤ) - (j - 1) = D + 1 - j by ring]
  ring

theorem MonoMid.dl_nonneg {D : ℕ} {Q : ℕ[X]} (h : MonoMid D Q) {j : ℤ} (hj : 2 * j ≤ D) :
    0 ≤ dl Q j := by
  unfold dl cz
  by_cases h0 : j < 0
  · simp [h0, show j - 1 < 0 by omega]
  · by_cases h1 : j - 1 < 0
    · simp [h0, h1]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨(j - 1).toNat, by omega⟩
      rw [ite_eq_right h0, ite_eq_right h1, show ((k : ℤ) + 1).toNat = k + 1 by omega,
        show ((k : ℤ) + 1 - 1).toNat = k by omega, sub_nonneg]
      exact_mod_cast h k (k + 1) (by omega) (by omega)

theorem monoMid_of_step {D : ℕ} {p : ℕ[X]}
    (h : ∀ k, 2 * (k + 1) ≤ D → p.coeff k ≤ p.coeff (k + 1)) : MonoMid D p := by
  intro i j hij hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact (ih (by omega) (by omega)).trans (h (i + d) (by omega))

theorem monoMid_of_dl {D : ℕ} {p : ℕ[X]} (h : ∀ k : ℤ, 1 ≤ k → 2 * k ≤ D → 0 ≤ dl p k) :
    MonoMid D p := by
  refine monoMid_of_step fun k hk => ?_
  have := h (k + 1) (by omega) (by omega)
  unfold dl at this
  rw [show ((k : ℤ) + 1 - 1) = k by ring, ← Nat.cast_one, ← Nat.cast_add, cz_nat, cz_nat] at this
  omega

/-- **Criterion (2)**. -/
theorem unimodal_of_crit {D d : ℕ} {Q : ℕ[X]} (hpal : Palin D Q) (hm : MonoMid D Q)
    (hc : ∀ k : ℤ, (D : ℤ) < 2 * k → 2 * k ≤ D + d → dl Q (D + 1 - k) ≤ dl Q (k - d)) :
    Unimodal ((1 + X ^ d) * Q) := by
  have hP : Palin (d + D) ((1 + X ^ d) * Q) := (palin_one_add_X_pow d).mul hpal
  refine unimodal_of_palin_monoMid hP (monoMid_of_dl fun k hk1 hk2 => ?_)
  have e : dl ((1 + X ^ d) * Q) k = dl Q k + dl Q (k - d) := by
    unfold dl; rw [cz_one_add_X_pow_mul, cz_one_add_X_pow_mul]; ring_nf
  rw [e]
  by_cases hkD : 2 * k ≤ D
  · exact add_nonneg (hm.dl_nonneg hkD) (hm.dl_nonneg (by omega))
  · rw [hpal.dl_symm k]
    have := hc k (by omega) (by push_cast at hk2 ⊢; omega)
    linarith

/-! ### Specialization to `P_{a,b,d}` -/

/-- `Q_{a,b,d} = (1+q)^σ G(a,b)`. -/
noncomputable def Qab (a b d : ℕ) : ℕ[X] := (1 + X) ^ sigma a b d * G a b

theorem cu_one_add_X_pow (σ : ℕ) (hσ : σ ≤ 1) : CU σ ((1 + X : ℕ[X]) ^ σ) := by
  interval_cases σ
  · exact (CU.interval 0 1 (by norm_num)).of_eq (by simp [qint])
  · exact (CU.interval 0 2 (by norm_num)).of_eq (by simp [qint, Finset.sum_range_succ])

theorem sigma_le_one (a b d : ℕ) : sigma a b d ≤ 1 := by
  unfold sigma; split_ifs <;> norm_num

theorem Qab_CU (a b d : ℕ) : CU (sigma a b d + a * b) (Qab a b d) :=
  (cu_one_add_X_pow _ (sigma_le_one a b d)).mul (G_CU a b)

/-- The inequality (2) for `P_{a,b,d}`. -/
def Crit (a b d : ℕ) : Prop :=
  ∀ k : ℤ, ((sigma a b d + a * b : ℕ) : ℤ) < 2 * k →
    2 * k ≤ (sigma a b d + a * b : ℕ) + d →
    dl (Qab a b d) ((sigma a b d + a * b : ℕ) + 1 - k) ≤ dl (Qab a b d) (k - d)

theorem target_of_crit {a b d : ℕ} (h : Crit a b d) :
    Unimodal ((1 + X ^ d) * (1 + X) ^ sigma a b d * gauss (a + b) b) := by
  have := unimodal_of_crit (Qab_CU a b d).palin (Qab_CU a b d).monoMid h
  rwa [Qab, ← mul_assoc] at this

/-- Band version (used by the analytic regimes): if `(1+q^d) G` increases on the band
`D < 2k ≤ D + d`, the target holds. -/
theorem target_of_band {a b d : ℕ}
    (h : ∀ k : ℤ, ((a * b : ℕ) : ℤ) < 2 * k → 2 * k ≤ (a * b : ℕ) + d →
      0 ≤ dl ((1 + X ^ d) * G a b) k) :
    Unimodal ((1 + X ^ d) * (1 + X) ^ sigma a b d * gauss (a + b) b) := by
  have hP : Palin (d + a * b) ((1 + X ^ d) * G a b) := (palin_one_add_X_pow d).mul (palin_G a b)
  have hM : MonoMid (d + a * b) ((1 + X ^ d) * G a b) := by
    refine monoMid_of_dl fun k hk1 hk2 => ?_
    by_cases hk : 2 * k ≤ (a * b : ℕ)
    · have e : dl ((1 + X ^ d) * G a b) k = dl (G a b) k + dl (G a b) (k - d) := by
        unfold dl; rw [cz_one_add_X_pow_mul, cz_one_add_X_pow_mul]; ring_nf
      rw [e]
      exact add_nonneg ((G_CU a b).monoMid.dl_nonneg hk)
        ((G_CU a b).monoMid.dl_nonneg (by omega))
    · exact h k (by omega) (by push_cast at hk2 ⊢; omega)
  have hcu := (CU_of_palin_monoMid hP hM).mul (cu_one_add_X_pow _ (sigma_le_one a b d))
  refine (hcu.of_eq ?_).unimodal
  simp only [G]; ring

end JinNebel
