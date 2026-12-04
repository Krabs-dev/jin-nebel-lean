import JinNebel.Gauss

/-!
# Palindromic polynomials and sums of centred intervals

* `Palin D p` : `p` has degree `≤ D` and `X^D p(1/X) = p`.
* `CU D p` : `p` is a sum (with repetition) of centred intervals `X^i [s]_q`,
  `2 i + s = D + 1`, i.e. a symmetric unimodal polynomial with centre `D / 2`.

Main facts: `CU` is stable under products (`CU.mul`), `CU D p ↔ Palin D p ∧ Unimodal p`
(`CU.unimodal`, `CU_of_palin_unimodal`), and the `[2h]_q = (1+q)[h]_{q²}` step
(`CU.mul_qint_sq`).
-/

namespace JinNebel

open Polynomial Finset

/-! ### Palindromic polynomials -/

def Palin (D : ℕ) (p : ℕ[X]) : Prop := p.natDegree ≤ D ∧ reflect D p = p

theorem Palin.coeff_eq {D : ℕ} {p : ℕ[X]} (h : Palin D p) {k : ℕ} (hk : k ≤ D) :
    p.coeff k = p.coeff (D - k) := by
  conv_lhs => rw [← h.2]
  rw [coeff_reflect, revAt_le hk]

theorem Palin.coeff_gt {D : ℕ} {p : ℕ[X]} (h : Palin D p) {k : ℕ} (hk : D < k) :
    p.coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h.1 hk)

theorem Palin.of_coeff {D : ℕ} {p : ℕ[X]} (h1 : ∀ k, k ≤ D → p.coeff k = p.coeff (D - k))
    (h2 : ∀ k, D < k → p.coeff k = 0) : Palin D p := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun k hk => h2 k (by exact_mod_cast hk), ?_⟩
  ext k
  rw [coeff_reflect]
  by_cases hk : k ≤ D
  · rw [revAt_le hk, h1 k hk]
  · rw [revAt_eq_self_of_lt (by omega)]

theorem Palin.add {D : ℕ} {p q : ℕ[X]} (hp : Palin D p) (hq : Palin D q) : Palin D (p + q) :=
  ⟨(natDegree_add_le _ _).trans (max_le hp.1 hq.1), by rw [reflect_add, hp.2, hq.2]⟩

theorem Palin.mul {D E : ℕ} {p q : ℕ[X]} (hp : Palin D p) (hq : Palin E q) :
    Palin (D + E) (p * q) :=
  ⟨natDegree_mul_le.trans (add_le_add hp.1 hq.1), by rw [reflect_mul _ _ hp.1 hq.1, hp.2, hq.2]⟩

theorem palin_one : Palin 0 (1 : ℕ[X]) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, reflect_C]; simp

theorem palin_one_add_X_pow (d : ℕ) : Palin d (1 + X ^ d) := by
  refine ⟨(natDegree_add_le _ _).trans (max_le (by simp) (natDegree_X_pow_le _)), ?_⟩
  rw [reflect_add, ← C_1, reflect_C, reflect_monomial, revAt_le le_rfl]
  simp [add_comm]

theorem palin_G (a b : ℕ) : Palin (a * b) (G a b) := ⟨G_natDegree_le a b, G_reflect a b⟩

/-! ### Symmetric unimodal polynomials -/

/-- Increasing up to the middle `D / 2`. -/
def MonoMid (D : ℕ) (p : ℕ[X]) : Prop := ∀ i j, i ≤ j → 2 * j ≤ D → p.coeff i ≤ p.coeff j

theorem unimodal_of_palin_monoMid {D : ℕ} {p : ℕ[X]} (hp : Palin D p) (hm : MonoMid D p) :
    Unimodal p := by
  refine ⟨D / 2, fun i j hij hj => hm i j hij (by omega), fun i j hi hij => ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hij'
  · exact le_rfl
  by_cases hjD : D < j
  · rw [hp.coeff_gt hjD]; exact Nat.zero_le _
  push Not at hjD
  rw [hp.coeff_eq hjD]
  by_cases hi2 : 2 * i ≤ D
  · exact hm _ _ (by omega) hi2
  · rw [hp.coeff_eq (show i ≤ D by omega)]
    exact hm _ _ (by omega) (by omega)

theorem monoMid_of_palin_unimodal {D : ℕ} {p : ℕ[X]} (hp : Palin D p) (hu : Unimodal p) :
    MonoMid D p := by
  obtain ⟨c, hup, hdown⟩ := hu
  intro i j hij hj
  by_cases hjc : j ≤ c
  · exact hup i j hij hjc
  by_cases hic : c ≤ i
  · -- both on the decreasing side; reflect
    rw [hp.coeff_eq (show i ≤ D by omega), hp.coeff_eq (show j ≤ D by omega)]
    exact hdown _ _ (by omega) (by omega)
  · -- i < c < j ≤ D/2
    calc p.coeff i ≤ p.coeff c := hup i c (by omega) le_rfl
      _ = p.coeff (D - c) := hp.coeff_eq (by omega)
      _ ≤ p.coeff (D - j) := hdown _ _ (by omega) (by omega)
      _ = p.coeff j := (hp.coeff_eq (by omega)).symm

/-! ### Sums of centred intervals -/

inductive CU (D : ℕ) : ℕ[X] → Prop
  | zero : CU D 0
  | interval (i s : ℕ) (h : 2 * i + s = D + 1) : CU D (X ^ i * qint s)
  | add {p q : ℕ[X]} : CU D p → CU D q → CU D (p + q)

theorem CU.of_eq {D : ℕ} {p q : ℕ[X]} (h : CU D p) (e : p = q) : CU D q := e ▸ h

theorem CU.C_mul {D : ℕ} {p : ℕ[X]} (h : CU D p) (n : ℕ) : CU D (C n * p) := by
  induction n with
  | zero => simpa using CU.zero
  | succ n ih => exact (ih.add h).of_eq (by simp [add_mul])

theorem CU.sum {D : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℕ[X]) (h : ∀ i ∈ s, CU D (f i)) :
    CU D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CU.zero
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem CU.X_pow_mul {D : ℕ} {p : ℕ[X]} (h : CU D p) (k : ℕ) {D' : ℕ} (hD : D' = D + 2 * k) :
    CU D' (X ^ k * p) := by
  induction h with
  | zero => simpa using CU.zero
  | interval i s hi =>
    exact (CU.interval (k + i) s (by omega)).of_eq (by ring)
  | add _ _ ihp ihq => exact (ihp.add ihq).of_eq (by ring)

theorem qint_mul_qint (s t : ℕ) :
    qint (s + 1) * qint (t + 1) = qint (s + t + 1) + X * (qint s * qint t) := by
  induction s generalizing t with
  | zero => simp [qint_zero, qint_succ' 0]
  | succ s ih =>
    cases t with
    | zero =>
      rw [show qint (0 + 1) = 1 by simp [qint], qint_zero]; simp
    | succ t =>
      have e1 : qint (s + 1 + 1) = 1 + X * qint (s + 1) := qint_succ' _
      have e2 := ih (t + 1)
      have e3 : qint (s + 1) = 1 + X * qint s := qint_succ' _
      have e4 : qint (s + 1 + (t + 1) + 1) = 1 + X * qint (s + (t + 1) + 1) := by
        rw [show s + 1 + (t + 1) + 1 = s + (t + 1) + 1 + 1 by omega, qint_succ']
      have e5 : qint (t + 1 + 1) = 1 + X * qint (t + 1) := qint_succ' _
      calc qint (s + 1 + 1) * qint (t + 1 + 1)
          = qint (t + 1 + 1) + X * (qint (s + 1) * qint (t + 1 + 1)) := by rw [e1]; ring
        _ = qint (t + 1 + 1) + X * (qint (s + (t + 1) + 1) + X * (qint s * qint (t + 1))) := by
            rw [e2]
        _ = (1 + X * qint (s + (t + 1) + 1)) + X * ((1 + X * qint s) * qint (t + 1)) := by
            rw [e5]; ring
        _ = qint (s + 1 + (t + 1) + 1) + X * (qint (s + 1) * qint (t + 1)) := by
            rw [← e3, ← e4]

theorem CU.interval_mul_interval (s : ℕ) :
    ∀ t k D : ℕ, 2 * k + s + t = D + 2 → CU D (X ^ k * (qint s * qint t)) := by
  induction s with
  | zero => intro t k D _; simpa [qint_zero] using CU.zero
  | succ s ih =>
    intro t k D h
    cases t with
    | zero => simpa [qint_zero] using CU.zero
    | succ t =>
      rw [_root_.JinNebel.qint_mul_qint, mul_add]
      refine (CU.interval k (s + t + 1) (by omega)).add ?_
      exact (ih t (k + 1) D (by omega)).of_eq (by ring)

theorem CU.mul {D E : ℕ} {p q : ℕ[X]} (hp : CU D p) (hq : CU E q) : CU (D + E) (p * q) := by
  induction hp with
  | zero => simpa using CU.zero
  | add _ _ ihp ihq => exact (ihp.add ihq).of_eq (by ring)
  | interval i s hi =>
    induction hq with
    | zero => simpa using CU.zero
    | add _ _ ihp ihq => exact (ihp.add ihq).of_eq (by ring)
    | interval j t hj =>
      exact (CU.interval_mul_interval s t (i + j) (D + E) (by omega)).of_eq (by ring)

theorem coeff_X_pow_mul_qint (i s k : ℕ) :
    (X ^ i * qint s).coeff k = if i ≤ k ∧ k < i + s then 1 else 0 := by
  rw [mul_comm, coeff_mul_X_pow', qint_coeff]
  split_ifs <;> omega

theorem CU.palin {D : ℕ} {p : ℕ[X]} (h : CU D p) : Palin D p := by
  induction h with
  | zero => exact ⟨by simp, by simp⟩
  | add _ _ ihp ihq => exact ihp.add ihq
  | interval i s hi =>
    refine Palin.of_coeff (fun k hk => ?_) (fun k hk => ?_)
    · rw [coeff_X_pow_mul_qint, coeff_X_pow_mul_qint]
      split_ifs <;> omega
    · rw [coeff_X_pow_mul_qint]
      split_ifs <;> omega

theorem CU.monoMid {D : ℕ} {p : ℕ[X]} (h : CU D p) : MonoMid D p := by
  induction h with
  | zero => intro i j _ _; simp
  | add _ _ ihp ihq =>
    intro i j hij hj
    simp only [coeff_add]
    exact add_le_add (ihp i j hij hj) (ihq i j hij hj)
  | interval i s hi =>
    intro k l hkl hl
    rw [coeff_X_pow_mul_qint, coeff_X_pow_mul_qint]
    split_ifs <;> omega

theorem CU.unimodal {D : ℕ} {p : ℕ[X]} (h : CU D p) : Unimodal p :=
  unimodal_of_palin_monoMid h.palin h.monoMid

/-- Converse: a palindromic polynomial increasing to the middle is a sum of
centred intervals (telescoping of the first differences). -/
theorem CU_of_palin_monoMid {D : ℕ} {p : ℕ[X]} (hp : Palin D p) (hm : MonoMid D p) :
    CU D p := by
  -- multiplicity of the interval starting at `i`
  let c : ℕ → ℕ := fun i => p.coeff i - (if i = 0 then 0 else p.coeff (i - 1))
  have hsum : ∀ n, 2 * n ≤ D → ∑ i ∈ range (n + 1), c i = p.coeff n := by
    intro n hn
    induction n with
    | zero => simp [c]
    | succ n ih =>
      rw [sum_range_succ, ih (by omega)]
      have := hm n (n + 1) (by omega) hn
      simp only [c, Nat.add_sub_cancel, Nat.add_one_ne_zero, ↓reduceIte]
      omega
  have key : p = ∑ i ∈ range (D / 2 + 1), C (c i) * (X ^ i * qint (D + 1 - 2 * i)) := by
    ext k
    rw [finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow_mul_qint, mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    by_cases hk : k ≤ D
    · have hf : (range (D / 2 + 1)).filter (fun i => i ≤ k ∧ k < i + (D + 1 - 2 * i)) =
          range (min k (D - k) + 1) := by
        ext i; simp only [mem_filter, mem_range]; omega
      rw [hf, hsum _ (by omega)]
      rcases le_total k (D - k) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, ← hp.coeff_eq hk]
    · have hf : (range (D / 2 + 1)).filter (fun i => i ≤ k ∧ k < i + (D + 1 - 2 * i)) = ∅ := by
        ext i; simp only [mem_filter, mem_range]; simp; omega
      rw [hf, sum_empty, hp.coeff_gt (by omega)]
  rw [key]
  exact CU.sum _ _ fun i hi =>
    (CU.interval i (D + 1 - 2 * i) (by simp at hi; omega)).C_mul (c i)

theorem CU_of_palin_unimodal {D : ℕ} {p : ℕ[X]} (hp : Palin D p) (hu : Unimodal p) :
    CU D p :=
  CU_of_palin_monoMid hp (monoMid_of_palin_unimodal hp hu)

/-! ### The factor `[2h]_q = (1+q) [h]_{q²}` -/

theorem qint_two_mul (h : ℕ) : qint (2 * h) = (1 + X) * (qint h).comp (X ^ 2) := by
  induction h with
  | zero => simp [qint_zero]
  | succ h ih =>
    rw [show 2 * (h + 1) = 2 * h + 1 + 1 by ring, qint_succ, qint_succ, ih, qint_succ,
      add_comp, X_pow_comp]
    ring

theorem CU.expand {F : ℕ} {p : ℕ[X]} (h : CU F p) :
    CU (2 * F + 1) ((1 + X) * p.comp (X ^ 2)) := by
  induction h with
  | zero => simpa using CU.zero
  | add _ _ ihp ihq => exact (ihp.add ihq).of_eq (by rw [add_comp]; ring)
  | interval i s hi =>
    refine (CU.interval (2 * i) (2 * s) (by omega)).of_eq ?_
    rw [qint_two_mul, mul_comp, X_pow_comp, ← pow_mul]
    ring

/-- Multiplying an odd-degree symmetric unimodal polynomial by `[h]_{q²}`. -/
theorem CU.mul_qint_sq {E : ℕ} {P : ℕ[X]} (hP : CU E P) (hE : E % 2 = 1) {h : ℕ} (hh : 1 ≤ h)
    {D' : ℕ} (hD : D' + 2 = E + 2 * h) : CU D' (P * (qint h).comp (X ^ 2)) := by
  induction hP with
  | zero => simpa using CU.zero
  | add _ _ ihp ihq => exact (ihp.add ihq).of_eq (by ring)
  | interval i s hi =>
    obtain ⟨r, rfl⟩ : ∃ r, s = 2 * r := ⟨s / 2, by omega⟩
    cases r with
    | zero => simpa [qint_zero] using CU.zero
    | succ r =>
      obtain ⟨F, hF⟩ : ∃ F, F + 2 = r + 1 + h := ⟨r + h - 1, by omega⟩
      have h1 : CU F (qint (r + 1) * qint h) :=
        (CU.interval_mul_interval (r + 1) h 0 F (by omega)).of_eq (by ring)
      refine (h1.expand.X_pow_mul i (by omega)).of_eq ?_
      rw [qint_two_mul, mul_comp]
      ring

end JinNebel
