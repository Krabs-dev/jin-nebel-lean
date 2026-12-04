import JinNebel.Centered

/-!
# Reduction (§2 of the note): the conjecture follows from property (1)

Property (1) (`RectUnimodal`): for `1 ≤ b ≤ a` and `1 ≤ d ≤ a + 1`, the polynomial
`P_{a,b,d} = (1 + q^d) (1 + q)^σ [a+b, b]_q` is unimodal, where `σ = 1` if `a b` and
`d` are both even and `σ = 0` otherwise.
-/

namespace JinNebel

open Polynomial

/-- The smoothing exponent `σ`. -/
def sigma (a b d : ℕ) : ℕ := if Even (a * b) ∧ Even d then 1 else 0

/-- Property (1) of the note. -/
def RectUnimodal : Prop :=
  ∀ a b d : ℕ, 1 ≤ b → b ≤ a → 1 ≤ d → d ≤ a + 1 →
    Unimodal ((1 + X ^ d) * (1 + X) ^ sigma a b d * gauss (a + b) b)

/-- Property (1) restricted to the two shifts actually used: `d = b + 1` and `d = a + 1`. -/
def RectUnimodal₂ : Prop :=
  ∀ a b d : ℕ, 1 ≤ b → b ≤ a → (d = b + 1 ∨ d = a + 1) →
    Unimodal ((1 + X ^ d) * (1 + X) ^ sigma a b d * gauss (a + b) b)

theorem RectUnimodal.two (H : RectUnimodal) : RectUnimodal₂ :=
  fun a b d hb hba hd => H a b d hb hba (by omega) (by omega)

theorem palin_one_add_X : Palin 1 (1 + X : ℕ[X]) := by
  simpa using palin_one_add_X_pow 1

theorem cu_qint (j : ℕ) (hj : 1 ≤ j) : CU (j - 1) (qint j) :=
  (CU.interval 0 j (by omega)).of_eq (by simp)

/-- (1) in box coordinates, for either orientation of the box. -/
theorem rect_box (H : RectUnimodal₂) (a b n : ℕ) (hb : 1 ≤ b) (ha : 1 ≤ a)
    (hn : n = b + 1) :
    Unimodal ((1 + X ^ n) * (1 + X) ^ sigma a b n * G a b) := by
  rcases le_total b a with hba | hab
  · exact H a b n hb hba (Or.inl hn)
  · have := H b a n ha hab (Or.inr hn)
    rwa [sigma, mul_comm b a, ← sigma, ← G, G_comm b a] at this

theorem main_of_rect₂ (H : RectUnimodal₂) : Conjecture := by
  intro m n hn hnm
  rcases Nat.lt_or_ge n 2 with hn1 | hn2
  · -- n = 1 : the polynomial is `1 + q`
    obtain rfl : n = 1 := by omega
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    rw [gauss_zero_right, pow_one, mul_one]
    exact ((cu_qint 2 (by norm_num)).of_eq (by simp [qint, Finset.sum_range_succ])).unimodal
  -- box `a × b` with `b = n - 1`, `a = m - n + 1`
  set b := n - 1 with hb
  set a := m - n + 1 with ha
  have hm : gauss m (n - 1) = G a b := by
    simp only [G]; congr 1; omega
  rw [hm]
  have HP := rect_box H a b n (by omega) (by omega) (by omega)
  have hG := palin_G a b
  refine ⟨fun hodd => ?_, fun heven j hj hj2 => ?_⟩
  · have hs : sigma a b n = 0 := by
      simp [sigma, Nat.not_even_iff_odd.mpr hodd]
    simpa [hs] using HP
  · by_cases hab : Even (a * b)
    · -- σ = 1 : odd degree, then multiply by `[j/2]_{q²}`
      have hs : sigma a b n = 1 := by simp [sigma, hab, heven]
      rw [hs, pow_one] at HP
      have hpal : Palin (n + 1 + a * b) ((1 + X ^ n) * (1 + X) * G a b) :=
        ((palin_one_add_X_pow n).mul palin_one_add_X).mul hG
      have hcu := CU_of_palin_unimodal hpal HP
      obtain ⟨h, rfl⟩ : ∃ h, j = 2 * h := ⟨j / 2, by obtain ⟨k, hk⟩ := hj; omega⟩
      have hodd : (n + 1 + a * b) % 2 = 1 := by
        obtain ⟨k, hk⟩ := heven; obtain ⟨l, hl⟩ := hab; omega
      have := hcu.mul_qint_sq hodd (h := h) (by omega) (D' := n + a * b + 2 * h - 1) (by omega)
      refine (this.of_eq ?_).unimodal
      rw [qint_two_mul]; ring
    · -- σ = 0 : multiply by `[j]_q` directly
      have hs : sigma a b n = 0 := by simp [sigma, hab]
      rw [hs, pow_zero, mul_one] at HP
      have hpal : Palin (n + a * b) ((1 + X ^ n) * G a b) := (palin_one_add_X_pow n).mul hG
      have hcu := (CU_of_palin_unimodal hpal HP).mul (cu_qint j (by omega))
      exact (hcu.of_eq (by ring)).unimodal

theorem main_of_rect (H : RectUnimodal) : Conjecture := main_of_rect₂ H.two

end JinNebel
