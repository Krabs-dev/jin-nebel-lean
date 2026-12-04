import JinNebel.Criterion

/-!
# From concavity on the band to the target (end of §4)

If the second differences of the palindromic `P = (1 + q^d) G(a,b)` are `≤ 0` on the band
`ab < 2k ≤ ab + d`, its first differences are `≥ 0` there (they vanish or change sign at the
centre by symmetry), which is the band condition of `target_of_band`.
-/

namespace JinNebel

open Polynomial

theorem band_of_concave {M : ℕ} {P : ℕ[X]} (hP : Palin M P) {lo : ℤ}
    (h : ∀ k : ℤ, lo ≤ k → 2 * k ≤ M → dl P (k + 1) ≤ dl P k) :
    ∀ k : ℤ, lo ≤ k → 2 * k ≤ M → 0 ≤ dl P k := by
  have top : ∀ k : ℤ, lo ≤ k → 2 * k ≤ M → M < 2 * k + 2 → 0 ≤ dl P k := by
    intro k h1 h2 h3
    have hk := h k h1 h2
    have hs := hP.dl_symm (k + 1)
    rcases (show (M : ℤ) = 2 * k ∨ (M : ℤ) = 2 * k + 1 by omega) with e | e
    · rw [show (M : ℤ) + 1 - (k + 1) = k by omega] at hs; linarith
    · rw [show (M : ℤ) + 1 - (k + 1) = k + 1 by omega] at hs; linarith
  have key : ∀ n : ℕ, ∀ k : ℤ, lo ≤ k → 2 * k ≤ M → (M : ℤ) < 2 * k + 2 + 2 * n → 0 ≤ dl P k := by
    intro n
    induction n with
    | zero => intro k h1 h2 h3; exact top k h1 h2 (by simpa using h3)
    | succ n ih =>
      intro k h1 h2 h3
      by_cases hc : (M : ℤ) < 2 * k + 2
      · exact top k h1 h2 hc
      · exact (ih (k + 1) (by omega) (by omega) (by push_cast at h3; omega)).trans (h k h1 h2)
  intro k h1 h2
  exact key (M - 2 * k).toNat k h1 h2 (by omega)

/-- §4, conclusion: concavity of `(1 + q^d) G(a,b)` on the band gives the target. -/
theorem target_of_concave {a b d : ℕ}
    (h : ∀ k : ℤ, ((a * b : ℕ) : ℤ) < 2 * k → 2 * k ≤ (a * b : ℕ) + d →
      dl ((1 + X ^ d) * G a b) (k + 1) ≤ dl ((1 + X ^ d) * G a b) k) :
    Unimodal ((1 + X ^ d) * (1 + X) ^ sigma a b d * gauss (a + b) b) := by
  have hP : Palin (d + a * b) ((1 + X ^ d) * G a b) := (palin_one_add_X_pow d).mul (palin_G a b)
  refine target_of_band fun k h1 h2 => ?_
  refine band_of_concave hP (lo := (a * b : ℕ) / 2 + 1) (fun j hj1 hj2 => h j (by omega)
    (by push_cast at hj2 ⊢; omega)) k (by omega) (by push_cast at h2 ⊢; omega)

end JinNebel
