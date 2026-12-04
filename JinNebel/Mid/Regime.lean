import JinNebel.Mid.Assembly

/-!
# §4: the middle regime `5 ≤ b ≤ 10`, `a ≥ thr b` (`MidRegime`)

Instances of `mid_generic`: bound (3) from `KernelCert.lean`, grids from `GridCert.lean`, and
the two comparisons at the threshold, checked by the kernel (`decide +kernel`, rationals).
-/

namespace JinNebel.Mid

open Finset

theorem grid_bound {cs : List ℤ} {q N : ℕ} {Tn : ℤ} {Td n j0 : ℕ} (hq : 1 ≤ q) (hN : 0 < N)
    (hTd : 0 < Td) (hn : 0 < n) (h : gridOK cs q N Tn Td j0 n = true) {lo hi μ : ℚ}
    (hlo : lo = (j0 : ℚ) / N) (hhi : hi = ((j0 + n : ℕ) : ℚ) / N) (hμ : μ = -(Tn : ℚ) / Td) :
    ∀ y, lo ≤ y → y ≤ hi → gF q y cs 0 ≤ -μ := by
  intro y h1 h2
  have := gridOK_sound hq hN n j0 h hn y (hlo ▸ h1) (hhi ▸ h2)
  have hTd' : (0 : ℚ) < Td := by exact_mod_cast hTd
  rw [hμ, neg_div, neg_neg, le_div_iff₀ hTd']
  linarith

theorem mid5 : ∀ a d : ℕ, 1394 ≤ a → d ≤ a + 1 → Target a 5 d :=
  mid_generic (b := 5) KB.ebCheck5 (by norm_num) (by norm_num [KB.LL]) (getD_nonneg (by decide +kernel))
    (μu := 87 / 100) (μw := 6 / 25) (κ := 43 / 100)
    (grid_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) gridU5
      (by norm_num) (by norm_num) (by norm_num))
    (grid_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) gridW5
      (by norm_num) (by norm_num) (by norm_num))
    (grid_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) gridK5
      (by norm_num) (by norm_num) (by norm_num))
    1394 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem mid6 : ∀ a d : ℕ, 1998 ≤ a → d ≤ a + 1 → Target a 6 d :=
  mid_generic (b := 6) KB.ebCheck6 (by norm_num) (by norm_num [KB.LL]) (getD_nonneg (by decide +kernel))
    (μu := 193 / 100) (μw := 49 / 50) (κ := 83 / 100)
    (grid_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) gridU6
      (by norm_num) (by norm_num) (by norm_num))
    (grid_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) gridW6
      (by norm_num) (by norm_num) (by norm_num))
    (grid_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) gridK6
      (by norm_num) (by norm_num) (by norm_num))
    1998 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem mid7 : ∀ a d : ℕ, 134 ≤ a → d ≤ a + 1 → Target a 7 d :=
  mid_generic (b := 7) KB.ebCheck7 (by norm_num) (by norm_num [KB.LL]) (getD_nonneg (by decide +kernel))
    (μu := 427 / 50) (μw := 231 / 50) (κ := 43 / 25)
    (grid_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) gridU7
      (by norm_num) (by norm_num) (by norm_num))
    (grid_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) gridW7
      (by norm_num) (by norm_num) (by norm_num))
    (grid_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) gridK7
      (by norm_num) (by norm_num) (by norm_num))
    134 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem mid8 : ∀ a d : ℕ, 182 ≤ a → d ≤ a + 1 → Target a 8 d :=
  mid_generic (b := 8) KB.ebCheck8 (by norm_num) (by norm_num [KB.LL]) (getD_nonneg (by decide +kernel))
    (μu := 3287 / 100) (μw := 2453 / 100) (κ := 641 / 100)
    (grid_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) gridU8
      (by norm_num) (by norm_num) (by norm_num))
    (grid_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) gridW8
      (by norm_num) (by norm_num) (by norm_num))
    (grid_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) gridK8
      (by norm_num) (by norm_num) (by norm_num))
    182 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem mid9 : ∀ a d : ℕ, 161 ≤ a → d ≤ a + 1 → Target a 9 d :=
  mid_generic (b := 9) KB.ebCheck9 (by norm_num) (by norm_num [KB.LL]) (getD_nonneg (by decide +kernel))
    (μu := 3511 / 20) (μw := 15153 / 100) (κ := 3031 / 100)
    (grid_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) gridU9
      (by norm_num) (by norm_num) (by norm_num))
    (grid_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) gridW9
      (by norm_num) (by norm_num) (by norm_num))
    (grid_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) gridK9
      (by norm_num) (by norm_num) (by norm_num))
    161 (by norm_num) (by decide +kernel) (by decide +kernel)

theorem mid10 : ∀ a d : ℕ, 237 ≤ a → d ≤ a + 1 → Target a 10 d :=
  mid_generic (b := 10) KB.ebCheck10 (by norm_num) (by norm_num [KB.LL]) (getD_nonneg (by decide +kernel))
    (μu := 26938 / 25) (μw := 10663 / 10) (κ := 17357 / 100)
    (grid_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) gridU10
      (by norm_num) (by norm_num) (by norm_num))
    (grid_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) gridW10
      (by norm_num) (by norm_num) (by norm_num))
    (grid_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) gridK10
      (by norm_num) (by norm_num) (by norm_num))
    237 (by norm_num) (by decide +kernel) (by decide +kernel)

end JinNebel.Mid

namespace JinNebel

/-- **§4**: the middle regime. -/
theorem midRegime : MidRegime := by
  intro a b d hb5 hb10 hthr hd
  have hd' : d ≤ a + 1 := by
    rcases hd with rfl | rfl
    · interval_cases b <;> simp [thr] at hthr <;> omega
    · exact le_rfl
  interval_cases b
  · exact Mid.mid5 a d (by simpa [thr] using hthr) hd'
  · exact Mid.mid6 a d (by simpa [thr] using hthr) hd'
  · exact Mid.mid7 a d (by simpa [thr] using hthr) hd'
  · exact Mid.mid8 a d (by simpa [thr] using hthr) hd'
  · exact Mid.mid9 a d (by simpa [thr] using hthr) hd'
  · exact Mid.mid10 a d (by simpa [thr] using hthr) hd'

end JinNebel
