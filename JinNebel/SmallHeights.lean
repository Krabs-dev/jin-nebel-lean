import JinNebel.Product

/-!
# §3: heights `b ≤ 4`

For `b ≤ 4` the coefficients of `F₀ = (1 - q) G(a,b)` (for `b ≤ 3`), resp. the steps
`F₀(k) - F₀(k-2)` (for `b = 4`), have closed forms in Presburger arithmetic below rank
`2a + 3`, obtained from the recurrence `(∏_{i=2}^b (1 - q^i)) F₀ = ∏ (1 - q^{a+i})` by strong
induction. The inequality (2) then follows by `omega` (directly for `b ≤ 3`, through a pairing
argument for `b = 4`).
-/

namespace JinNebel

open Polynomial Finset

/-- Values agree once they satisfy the same recurrence. -/
theorem eq_of_rec {c T : ℤ → ℤ} {K : ℤ} (hc0 : ∀ k, k < 0 → c k = 0)
    (hT0 : ∀ k, k < 0 → T k = 0)
    (step : ∀ k, 0 ≤ k → k < K → (∀ j, j < k → c j = T j) → c k = T k) :
    ∀ k, k < K → c k = T k := by
  have key : ∀ n : ℕ, ∀ k : ℤ, k < n → k < K → c k = T k := by
    intro n
    induction n with
    | zero => intro k hk _; rw [hc0 k (by omega), hT0 k (by omega)]
    | succ n ih =>
      intro k hk hK
      by_cases h : k < n
      · exact ih k h hK
      · by_cases h0 : k < 0
        · rw [hc0 k h0, hT0 k h0]
        · exact step k (by omega) hK (fun j hj => ih j (by omega) (by omega))
  intro k hK
  exact key (k.toNat + 1) k (by omega) hK

theorem sigma_eq (a b d : ℕ) :
    sigma a b d = if (a * b) % 2 = 0 ∧ d % 2 = 0 then 1 else 0 := by
  simp only [sigma, Nat.even_iff]

/-- `f a b k` : coefficient of `q^k` in `(1-q) G(a,b)`. -/
noncomputable def f (a b : ℕ) (k : ℤ) : ℤ := fz (F0 a b) k

theorem f_neg (a b : ℕ) {k : ℤ} (hk : k < 0) : f a b k = 0 := fz_neg _ hk

/-- Crit in terms of `f`. -/
theorem crit_of_f {a b d : ℕ}
    (h : ∀ k : ℤ, ((sigma a b d + a * b : ℕ) : ℤ) < 2 * k →
      2 * k ≤ (sigma a b d + a * b : ℕ) + d →
      f a b ((sigma a b d + a * b : ℕ) + 1 - k) +
          sigma a b d * f a b ((sigma a b d + a * b : ℕ) + 1 - k - 1) ≤
        f a b (k - d) + sigma a b d * f a b (k - d - 1)) :
    Crit a b d := by
  intro k h1 h2
  rw [dl_Qab, dl_Qab]
  exact h k h1 h2

/-! ### Height 1 -/

theorem f_one (a : ℕ) {k : ℤ} (hk : k < 2 * a + 3) :
    f a 1 k = (if k = 0 then 1 else 0) - (if k = a + 1 then 1 else 0) := by
  have e := F0_rec a 0
  simp only [prod_range_zero, one_mul] at e
  rw [f, e, fz_numer a (0 + 1) hk, sum_range_one]
  push_cast; simp

theorem crit_one (a d : ℕ) (hd : d ≤ a + 1) : Crit a 1 d := by
  apply crit_of_f
  intro k h1 h2
  rw [sigma_eq] at h1 h2 ⊢
  simp only [mul_one] at h1 h2 ⊢
  split_ifs at h1 h2 ⊢ with hs <;> push_cast at h1 h2 ⊢ <;>
  · rw [f_one a (by omega), f_one a (by omega), f_one a (by omega), f_one a (by omega)]
    split_ifs <;> omega

/-! ### Height 2 -/

/-- Indicator of the even naturals. -/
def E2 (k : ℤ) : ℤ := if k < 0 then 0 else (k + 2) / 2 - (k + 1) / 2

/-- Closed form for height 2. -/
def T2 (a : ℕ) (k : ℤ) : ℤ := E2 k - E2 (k - a - 1) - E2 (k - a - 2)

theorem E2_rec (k : ℤ) : E2 k = (if k = 0 then 1 else 0) + E2 (k - 2) := by
  simp only [E2]; split_ifs <;> omega

theorem T2_free (a : ℕ) {k : ℤ} (h1 : -1 ≤ k) (_h2 : k < 2 * a + 3) :
    T2 a k = (k + 2) / 2 - (k + 1) / 2 - min 1 (max 0 (k - a)) := by
  simp only [T2, E2]; split_ifs <;> omega

theorem f_two (a : ℕ) : ∀ k : ℤ, k < 2 * a + 3 → f a 2 k = T2 a k := by
  refine eq_of_rec (fun k hk => f_neg a 2 hk) (fun k hk => ?_) fun k hk0 hk ih => ?_
  · simp only [T2, E2]; split_ifs <;> omega
  · have e := fz_numer a (1 + 1) hk
    rw [← F0_rec a 1] at e
    simp only [prod_range_succ, prod_range_zero, one_mul, fz_one_sub_X_pow_mul,
      sum_range_succ, sum_range_zero] at e
    push_cast at e
    change f a 2 k - f a 2 (k - 2) = _ at e
    rw [ih (k - 2) (by omega)] at e
    have r0 := E2_rec k
    have r1 := E2_rec (k - a - 1)
    have r2 := E2_rec (k - a - 2)
    simp only [T2] at e ⊢
    ring_nf at e r0 r1 r2 ⊢
    split_ifs at e r0 r1 r2 <;> omega

theorem crit_two (a d : ℕ) (ha : 2 ≤ a) (hd : d ≤ a + 1) : Crit a 2 d := by
  apply crit_of_f
  intro k h1 h2
  rw [sigma_eq] at h1 h2 ⊢
  split_ifs at h1 h2 ⊢ with hs <;> push_cast at h1 h2 ⊢ <;>
  · rw [f_two a _ (by omega), f_two a _ (by omega), f_two a _ (by omega), f_two a _ (by omega),
      T2_free a (by omega) (by omega), T2_free a (by omega) (by omega),
      T2_free a (by omega) (by omega), T2_free a (by omega) (by omega)]
    omega

/-! ### Height 3 -/

/-- Number of solutions of `2x + 3y = k`. -/
def P6 (k : ℤ) : ℤ := if k < 0 then 0 else k / 2 - (k - 1) / 3

/-- Closed form for height 3. -/
def T3 (a : ℕ) (k : ℤ) : ℤ := P6 k - P6 (k - a - 1) - P6 (k - a - 2) - P6 (k - a - 3)

theorem P6_rec (k : ℤ) :
    P6 k = (if k = 0 then 1 else 0) + P6 (k - 2) + P6 (k - 3) - P6 (k - 5) := by
  simp only [P6]; split_ifs <;> omega

theorem T3_free (a : ℕ) {k : ℤ} (h1 : -4 ≤ k) (h2 : k < 2 * a + 3) :
    T3 a k = k / 2 - (k - 1) / 3 - max 0 ((k - a + 1) / 2) := by
  obtain ⟨r, hr⟩ : ∃ r, r = (k - a) % 6 := ⟨_, rfl⟩
  have h0 : 0 ≤ r := hr ▸ Int.emod_nonneg _ (by norm_num)
  have h6 : r < 6 := hr ▸ Int.emod_lt_of_pos _ (by norm_num)
  simp only [T3, P6]
  interval_cases r <;> split_ifs <;> omega

theorem f_three (a : ℕ) : ∀ k : ℤ, k < 2 * a + 3 → f a 3 k = T3 a k := by
  refine eq_of_rec (fun k hk => f_neg a 3 hk) (fun k hk => ?_) fun k hk0 hk ih => ?_
  · simp only [T3, P6]; split_ifs <;> omega
  · have e := fz_numer a (2 + 1) hk
    rw [← F0_rec a 2] at e
    simp only [prod_range_succ, prod_range_zero, one_mul, mul_assoc, fz_one_sub_X_pow_mul,
      sum_range_succ, sum_range_zero] at e
    push_cast at e
    change f a 3 k - f a 3 (k - 3) - (f a 3 (k - 2) - f a 3 (k - 2 - 3)) = _ at e
    rw [ih (k - 3) (by omega), ih (k - 2) (by omega), ih (k - 2 - 3) (by omega)] at e
    have r0 := P6_rec k
    have r1 := P6_rec (k - a - 1)
    have r2 := P6_rec (k - a - 2)
    have r3 := P6_rec (k - a - 3)
    simp only [T3] at e ⊢
    ring_nf at e r0 r1 r2 r3 ⊢
    split_ifs at e r0 r1 r2 r3 <;> omega

theorem mod6_cases (x : ℤ) : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨
    x % 6 = 5 := by omega

set_option maxHeartbeats 1000000 in
theorem crit_three (a d : ℕ) (ha : 3 ≤ a) (hd : d = 4 ∨ d = a + 1) : Crit a 3 d := by
  apply crit_of_f
  intro k h1 h2
  rw [sigma_eq] at h1 h2 ⊢
  split_ifs at h1 h2 ⊢ with hs <;> push_cast at h1 h2 ⊢ <;>
  · rw [f_three a _ (by omega), f_three a _ (by omega), f_three a _ (by omega),
      f_three a _ (by omega), T3_free a (by omega) (by omega), T3_free a (by omega) (by omega),
      T3_free a (by omega) (by omega), T3_free a (by omega) (by omega)]
    rcases hd with rfl | rfl <;> push_cast at h1 h2 ⊢ <;>
    rcases mod6_cases (a : ℤ) with h | h | h | h | h | h <;>
    rcases mod6_cases k with h' | h' | h' | h' | h' | h' <;> omega

end JinNebel
