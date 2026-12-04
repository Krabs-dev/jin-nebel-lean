import JinNebel.SmallHeights

/-!
# §3, height 4

Closed form of `F₀(k) - F₀(k-2)` (counts of `3x + 4y = k`) and a pairing argument.
-/

namespace JinNebel

open Polynomial Finset

/-! ### Height 4 -/

/-- Number of solutions of `3x + 4y = k`: `⌊k/12⌋ + [k mod 12 ∉ {1,2,5}]`. -/
def A4 (k : ℤ) : ℤ :=
  if k < 0 then 0 else k / 12 + 1 - (k + 11) / 12 + (k + 9) / 12 - (k + 7) / 12 + (k + 6) / 12

/-- Closed form of `F₀(k) - F₀(k-2)` for height 4. -/
def Phi4 (a : ℕ) (k : ℤ) : ℤ :=
  A4 k - ∑ i ∈ Finset.range 4, A4 (k - ((a : ℤ) + (i : ℤ) + 1))

theorem Phi4_eq (a : ℕ) (k : ℤ) :
    Phi4 a k = A4 k - A4 (k - a - 1) - A4 (k - a - 2) - A4 (k - a - 3) - A4 (k - a - 4) := by
  simp only [Phi4, Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring_nf

theorem mod12_cases' (x : ℤ) : x % 12 = 0 ∨ x % 12 = 1 ∨ x % 12 = 2 ∨ x % 12 = 3 ∨
    x % 12 = 4 ∨ x % 12 = 5 ∨ x % 12 = 6 ∨ x % 12 = 7 ∨ x % 12 = 8 ∨ x % 12 = 9 ∨
    x % 12 = 10 ∨ x % 12 = 11 := by omega

theorem A4_rec (k : ℤ) :
    A4 k = (if k = 0 then 1 else 0) + A4 (k - 3) + A4 (k - 4) - A4 (k - 7) := by
  obtain ⟨q, r, h0, h1, rfl⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < 12 ∧ k = 12 * q + r :=
    ⟨k / 12, k % 12, by omega, by omega, by omega⟩
  have key : ∀ c : ℤ, (12 * q + c) / 12 = q + c / 12 := fun c => by omega
  have e1 : ∀ c d : ℤ, 12 * q + c - d = 12 * q + (c - d) := fun c d => by ring
  have e2 : ∀ c d : ℤ, 12 * q + c + d = 12 * q + (c + d) := fun c d => by ring
  simp only [A4, e1, e2, key]
  interval_cases r <;> norm_num <;> split_ifs <;> omega

theorem A4_bounds {k : ℤ} (hk : -12 ≤ k) : k - 11 ≤ 12 * A4 k ∧ 12 * A4 k ≤ k + 12 ∧ 0 ≤ A4 k := by
  obtain ⟨q, r, h0, h1, rfl⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < 12 ∧ k = 12 * q + r :=
    ⟨k / 12, k % 12, by omega, by omega, by omega⟩
  have key : ∀ c : ℤ, (12 * q + c) / 12 = q + c / 12 := fun c => by omega
  have e2 : ∀ c d : ℤ, 12 * q + c + d = 12 * q + (c + d) := fun c d => by ring
  simp only [A4, e2, key]
  interval_cases r <;> norm_num <;> split_ifs <;> omega

theorem A4_rec' (k c : ℤ) :
    A4 (k - c) = (if k = c then 1 else 0) + A4 (k - 3 - c) + A4 (k - 4 - c) - A4 (k - 7 - c) := by
  rw [A4_rec (k - c), show k - c - 3 = k - 3 - c by ring, show k - c - 4 = k - 4 - c by ring,
    show k - c - 7 = k - 7 - c by ring]
  simp only [sub_eq_zero]

theorem Phi4_rec (a : ℕ) (k : ℤ) :
    Phi4 a k = ((if k = 0 then 1 else 0) -
      ∑ i ∈ Finset.range 4, (if k = (a : ℤ) + (i : ℤ) + 1 then 1 else 0)) +
      Phi4 a (k - 3) + Phi4 a (k - 4) - Phi4 a (k - 7) := by
  unfold Phi4
  rw [A4_rec k, Finset.sum_congr rfl (fun (i : ℕ) _ => A4_rec' k ((a : ℤ) + (i : ℤ) + 1))]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

theorem phi_four (a : ℕ) : ∀ k : ℤ, k < 2 * a + 3 → f a 4 k - f a 4 (k - 2) = Phi4 a k := by
  refine eq_of_rec (fun k hk => by rw [f_neg a 4 hk, f_neg a 4 (by omega)]; rfl)
    (fun k hk => ?_) fun k hk0 hk ih => ?_
  · rw [Phi4_eq]; simp only [A4]; split_ifs <;> omega
  · have e := fz_numer a 4 hk
    have e0 := F0_rec a 3
    simp only [show (3 : ℕ) + 1 = 4 from rfl] at e0
    rw [← e0] at e
    simp only [prod_range_succ, prod_range_zero, one_mul, mul_assoc, fz_one_sub_X_pow_mul] at e
    push_cast at e
    change f a 4 k - f a 4 (k - 4) - (f a 4 (k - 3) - f a 4 (k - 3 - 4)) -
      ((f a 4 (k - 2) - f a 4 (k - 2 - 4)) - (f a 4 (k - 2 - 3) - f a 4 (k - 2 - 3 - 4))) = _ at e
    have i3 := ih (k - 3) (by omega)
    have i4 := ih (k - 4) (by omega)
    have i7 := ih (k - 7) (by omega)
    have hr := Phi4_rec a k
    rw [hr, ← i3, ← i4, ← i7]
    ring_nf at e ⊢
    linarith

/-- Pairing: if the steps of `g` cancel in symmetric pairs, `g` decreases under reflection. -/
theorem pairing (g : ℤ → ℤ) (h S B : ℤ) (hh : 0 < h)
    (hp : ∀ m, 2 * m ≤ S + h → S + h - m ≤ B →
      (g m - g (m - h)) + (g (S + h - m) - g (S + h - m - h)) ≤ 0) :
    ∀ n : ℕ, ∀ j, S - 2 * j = n * h → S - j ≤ B → g (S - j) ≤ g j := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj hB
    rcases n with _ | _ | n
    · simp at hj; rw [show S - j = j by omega]
    · simp at hj
      have := hp (j + h) (by omega) (by omega)
      rw [show S + h - (j + h) = j + h by omega, show j + h - h = j by omega] at this
      rw [show S - j = j + h by omega]; linarith
    · have h2 := ih n (by omega) (j + h) (by push_cast at hj; linarith) (by nlinarith)
      have := hp (j + h) (by push_cast at hj; nlinarith) (by omega)
      rw [show S + h - (j + h) = S - j by ring, show j + h - h = j by ring] at this
      rw [show S - (j + h) = S - j - h by ring] at h2
      linarith

theorem phi_pair (a : ℕ) (ha : 140 ≤ a) (d : ℕ) (hd : d = 5 ∨ d = a + 1) (σ h : ℤ)
    (hσ : σ = if d % 2 = 0 then 1 else 0) (hh : h = 2 - σ) (m : ℤ)
    (h1 : 2 * m ≤ 4 * a + σ + 1 - d + h) (h2 : 4 * a + σ + 1 - d + h - m ≤ 2 * a + 1) :
    Phi4 a m + Phi4 a (4 * a + σ + 1 - d + h - m) ≤ 0 := by
  have hσ' : (d % 2 = 0 ∧ σ = 1) ∨ (d % 2 = 1 ∧ σ = 0) := by
    rw [hσ]; split_ifs <;> omega
  rw [Phi4_eq, Phi4_eq]
  have hd' : (d : ℤ) = 5 ∨ (d : ℤ) = a + 1 := by omega
  have b0 := A4_bounds (k := m) (by omega)
  have b1 := A4_bounds (k := m - a - 1) (by omega)
  have b2 := A4_bounds (k := m - a - 2) (by omega)
  have b3 := A4_bounds (k := m - a - 3) (by omega)
  have b4 := A4_bounds (k := m - a - 4) (by omega)
  have c0 := A4_bounds (k := 4 * a + σ + 1 - d + h - m) (by omega)
  have c1 := A4_bounds (k := 4 * a + σ + 1 - d + h - m - a - 1) (by omega)
  have c2 := A4_bounds (k := 4 * a + σ + 1 - d + h - m - a - 2) (by omega)
  have c3 := A4_bounds (k := 4 * a + σ + 1 - d + h - m - a - 3) (by omega)
  have c4 := A4_bounds (k := 4 * a + σ + 1 - d + h - m - a - 4) (by omega)
  generalize A4 m = x0 at *
  generalize A4 (m - a - 1) = x1 at *
  generalize A4 (m - a - 2) = x2 at *
  generalize A4 (m - a - 3) = x3 at *
  generalize A4 (m - a - 4) = x4 at *
  generalize A4 (4 * a + σ + 1 - d + h - m) = y0 at *
  generalize A4 (4 * a + σ + 1 - d + h - m - a - 1) = y1 at *
  generalize A4 (4 * a + σ + 1 - d + h - m - a - 2) = y2 at *
  generalize A4 (4 * a + σ + 1 - d + h - m - a - 3) = y3 at *
  generalize A4 (4 * a + σ + 1 - d + h - m - a - 4) = y4 at *
  have key : x0 - x1 - x2 - x3 - x4 + (y0 - y1 - y2 - y3 - y4) < 1 := by
    rcases hd' with hd | hd <;> rcases hσ' with ⟨_, hs⟩ | ⟨_, hs⟩ <;> subst hs hh <;>
      linarith [b0.1, b0.2.1, b0.2.2, b1.1, b1.2.2, b2.1, b2.2.2, b3.1, b3.2.2, b4.1, b4.2.2,
        c0.1, c0.2.1, c0.2.2, c1.1, c1.2.2, c2.1, c2.2.2, c3.1, c3.2.2, c4.1, c4.2.2]
  omega

theorem crit_four (a d : ℕ) (ha : 140 ≤ a) (hd : d = 5 ∨ d = a + 1) : Crit a 4 d := by
  apply crit_of_f
  intro k h1 h2
  have hs : (sigma a 4 d : ℤ) = if d % 2 = 0 then 1 else 0 := by
    rw [sigma_eq]; split_ifs <;> simp_all; omega
  set σ : ℤ := if d % 2 = 0 then 1 else 0 with hσ
  have hσ01 : σ = 0 ∨ σ = 1 := by rw [hσ]; split_ifs <;> simp
  have hpar : σ = 0 → d % 2 = 1 := by rw [hσ]; split_ifs <;> simp; omega
  push_cast at h1 h2 ⊢
  rw [hs] at h1 h2 ⊢
  set g : ℤ → ℤ := fun j => f a 4 j + σ * f a 4 (j - 1) with hg
  have step : ∀ m : ℤ, m ≤ 2 * a + 2 → g m - g (m - (2 - σ)) = Phi4 a m := by
    intro m hm
    rcases hσ01 with h0 | h0 <;> simp only [hg, h0] <;> norm_num
    · exact phi_four a m (by omega)
    · have := phi_four a m (by omega)
      rw [show m - 1 - 1 = m - 2 by ring]; linarith
  have key := pairing g (2 - σ) (σ + a * 4 + 1 - d) (2 * a + 1) (by omega)
    (fun m hm1 hm2 => by
      rw [step m (by omega), step _ (by omega)]
      have hp := phi_pair a ha d hd σ (2 - σ) hσ rfl m (by linarith) (by linarith)
      convert hp using 3; ring)
    ((σ + a * 4 + 1 + d - 2 * k) / (2 - σ)).toNat (k - d) (by
      rcases hσ01 with h0 | h0
      · have hd1 := hpar h0
        rw [h0] at h1 h2 ⊢
        rw [Int.toNat_of_nonneg (by omega)]; omega
      · rw [h0] at h1 h2 ⊢
        rw [Int.toNat_of_nonneg (by omega)]; omega) (by omega)
  simp only [hg] at key
  rw [show σ + ↑a * 4 + 1 - ↑d - (k - ↑d) = σ + ↑a * 4 + 1 - k by ring,
    show σ + ↑a * 4 + 1 - k - 1 = σ + ↑a * 4 + 1 - k - 1 by ring] at key
  convert key using 3

end JinNebel
