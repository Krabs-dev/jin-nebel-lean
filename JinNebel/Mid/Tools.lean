import Mathlib

/-!
# §4, tools: truncated powers, Taylor of order 2, scaling, and a verified grid checker

* `pp q y = y₊^q` on `ℚ`.
* (C) `taylor_pp`: `|φ(x) - φ(y) - φ'(y)(x-y)| ≤ C(p,2) (x-y)² U^{p-2}` for `φ = (·)₊^p`, `p ≥ 2`,
  `x, y ≤ U`, `U ≥ 0` (exact second-order bound, no calculus: the identity
  `D_{p+1} = x D_p + p y^{p-1} (x-y)²` and a sign discussion).
* `scale_le`: `(αH+β)^j H₀^P ≤ (αH₀+β)^j H^P` for `H ≥ H₀ > 0`, `j ≤ P`, `α, β ≥ 0`
  (monotonicity of the normalized error terms in `H`).
* `gridOK_sound`: a grid check of `F(y) = Σ_r c_r (y - r)₊^q` at the points `j/N`, with a
  local Lipschitz correction, bounds `F` on a whole interval of rationals.
-/

namespace JinNebel.Mid

open Finset

/-- The truncated power `y₊^q`. -/
def pp (q : ℕ) (y : ℚ) : ℚ := max y 0 ^ q

theorem pp_nonneg (q : ℕ) (y : ℚ) : 0 ≤ pp q y := pow_nonneg (le_max_right _ _) _

theorem pp_of_nonpos {q : ℕ} (hq : 1 ≤ q) {y : ℚ} (hy : y ≤ 0) : pp q y = 0 := by
  rw [pp, max_eq_right hy, zero_pow (by omega)]

theorem pp_of_nonneg (q : ℕ) {y : ℚ} (hy : 0 ≤ y) : pp q y = y ^ q := by
  rw [pp, max_eq_left hy]

/-! ### (C) Taylor of order two -/

theorem D_bounds {x y U : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxU : x ≤ U) (hyU : y ≤ U) :
    ∀ n : ℕ, 0 ≤ x ^ (n + 1) - y ^ (n + 1) - (n + 1) * y ^ n * (x - y) ∧
      x ^ (n + 1) - y ^ (n + 1) - (n + 1) * y ^ n * (x - y) ≤
        ((n + 1).choose 2 : ℚ) * (x - y) ^ 2 * U ^ (n - 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1 + 1) - y ^ (n + 1 + 1) - ((n + 1 : ℕ) + 1 : ℚ) * y ^ (n + 1) * (x - y) =
        x * (x ^ (n + 1) - y ^ (n + 1) - (n + 1) * y ^ n * (x - y)) +
          (n + 1) * y ^ n * (x - y) ^ 2 := by push_cast; ring
    rw [e]
    obtain ⟨h0, h1⟩ := ih
    have hyn : y ^ n ≤ U ^ n := pow_le_pow_left₀ hy hyU n
    have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg _
    refine ⟨by positivity, ?_⟩
    have hc : (((n + 1 + 1).choose 2 : ℕ) : ℚ) = (n + 1) + ((n + 1).choose 2 : ℕ) := by
      rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right]; push_cast; ring
    rw [hc, Nat.add_sub_cancel]
    have hU : 0 ≤ U := hx.trans hxU
    have h3 : ((n : ℚ) + 1) * y ^ n * (x - y) ^ 2 ≤ ((n : ℚ) + 1) * U ^ n * (x - y) ^ 2 := by
      gcongr
    rcases n with _ | m
    · norm_num at h0 h1 ⊢
    · rw [Nat.add_sub_cancel] at h1
      have h2 := mul_le_mul hxU h1 h0 hU
      rw [pow_succ U m] at h3 ⊢
      push_cast at h2 h3 ⊢
      nlinarith

/-- (C) Second-order Taylor bound for `φ = (·)₊^p`, `p ≥ 2`. -/
theorem taylor_pp {p : ℕ} (hp : 2 ≤ p) {x y U : ℚ} (hxU : x ≤ U) (hyU : y ≤ U) (hU : 0 ≤ U) :
    |pp p x - pp p y - p * pp (p - 1) y * (x - y)| ≤ (p.choose 2 : ℚ) * (x - y) ^ 2 * U ^ (p - 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  rw [show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega]
  have hc1 : (1 : ℚ) ≤ ((n + 1).choose 2 : ℕ) := by
    have : 1 ≤ (n + 1).choose 2 := Nat.choose_pos (by omega)
    exact_mod_cast this
  have hUn : ∀ z : ℚ, 0 ≤ z → z ≤ U → z ^ (n - 1) ≤ U ^ (n - 1) := fun z hz hzU =>
    pow_le_pow_left₀ hz hzU _
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
  · rw [pp_of_nonneg _ hx, pp_of_nonneg _ hy, pp_of_nonneg _ hy]
    obtain ⟨h0, h1⟩ := D_bounds hx hy hxU hyU n
    push_cast at h0 h1 ⊢
    rw [abs_of_nonneg (by linarith)]; linarith
  · rw [pp_of_nonneg _ hx, pp_of_nonpos (by omega) hy.le, pp_of_nonpos (by omega) hy.le]
    simp only [mul_zero, zero_mul, sub_zero]
    rw [abs_of_nonneg (pow_nonneg hx _)]
    have e : x ^ (n + 1) = x ^ 2 * x ^ (n - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [e]
    have h1 : x ^ 2 ≤ (x - y) ^ 2 := by nlinarith
    have h2 := hUn x hx hxU
    calc x ^ 2 * x ^ (n - 1) ≤ (x - y) ^ 2 * U ^ (n - 1) :=
          mul_le_mul h1 h2 (pow_nonneg hx _) (sq_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) hc1
  · rw [pp_of_nonpos (by omega) hx.le, pp_of_nonneg _ hy, pp_of_nonneg _ hy]
    have hn : 1 ≤ n := by omega
    set e := y - x with he
    have hey : y < e := by linarith
    have hyn : 0 ≤ y ^ n := pow_nonneg hy _
    have hE : 0 - y ^ (n + 1) - ((n + 1 : ℕ) : ℚ) * y ^ n * (x - y) =
        y ^ n * (((n : ℚ) + 1) * e - y) := by rw [he]; push_cast; ring
    rw [hE, abs_of_nonneg (mul_nonneg hyn (by nlinarith))]
    rw [show x - y = -e by rw [he]; ring, neg_sq]
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · obtain rfl : n = 1 := by omega
      norm_num; nlinarith
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [show m + 1 - 1 = m by omega]
      have hym : y ^ m ≤ U ^ m := pow_le_pow_left₀ hy hyU m
      have hc : ((m + 1 : ℕ) : ℚ) + 1 ≤ ((m + 1 + 1).choose 2 : ℕ) := by
        rw [Nat.choose_two_right]
        have : m + 1 + 1 ≤ (m + 1 + 1) * (m + 1 + 1 - 1) / 2 := by
          rw [Nat.le_div_iff_mul_le (by norm_num)]
          rw [show m + 1 + 1 - 1 = m + 1 by omega]; nlinarith
        exact_mod_cast this
      have hU : 0 ≤ U := hy.trans hyU
      have hymU : 0 ≤ U ^ m := pow_nonneg hU _
      calc y ^ (m + 1) * ((((m + 1 : ℕ) : ℚ) + 1) * e - y)
          ≤ y ^ (m + 1) * ((((m + 1 : ℕ) : ℚ) + 1) * e) := by
            have : 0 ≤ y ^ (m + 1) * y := by positivity
            nlinarith
        _ = (((m + 1 : ℕ) : ℚ) + 1) * e * (y * y ^ m) := by ring
        _ ≤ (((m + 1 : ℕ) : ℚ) + 1) * e * (e * U ^ m) := by
            have he0 : 0 ≤ e := by linarith
            gcongr
        _ = (((m + 1 : ℕ) : ℚ) + 1) * e ^ 2 * U ^ m := by ring
        _ ≤ _ := by gcongr
  · rw [pp_of_nonpos (by omega) hx.le, pp_of_nonpos (by omega) hy.le,
      pp_of_nonpos (by omega) hy.le]
    simp only [sub_zero, mul_zero, zero_mul, abs_zero]
    positivity

/-- Lipschitz bound for truncated powers. -/
theorem pp_lip (q : ℕ) (s t : ℚ) :
    |pp q s - pp q t| ≤ |s - t| * q * max (max s 0) (max t 0) ^ (q - 1) := by
  have h := abs_pow_sub_pow_le (max s 0) (max t 0) q
  rw [abs_of_nonneg (le_max_right s 0), abs_of_nonneg (le_max_right t 0)] at h
  refine h.trans ?_
  have : |max s 0 - max t 0| ≤ |s - t| := abs_max_sub_max_le_abs s t 0
  gcongr

/-! ### Scaling in `H` -/

theorem scale_le {α β H0 H : ℚ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h0 : 0 < H0) (hH : H0 ≤ H)
    {j P : ℕ} (hj : j ≤ P) : (α * H + β) ^ j * H0 ^ P ≤ (α * H0 + β) ^ j * H ^ P := by
  have h1 : (α * H + β) * H0 ≤ (α * H0 + β) * H := by nlinarith
  have hH0 : 0 ≤ H := h0.le.trans hH
  have h2 : ((α * H + β) * H0) ^ j ≤ ((α * H0 + β) * H) ^ j :=
    pow_le_pow_left₀ (mul_nonneg (add_nonneg (mul_nonneg hα hH0) hβ) h0.le) h1 j
  have h3 : H0 ^ (P - j) ≤ H ^ (P - j) := pow_le_pow_left₀ h0.le hH _
  rw [mul_pow, mul_pow] at h2
  calc (α * H + β) ^ j * H0 ^ P = (α * H + β) ^ j * H0 ^ j * H0 ^ (P - j) := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]
    _ ≤ (α * H0 + β) ^ j * H ^ j * H ^ (P - j) :=
        mul_le_mul h2 h3 (pow_nonneg h0.le _)
          (mul_nonneg (pow_nonneg (add_nonneg (mul_nonneg hα h0.le) hβ) _) (pow_nonneg hH0 _))
    _ = _ := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]

/-! ### Grid checker -/

/-- `N^q F(j/N)` with `F(y) = Σ_r c_r (y - r)₊^q` (coefficients from index `r`). -/
def gval (q N j : ℕ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | c :: cs, r => c * (((j - r * N : ℕ) : ℤ) ^ q) + gval q N j cs (r + 1)

/-- Local Lipschitz correction on `[j/N, (j+1)/N]`, times `N^q`. -/
def glip (q N j : ℕ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | c :: cs, r => |c| * q * (((j + 1 - r * N : ℕ) : ℤ) ^ (q - 1)) + glip q N j cs (r + 1)

/-- Checks `Td · F ≤ Tn` on `[j/N, (j+n)/N]`. -/
def gridOK (cs : List ℤ) (q N : ℕ) (Tn : ℤ) (Td : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | j, n + 1 => decide ((Td : ℤ) * (gval q N j cs 0 + glip q N j cs 0) ≤ Tn * (N : ℤ) ^ q) &&
      gridOK cs q N Tn Td (j + 1) n

/-- `F(y) = Σ_r c_r (y - r)₊^q`. -/
def gF (q : ℕ) (y : ℚ) : List ℤ → ℕ → ℚ
  | [], _ => 0
  | c :: cs, r => c * pp q (y - r) + gF q y cs (r + 1)

theorem sub_cast_eq {j r N : ℕ} (hN : 0 < N) :
    max ((j : ℚ) / N - r) 0 * N = ((j - r * N : ℕ) : ℚ) := by
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  rcases le_or_gt (r * N) j with h | h
  · rw [Nat.cast_sub h, max_eq_left]
    · push_cast; field_simp
    · rw [sub_nonneg, le_div_iff₀ hN']; exact_mod_cast h
  · rw [max_eq_right, Nat.sub_eq_zero_of_le h.le]
    · simp
    · rw [sub_nonpos, div_le_iff₀ hN']; exact_mod_cast h.le

theorem gF_hom (q N j : ℕ) (hN : 0 < N) :
    ∀ (cs : List ℤ) (r : ℕ), (N : ℚ) ^ q * gF q ((j : ℚ) / N) cs r = gval q N j cs r
  | [], _ => by simp [gF, gval]
  | c :: cs, r => by
    rw [gF, gval, mul_add, gF_hom q N j hN cs (r + 1), pp]
    push_cast
    rw [← sub_cast_eq hN, mul_pow]; ring

theorem gF_lip (q N j : ℕ) (hq : 1 ≤ q) (hN : 0 < N) {y : ℚ} (h1 : (j : ℚ) / N ≤ y)
    (h2 : y ≤ ((j + 1 : ℕ) : ℚ) / N) :
    ∀ (cs : List ℤ) (r : ℕ), (N : ℚ) ^ q * (gF q y cs r - gF q ((j : ℚ) / N) cs r) ≤ glip q N j cs r
  | [], _ => by simp [gF, glip]
  | c :: cs, r => by
    have ih := gF_lip q N j hq hN h1 h2 cs (r + 1)
    have hN' : (0 : ℚ) < N := by exact_mod_cast hN
    rw [gF, gF, glip]
    push_cast
    have key : (N : ℚ) ^ q * (c * (pp q (y - r) - pp q ((j : ℚ) / N - r))) ≤
        |(c : ℚ)| * q * ((j + 1 - r * N : ℕ) : ℚ) ^ (q - 1) := by
      have hl := pp_lip q (y - r) ((j : ℚ) / N - r)
      set M := max ((((j + 1 : ℕ) : ℚ)) / N - r) 0 with hM
      have hM0 : 0 ≤ M := le_max_right _ _
      have hmax : max (max (y - r) 0) (max ((j : ℚ) / N - r) 0) ≤ M :=
        max_le (max_le_max (by linarith) le_rfl) (max_le_max (by
          have : (j : ℚ) / N ≤ ((j + 1 : ℕ) : ℚ) / N := h1.trans h2
          linarith) le_rfl)
      have hd : |y - r - ((j : ℚ) / N - r)| ≤ 1 / N := by
        rw [abs_of_nonneg (by linarith)]
        have : ((j + 1 : ℕ) : ℚ) / N = (j : ℚ) / N + 1 / N := by push_cast; ring
        linarith
      have hpow : max (max (y - r) 0) (max ((j : ℚ) / N - r) 0) ^ (q - 1) ≤ M ^ (q - 1) :=
        pow_le_pow_left₀ (le_max_of_le_left (le_max_right _ _)) hmax _
      have hb : |pp q (y - r) - pp q ((j : ℚ) / N - r)| ≤ 1 / N * q * M ^ (q - 1) := by
        refine hl.trans ?_
        gcongr
      have hNM : (N : ℚ) ^ q * (1 / N * M ^ (q - 1)) = ((j + 1 - r * N : ℕ) : ℚ) ^ (q - 1) := by
        rw [← sub_cast_eq hN, mul_pow, ← hM]
        obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
        rw [show m + 1 - 1 = m by omega, pow_succ]
        field_simp
      calc (N : ℚ) ^ q * (c * (pp q (y - r) - pp q ((j : ℚ) / N - r)))
          ≤ (N : ℚ) ^ q * (|(c : ℚ)| * |pp q (y - r) - pp q ((j : ℚ) / N - r)|) := by
            exact mul_le_mul_of_nonneg_left (by rw [← abs_mul]; exact le_abs_self _) (by positivity)
        _ ≤ (N : ℚ) ^ q * (|(c : ℚ)| * (1 / N * q * M ^ (q - 1))) := by gcongr
        _ = |(c : ℚ)| * q * ((N : ℚ) ^ q * (1 / N * M ^ (q - 1))) := by ring
        _ = _ := by rw [hNM]
    have e : (N : ℚ) ^ q * (c * pp q (y - r) + gF q y cs (r + 1) -
        (c * pp q ((j : ℚ) / N - r) + gF q ((j : ℚ) / N) cs (r + 1))) =
        (N : ℚ) ^ q * (c * (pp q (y - r) - pp q ((j : ℚ) / N - r))) +
          (N : ℚ) ^ q * (gF q y cs (r + 1) - gF q ((j : ℚ) / N) cs (r + 1)) := by ring
    rw [e]
    linarith

/-- Soundness of the grid check. -/
theorem gridOK_sound {cs : List ℤ} {q N : ℕ} {Tn : ℤ} {Td : ℕ} (hq : 1 ≤ q) (hN : 0 < N) :
    ∀ (n j0 : ℕ), gridOK cs q N Tn Td j0 n = true → 0 < n → ∀ y : ℚ, (j0 : ℚ) / N ≤ y →
      y ≤ ((j0 + n : ℕ) : ℚ) / N → (Td : ℚ) * gF q y cs 0 ≤ Tn
  | 0, _, _, h, _, _, _ => absurd h (lt_irrefl 0)
  | n + 1, j0, h, _, y, hy1, hy2 => by
    simp only [gridOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hc, hrest⟩ := h
    have hN' : (0 : ℚ) < N := by exact_mod_cast hN
    by_cases hy : y ≤ ((j0 + 1 : ℕ) : ℚ) / N
    · have hl := gF_lip q N j0 hq hN hy1 hy cs 0
      have hh := gF_hom q N j0 hN cs 0
      have hc' : (Td : ℚ) * ((gval q N j0 cs 0 : ℚ) + (glip q N j0 cs 0 : ℚ)) ≤ Tn * (N : ℚ) ^ q := by
        exact_mod_cast hc
      have hNq : (0 : ℚ) < (N : ℚ) ^ q := by positivity
      have hTd : (0 : ℚ) ≤ Td := by positivity
      have : (N : ℚ) ^ q * gF q y cs 0 ≤ gval q N j0 cs 0 + glip q N j0 cs 0 := by
        rw [← hh]; linarith
      have h3 : (N : ℚ) ^ q * ((Td : ℚ) * gF q y cs 0) ≤ (N : ℚ) ^ q * Tn := by
        have := mul_le_mul_of_nonneg_left this hTd
        nlinarith
      exact le_of_mul_le_mul_left h3 hNq
    · push Not at hy
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; exact absurd hy2 (by simpa using hy)
      · exact gridOK_sound hq hN n (j0 + 1) hrest hn y hy.le (by
          rw [show j0 + 1 + n = j0 + (n + 1) by omega]; exact hy2)

/-- Coefficient lists `(f 0, f 1, …)` evaluate as finite sums. -/
theorem gF_map_range' (q : ℕ) (y : ℚ) (f : ℕ → ℤ) :
    ∀ (n s : ℕ), gF q y ((List.range' s n).map f) s =
      ∑ i ∈ range n, (f (s + i) : ℚ) * pp q (y - (s + i : ℕ))
  | 0, _ => by simp [gF]
  | n + 1, s => by
    rw [List.range'_succ, List.map_cons, gF, gF_map_range' q y f n (s + 1), sum_range_succ']
    simp only [add_zero]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show s + 1 + i = s + (i + 1) by omega]

theorem gF_map_range (q : ℕ) (y : ℚ) (f : ℕ → ℤ) (n : ℕ) :
    gF q y ((List.range n).map f) 0 = ∑ i ∈ range n, (f i : ℚ) * pp q (y - i) := by
  rw [List.range_eq_range', gF_map_range']
  simp

end JinNebel.Mid
